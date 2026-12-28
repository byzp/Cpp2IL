using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Coalesces multi-chunk >8B value-type copies that cross basic blocks, reuse
// loaded chunk registers across multiple destinations (e.g. callee-saved XMM/GPR
// snapshots from struct arrays), or merge chunk registers through synchronized
// Phi nodes (e.g. default(T) vs array[i] diamond merges).
internal static class NativeStructChunkCoalescer
{
    private enum SourceKind { ArrayElem, DirectLocal, StructField }

    private readonly record struct SourceKey(SourceKind Kind, LocalVariable Owner, LocalVariable? IndexLocal, long? IndexConst, FieldAnalysisContext? Field);

    private sealed record ChunkLoad(Instruction Instruction, LocalVariable Dest, int BlockIndex, long RelOffset, int WidthBytes);

    private sealed record StoreCluster(Block Block, IOperand DestOp, LocalVariable DestOwner, bool IsReturnBufferAlias, List<Instruction> Stores);

    private sealed record DestInfo(IOperand DestOp, TypeAnalysisContext Type, long BaseOffset, bool IsStorageLocal, bool IsReturnBufferAlias, LocalVariable EffectiveOwner);

    internal static bool Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph;
        if (graph == null) return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        var changed = false;
        var counter = 0;
        for (var iter = 0; iter < 32; iter++)
        {
            if (TryRecoverOneSnapshot(method, graph, ptrSize, ref counter)
                || TryRecoverOneSynchronizedPhi(method, graph, ptrSize, ref counter))
            {
                changed = true;
                continue;
            }
            break;
        }
        return changed;
    }

    private static (Dictionary<LocalVariable, Instruction?> AllDefs, Dictionary<LocalVariable, Instruction> SingleDefs, Dictionary<Instruction, Block> BlockOf)
        BuildMaps(ISILControlFlowGraph graph)
    {
        var allDefs = new Dictionary<LocalVariable, Instruction?>();
        var singleDefs = new Dictionary<LocalVariable, Instruction>();
        var blockOf = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks)
        {
            foreach (var ins in block.Instructions)
            {
                blockOf[ins] = block;
                if (ins.Destination is LocalVariable dst)
                {
                    if (allDefs.ContainsKey(dst))
                    {
                        allDefs[dst] = null;
                        singleDefs.Remove(dst);
                    }
                    else
                    {
                        allDefs[dst] = ins;
                        singleDefs[dst] = ins;
                    }
                }
            }
        }
        return (allDefs, singleDefs, blockOf);
    }

    private static bool TryRecoverOneSnapshot(MethodAnalysisContext method, ISILControlFlowGraph graph, int ptrSize, ref int counter)
    {
        var (allDefs, singleDefs, blockOf) = BuildMaps(graph);

        foreach (var loadBlock in graph.Blocks)
        {
            var body = loadBlock.Instructions;
            for (var start = 0; start < body.Count; start++)
            {
                if (!TryMatchChunkLoad(body[start], out var firstDest, out var firstMem))
                    continue;
                if (!TryDescribeSourceChunk(graph, firstMem, allDefs, singleDefs, ptrSize,
                        out var key, out var elemType, out var firstRelOff, out var makeSrcOp, out var srcLocals))
                    continue;
                if (!IsValidWholeValueType(elemType, ptrSize, out var size, out var isClosedGenericOrAuto))
                    continue;
                var firstWidth = firstMem.WidthBits / 8;
                if (firstRelOff < 0 || firstRelOff + firstWidth > size)
                    continue;

                // Gather a contiguous (call-free, source-unclobbered) cluster of chunk loads for `key` in `loadBlock`.
                var covered = new bool[size];
                for (var b = (int)firstRelOff; b < firstRelOff + firstWidth; b++) covered[b] = true;
                var loads = new List<ChunkLoad> { new(body[start], firstDest, start, firstRelOff, firstWidth) };
                var complete = covered.All(x => x);

                for (var pos = start + 1; pos < body.Count && !complete; pos++)
                {
                    var ins = body[pos];
                    if (TryMatchChunkLoad(ins, out var chunkDest, out var chunkMem)
                        && TryDescribeSourceChunk(graph, chunkMem, allDefs, singleDefs, ptrSize,
                            out var chunkKey, out var chunkType, out var relOff, out _, out _)
                        && chunkKey.Equals(key)
                        && chunkType.FullName == elemType.FullName)
                    {
                        var w = chunkMem.WidthBits / 8;
                        if (relOff < 0 || relOff + w > size) break;
                        var overlap = false;
                        for (var b = (int)relOff; b < relOff + w; b++)
                            if (covered[b]) { overlap = true; break; }
                        if (overlap) break;
                        for (var b = (int)relOff; b < relOff + w; b++) covered[b] = true;
                        loads.Add(new ChunkLoad(ins, chunkDest, pos, relOff, w));
                        if (covered.All(x => x)) complete = true;
                        continue;
                    }
                    if (!MayInterleaveWithSourceLoad(ins, key.Owner))
                        break;
                }

                if (!complete) continue;
                // Keep ordinary single-chunk 16B non-array non-generic ByRef copies on existing paths.
                if (loads.Count == 1 && key.Kind != SourceKind.ArrayElem && size <= 16 && !isClosedGenericOrAuto)
                    continue;

                var firstLoadIdx = loads[0].BlockIndex;
                var lastLoadIdx = loads[^1].BlockIndex;
                // Ensure none of srcLocals is defined strictly between firstLoad and lastLoad so inserting at firstLoad is valid SSA.
                var insertAt = firstLoadIdx;
                if (srcLocals.Any(sl => singleDefs.TryGetValue(sl, out var sd) && blockOf.TryGetValue(sd, out var sb)
                    && sb == loadBlock && loadBlock.Instructions.IndexOf(sd) > firstLoadIdx && loadBlock.Instructions.IndexOf(sd) < lastLoadIdx))
                    continue;

                // Map each chunkLocal (and single-use narrow Move/IntegerExtract wrappers) to its chunk index.
                var chunkSpecs = loads.Select(l => (Local: l.Dest, RelOffset: l.RelOffset, WidthBytes: l.WidthBytes)).ToList();
                if (!VerifyAllUsesAreCompleteStoreClusters(
                        method, graph, allDefs, blockOf, elemType, size, isClosedGenericOrAuto,
                        chunkSpecs, new HashSet<Instruction>(loads.Select(l => l.Instruction)),
                        out var storeClusters, out var deadWrappers, out var clobberedSpecUses))
                    continue;

                if (storeClusters.Count == 0) continue;

                // Perform the rewrite!
                foreach (var (specCall, opIdx) in clobberedSpecUses)
                    specCall.SetOperand(opIdx, new VectorZeroLiteral());

                var snapLocal = new LocalVariable("structSnap" + ++counter,
                    new Register(null, "TEMP_STRUCT_SNAP_" + loadBlock.ID + "_" + counter), elemType);
                method.Locals.Add(snapLocal);

                var loadIns = new Instruction(loads[0].Instruction.Index, OpCode.Move, snapLocal, makeSrcOp());
                loadBlock.Instructions.Insert(insertAt, loadIns);

                foreach (var l in loads)
                {
                    l.Instruction.OpCode = OpCode.Nop;
                    l.Instruction.SetOperands();
                }
                foreach (var w in deadWrappers)
                {
                    w.OpCode = OpCode.Nop;
                    w.SetOperands();
                }
                foreach (var cluster in storeClusters)
                {
                    if (cluster.DestOwner.Type == null && cluster.DestOwner.Register.IsStorage
                        && cluster.DestOwner.Register.Name.StartsWith("native_stack_wide_"))
                        cluster.DestOwner.Type = elemType;
                    for (var s = 0; s < cluster.Stores.Count - 1; s++)
                    {
                        cluster.Stores[s].OpCode = OpCode.Nop;
                        cluster.Stores[s].SetOperands();
                    }
                    var lastStore = cluster.Stores[^1];
                    lastStore.OpCode = OpCode.Move;
                    lastStore.SetOperands(cluster.DestOp, snapLocal);
                }
                return true;
            }
        }

        return false;
    }

    private static bool TryRecoverOneSynchronizedPhi(MethodAnalysisContext method, ISILControlFlowGraph graph, int ptrSize, ref int counter)
    {
        var (allDefs, singleDefs, blockOf) = BuildMaps(graph);

        foreach (var mergeBlock in graph.Blocks)
        {
            var predCount = mergeBlock.Predecessors.Count;
            if (predCount < 2) continue;

            var phisByDest = new Dictionary<LocalVariable, Instruction>();
            foreach (var ins in mergeBlock.Instructions)
            {
                if (ins.OpCode == OpCode.Phi && ins.Destination is LocalVariable phiDest && ins.Operands.Count == predCount + 1)
                    phisByDest[phiDest] = ins;
            }
            if (phisByDest.Count < 2) continue;

            // Find any store in any block consuming one of these Phis to discover the target struct type & chunk layout.
            var triedPhiSets = new HashSet<LocalVariable>();
            foreach (var storeBlock in graph.Blocks)
            {
                var body = storeBlock.Instructions;
                for (var pos = 0; pos < body.Count; pos++)
                {
                    if (body[pos] is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable destLocal, Index: null, Scale: 0 } firstStore, var firstSrc] })
                        continue;
                    if (ResolveSimple(firstSrc, allDefs, firstStore.WidthBits) is not LocalVariable firstPhiDest
                        || !phisByDest.ContainsKey(firstPhiDest)
                        || !triedPhiSets.Add(firstPhiDest))
                        continue;

                    if (!TryResolveDest(firstStore, destLocal, body, pos, allDefs, ptrSize, null, 0, 0, graph, out var destInfo))
                        continue;
                    if (!IsValidWholeValueType(destInfo.Type, ptrSize, out var size, out var isClosedGenericOrAuto))
                        continue;

                    // Collect a complete chunk store cluster in `storeBlock` whose sources are distinct Phis in `mergeBlock`.
                    var covered = new bool[size];
                    var chunkPhis = new List<(Instruction Phi, LocalVariable Dest, long RelOffset, int WidthBytes)>();
                    var seenPhiDests = new HashSet<LocalVariable>();
                    var ok = true;

                    for (var k = pos; k < body.Count; k++)
                    {
                        var ins = body[k];
                        if (ins is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable wLocal, Index: null, Scale: 0 } st, var src] }
                            && st.IsLocalStorage == firstStore.IsLocalStorage && wLocal == destLocal
                            && st.Addend >= destInfo.BaseOffset && st.Addend < destInfo.BaseOffset + size)
                        {
                            var relOff = st.Addend - destInfo.BaseOffset;
                            var w = st.WidthBits / 8;
                            if (st.WidthBits is not (8 or 16 or 32 or 64 or 128) || relOff < 0 || relOff + w > size)
                            { ok = false; break; }
                            for (var b = (int)relOff; b < relOff + w; b++)
                            {
                                if (covered[b]) { ok = false; break; }
                                covered[b] = true;
                            }
                            if (!ok) break;
                            if (ResolveSimple(src, allDefs, st.WidthBits) is not LocalVariable pDest
                                || !phisByDest.TryGetValue(pDest, out var phiIns)
                                || !seenPhiDests.Add(pDest))
                            { ok = false; break; }
                            chunkPhis.Add((phiIns, pDest, relOff, w));
                            if (covered.All(x => x)) break;
                        }
                        else if (ins.IsCall || !ins.IsFallThrough || ins.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier)
                        {
                            ok = false; break;
                        }
                    }

                    if (!ok || chunkPhis.Count < 2 || !covered.All(x => x))
                        continue;

                    // Verify EVERY use of EVERY chunkPhi across the entire CFG is part of a complete store cluster of `destInfo.Type`.
                    var phiSpecs = chunkPhis.Select(c => (c.Dest, c.RelOffset, c.WidthBytes)).ToList();
                    if (!VerifyAllUsesAreCompleteStoreClusters(
                            method, graph, allDefs, blockOf, destInfo.Type, size, isClosedGenericOrAuto,
                            phiSpecs, [],
                            out var storeClusters, out var deadWrappers, out var clobberedSpecUses))
                        continue;
                    if (storeClusters.Count == 0) continue;

                    // Now verify EVERY predecessor edge `p` of `mergeBlock` produces a complete `destInfo.Type` (either all-zero or a single complete source).
                    var edgeActions = new List<(Block Pred, bool IsZero, Func<IOperand>? MakeSrcOp, List<Instruction>? LoadsToNop, int InsertIdx, List<(Instruction Call, int OpIdx)> SpecUses)>();
                    var allEdgesOk = true;
                    var phiSet = new HashSet<Instruction>(chunkPhis.Select(c => c.Phi));

                    for (var p = 0; p < predCount; p++)
                    {
                        var pred = mergeBlock.Predecessors[p];
                        var incoming = chunkPhis.Select(c => (Chunk: c, Val: ResolveSimple(c.Phi.Operands[p + 1], allDefs, c.WidthBytes * 8))).ToList();

                        if (incoming.All(x => IsZeroLiteral(x.Val) || IsZeroLocalStorageLoadInBlock(pred, x.Val, allDefs)))
                        {
                            edgeActions.Add((pred, true, null, null, -1, []));
                            continue;
                        }

                        // Otherwise every incoming operand must be a chunk load in `pred` from the SAME SourceKey of `destInfo.Type`.
                        SourceKey? edgeKey = null;
                        Func<IOperand>? edgeMakeSrc = null;
                        List<LocalVariable>? edgeSrcLocals = null;
                        var edgeLoads = new List<(Instruction Ins, LocalVariable Dest, int Idx)>();
                        var edgeSpecUses = new List<(Instruction Call, int OpIdx)>();
                        var edgeOk = true;

                        foreach (var (chunk, val) in incoming)
                        {
                            if (val is not LocalVariable loadDest
                                || !singleDefs.TryGetValue(loadDest, out var loadIns)
                                || !blockOf.TryGetValue(loadIns, out var loadBlk) || loadBlk != pred
                                || !TryMatchChunkLoad(loadIns, out var matchedDest, out var loadMem)
                                || matchedDest != loadDest
                                || loadMem.WidthBits != chunk.WidthBytes * 8
                                || !TryDescribeSourceChunk(graph, loadMem, allDefs, singleDefs, ptrSize,
                                    out var curKey, out var curType, out var curRelOff, out var curMakeSrc, out var curSrcLocals)
                                || curType.FullName != destInfo.Type.FullName
                                || curRelOff != chunk.RelOffset)
                            {
                                edgeOk = false; break;
                            }
                            if (edgeKey == null)
                            {
                                edgeKey = curKey;
                                edgeMakeSrc = curMakeSrc;
                                edgeSrcLocals = curSrcLocals;
                            }
                            else if (!edgeKey.Value.Equals(curKey))
                            {
                                edgeOk = false; break;
                            }

                            // Verify `loadDest` has no uses outside `chunk.Phi` (except speculative clobbered volatile XMM calls).
                            var isWin64VolXmm = method.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                                && loadDest.Register.Name is "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5";
                            foreach (var other in graph.Instructions)
                            {
                                if (ReferenceEquals(other, loadIns) || phiSet.Contains(other)) continue;
                                if (!DeadCodeEliminator.UsedLocals(other).Contains(loadDest)) continue;
                                if (isWin64VolXmm && NativeReferenceValueCopies.IsSpeculativeClobberedCallUse(graph, pred, loadIns, other, loadDest, out var opIdxs, method.AppContext))
                                {
                                    foreach (var idx in opIdxs) edgeSpecUses.Add((other, idx));
                                    continue;
                                }
                                edgeOk = false; break;
                            }
                            if (!edgeOk) break;
                            edgeLoads.Add((loadIns, loadDest, pred.Instructions.IndexOf(loadIns)));
                        }

                        if (!edgeOk || edgeKey == null || edgeMakeSrc == null)
                        { allEdgesOk = false; break; }

                        var minIdx = edgeLoads.Min(x => x.Idx);
                        var maxIdx = edgeLoads.Max(x => x.Idx);
                        var loadInsSet = new HashSet<Instruction>(edgeLoads.Select(x => x.Ins));
                        for (var idx = minIdx + 1; idx < maxIdx; idx++)
                        {
                            if (!loadInsSet.Contains(pred.Instructions[idx]) && !MayInterleaveWithSourceLoad(pred.Instructions[idx], edgeKey.Value.Owner))
                            { edgeOk = false; break; }
                        }
                        if (edgeSrcLocals!.Any(sl => singleDefs.TryGetValue(sl, out var sd) && blockOf.TryGetValue(sd, out var sb)
                            && sb == pred && pred.Instructions.IndexOf(sd) > minIdx && pred.Instructions.IndexOf(sd) < maxIdx))
                            edgeOk = false;

                        if (!edgeOk) { allEdgesOk = false; break; }
                        edgeActions.Add((pred, false, edgeMakeSrc, edgeLoads.Select(x => x.Ins).ToList(), minIdx, edgeSpecUses));
                    }

                    if (!allEdgesOk) continue;

                    // Rewrite!
                    foreach (var (specCall, opIdx) in clobberedSpecUses)
                        specCall.SetOperand(opIdx, new VectorZeroLiteral());
                    foreach (var act in edgeActions)
                        foreach (var (specCall, opIdx) in act.SpecUses)
                            specCall.SetOperand(opIdx, new VectorZeroLiteral());

                    var phiOperands = new List<IOperand>();
                    var mergedVal = new LocalVariable("structPhi" + ++counter,
                        new Register(null, "TEMP_STRUCT_PHI_" + mergeBlock.ID + "_" + counter), destInfo.Type);
                    method.Locals.Add(mergedVal);
                    phiOperands.Add(mergedVal);

                    for (var p = 0; p < predCount; p++)
                    {
                        var act = edgeActions[p];
                        var edgeLocal = new LocalVariable("structPhiIn" + ++counter,
                            new Register(null, "TEMP_STRUCT_PHI_IN_" + act.Pred.ID + "_" + counter), destInfo.Type);
                        method.Locals.Add(edgeLocal);
                        phiOperands.Add(edgeLocal);

                        if (act.IsZero)
                        {
                            var insertPos = act.Pred.Instructions.Count;
                            if (insertPos > 0 && !act.Pred.Instructions[insertPos - 1].IsFallThrough) insertPos--;
                            act.Pred.Instructions.Insert(insertPos, new Instruction(-1, OpCode.Move, edgeLocal, new VectorZeroLiteral()));
                        }
                        else
                        {
                            act.Pred.Instructions.Insert(act.InsertIdx, new Instruction(act.LoadsToNop![0].Index, OpCode.Move, edgeLocal, act.MakeSrcOp!()));
                            foreach (var l in act.LoadsToNop!)
                            {
                                l.OpCode = OpCode.Nop;
                                l.SetOperands();
                            }
                        }
                    }

                    var newPhi = new Instruction(chunkPhis[0].Phi.Index, OpCode.Phi);
                    newPhi.AddOperands(phiOperands);
                    mergeBlock.Instructions.Insert(0, newPhi);
                    foreach (var cp in chunkPhis)
                    {
                        cp.Phi.OpCode = OpCode.Nop;
                        cp.Phi.SetOperands();
                    }
                    foreach (var w in deadWrappers)
                    {
                        w.OpCode = OpCode.Nop;
                        w.SetOperands();
                    }
                    foreach (var cluster in storeClusters)
                    {
                        if (cluster.DestOwner.Type == null && cluster.DestOwner.Register.IsStorage
                            && cluster.DestOwner.Register.Name.StartsWith("native_stack_wide_"))
                            cluster.DestOwner.Type = destInfo.Type;
                        for (var s = 0; s < cluster.Stores.Count - 1; s++)
                        {
                            cluster.Stores[s].OpCode = OpCode.Nop;
                            cluster.Stores[s].SetOperands();
                        }
                        var lastStore = cluster.Stores[^1];
                        lastStore.OpCode = OpCode.Move;
                        lastStore.SetOperands(cluster.DestOp, mergedVal);
                    }
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsZeroLocalStorageLoadInBlock(Block pred, IOperand val, Dictionary<LocalVariable, Instruction?> allDefs)
    {
        if (val is not LocalVariable lv || !allDefs.TryGetValue(lv, out var def) || def == null)
            return false;
        if (def is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { IsLocalStorage: true, Base: LocalVariable slotBase, Index: null, Scale: 0 } loadMem] })
            return false;
        var idx = pred.Instructions.IndexOf(def);
        if (idx <= 0) return false;
        for (var k = idx - 1; k >= 0; k--)
        {
            var prev = pred.Instructions[k];
            if (prev.IsCall || prev.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier) return false;
            if (prev is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsLocalStorage: true, Base: LocalVariable wb, Index: null, Scale: 0 } wm, var wv] }
                && ReferenceEquals(wb, slotBase))
            {
                if (wm.Addend == loadMem.Addend && wm.WidthBits == loadMem.WidthBits)
                    return IsZeroLiteral(ResolveSimple(wv, allDefs, wm.WidthBits));
                var wEnd = wm.Addend + Math.Max(1, wm.WidthBits / 8);
                var lEnd = loadMem.Addend + Math.Max(1, loadMem.WidthBits / 8);
                if (wm.Addend < lEnd && wEnd > loadMem.Addend)
                    return false;
            }
        }
        return false;
    }

    private static bool VerifyAllUsesAreCompleteStoreClusters(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        Dictionary<LocalVariable, Instruction?> allDefs,
        Dictionary<Instruction, Block> blockOf,
        TypeAnalysisContext elemType,
        int size,
        bool isClosedGenericOrAuto,
        List<(LocalVariable Local, long RelOffset, int WidthBytes)> chunks,
        HashSet<Instruction> loadInsSet,
        out List<StoreCluster> storeClusters,
        out List<Instruction> deadWrappers,
        out List<(Instruction Call, int OpIdx)> clobberedSpecUses)
    {
        storeClusters = [];
        deadWrappers = [];
        clobberedSpecUses = [];
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        // Collect all effective uses of each chunk local (following trivial Move / same-width IntegerExtract aliases).
        var chunkByStore = new Dictionary<Instruction, (int ChunkIdx, LocalVariable DestLocal, MemoryOperand StoreMem)>();
        var wrapperSet = new HashSet<Instruction>();

        for (var ci = 0; ci < chunks.Count; ci++)
        {
            var (rootLocal, _, widthBytes) = chunks[ci];
            var queue = new Queue<LocalVariable>();
            var visited = new HashSet<LocalVariable> { rootLocal };
            queue.Enqueue(rootLocal);

            while (queue.Count > 0)
            {
                var cur = queue.Dequeue();
                var isWin64VolXmm = method.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                    && cur.Register.Name is "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5";
                var defIns = allDefs.TryGetValue(cur, out var d) ? d : null;
                var defBlk = defIns != null && blockOf.TryGetValue(defIns, out var db) ? db : null;

                foreach (var other in graph.Instructions)
                {
                    if (ReferenceEquals(other, defIns) || loadInsSet.Contains(other)) continue;
                    if (!DeadCodeEliminator.UsedLocals(other).Contains(cur)) continue;

                    // Trivial alias wrapper: `Move dst, cur` or `IntegerExtract dst, cur, widthBits, 0, 0`
                    if (other is { OpCode: OpCode.Move, Operands: [LocalVariable aliasDst, LocalVariable aliasSrc] } && aliasSrc == cur)
                    {
                        wrapperSet.Add(other);
                        if (visited.Add(aliasDst)) queue.Enqueue(aliasDst);
                        continue;
                    }
                    if (other is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable extDst, LocalVariable extSrc, Immediate extW, Immediate { Value: 0 }, Immediate { Value: 0 }] }
                        && extSrc == cur && extW.Value == widthBytes * 8)
                    {
                        wrapperSet.Add(other);
                        if (visited.Add(extDst)) queue.Enqueue(extDst);
                        continue;
                    }

                    // Store of this chunk into a destination memory operand or already-resolved FieldReference on a struct local/ByRef
                    if (other is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable dstLocal, Index: null, Scale: 0 } stMem, LocalVariable stSrc] }
                        && stSrc == cur && stMem.WidthBits == widthBytes * 8 && !KeyFunctionRecovery.ReadLocals(stMem).Contains(cur))
                    {
                        if (chunkByStore.ContainsKey(other)) return false;
                        chunkByStore[other] = (ci, dstLocal, stMem);
                        continue;
                    }
                    if (other is { OpCode: OpCode.Move, Operands: [FieldReference { Field.IsStatic: false, Local: LocalVariable dstFieldLocal } dstFr, LocalVariable dstFrSrc] }
                        && dstFrSrc == cur && !ReferenceEquals(dstFieldLocal, cur)
                        && TryGetFieldRefStoreWidth(dstFr, ptrSize) == widthBytes)
                    {
                        if (chunkByStore.ContainsKey(other)) return false;
                        var synthMem = new MemoryOperand(dstFieldLocal, addend: dstFr.Offset)
                        {
                            WidthBits = widthBytes * 8,
                            IsLocalStorage = dstFieldLocal.Register.IsStorage && dstFieldLocal.Type is not ByRefTypeAnalysisContext,
                        };
                        chunkByStore[other] = (ci, dstFieldLocal, synthMem);
                        continue;
                    }

                    // Speculative Win64 volatile XMM clobbered call argument
                    if (isWin64VolXmm && defIns != null && defBlk != null
                        && NativeReferenceValueCopies.IsSpeculativeClobberedCallUse(graph, defBlk, defIns, other, cur, out var opIdxs, method.AppContext))
                    {
                        foreach (var idx in opIdxs) clobberedSpecUses.Add((other, idx));
                        continue;
                    }

                    return false;
                }
            }
        }

        if (chunkByStore.Count == 0) return false;
        deadWrappers.AddRange(wrapperSet);

        // Group all matched stores into complete clusters by (block, destLocal, resolved dest baseOffset).
        var consumedStores = new HashSet<Instruction>();
        foreach (var storeBlock in graph.Blocks)
        {
            var body = storeBlock.Instructions;
            for (var pos = 0; pos < body.Count; pos++)
            {
                var ins = body[pos];
                if (consumedStores.Contains(ins) || !chunkByStore.TryGetValue(ins, out var firstInfo))
                    continue;
                if (!TryResolveDest(firstInfo.StoreMem, firstInfo.DestLocal, body, pos, allDefs, ptrSize,
                        elemType, size, chunks[firstInfo.ChunkIdx].RelOffset, graph, out var destInfo))
                    return false;
                if (destInfo.Type.FullName != elemType.FullName)
                    return false;

                var expectedBase = firstInfo.StoreMem.Addend - chunks[firstInfo.ChunkIdx].RelOffset;
                if (expectedBase != destInfo.BaseOffset)
                    return false;

                var seenChunks = new bool[chunks.Count];
                var groupStores = new List<Instruction>();
                var midAddrLocals = new HashSet<LocalVariable>();

                for (var k = pos; k < body.Count; k++)
                {
                    var curIns = body[k];
                    if (chunkByStore.TryGetValue(curIns, out var curInfo)
                        && !consumedStores.Contains(curIns)
                        && curInfo.DestLocal == firstInfo.DestLocal
                        && curInfo.StoreMem.IsLocalStorage == firstInfo.StoreMem.IsLocalStorage
                        && curInfo.StoreMem.Addend == expectedBase + chunks[curInfo.ChunkIdx].RelOffset)
                    {
                        if (seenChunks[curInfo.ChunkIdx]) return false;
                        seenChunks[curInfo.ChunkIdx] = true;
                        groupStores.Add(curIns);
                        if (seenChunks.All(x => x)) break;
                    }
                    else if (!loadInsSet.Contains(curIns) && !wrapperSet.Contains(curIns))
                    {
                        if (curIns.IsCall || !curIns.IsFallThrough || curIns.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier)
                            return false;
                        // Allow `Move addr, &firstInfo.DestLocal` (e.g. `lea rcx, [rbp-50h]` scheduled mid-copy
                        // before `call get_collider`), as long as `addr` is not observed before the cluster finishes!
                        if (curIns is { OpCode: OpCode.Move, Operands: [LocalVariable addrLocal, AddressOf { Target: LocalVariable addrTarget }] }
                            && ReferenceEquals(addrTarget, firstInfo.DestLocal))
                        {
                            midAddrLocals.Add(addrLocal);
                            continue;
                        }
                        if (midAddrLocals.Count > 0 && DeadCodeEliminator.UsedLocals(curIns).Any(midAddrLocals.Contains))
                            return false;
                        // Destination must not be read or overwritten mid-store-cluster.
                        if (DeadCodeEliminator.UsedLocals(curIns).Contains(firstInfo.DestLocal)
                            || ReferenceEquals(curIns.Destination, firstInfo.DestLocal)
                            || (destInfo.IsReturnBufferAlias && curIns.Operands.Any(op => op is MemoryOperand)))
                            return false;
                    }
                }

                if (!seenChunks.All(x => x)) return false;
                foreach (var s in groupStores) consumedStores.Add(s);
                storeClusters.Add(new StoreCluster(storeBlock, destInfo.DestOp, firstInfo.DestLocal, destInfo.IsReturnBufferAlias, groupStores));
            }
        }

        return consumedStores.Count == chunkByStore.Count;

        static int TryGetFieldRefStoreWidth(FieldReference fr, int pointerSize) => fr.Field switch
        {
            NativeFieldSpanAnalysisContext => 8,
            NativeScalarFieldAccessAnalysisContext s => s.WidthBytes,
            NativeAggregateFieldAnalysisContext => 16,
            _ => NativeScalarValueLayout.Width(fr.Field.FieldType)
                ?? (fr.Field.FieldType.IsValueType ? checked((int)TypeSizes.UnboxedSize(fr.Field.FieldType, pointerSize)) : pointerSize),
        };
    }

    private static bool TryMatchChunkLoad(Instruction ins, out LocalVariable dest, out MemoryOperand mem)
    {
        dest = null!;
        mem = default;
        if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable d, MemoryOperand m] }
            && m.WidthBits is 8 or 16 or 32 or 64 or 128 && m.RequiredAlignment == 0)
        {
            dest = d;
            mem = m;
            return true;
        }
        if (ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable id, _, MemoryOperand im, Immediate { Value: 32 or 64 } w, Immediate { Value: 0 }] }
            && im.WidthBits == w.Value && im.RequiredAlignment == 0)
        {
            dest = id;
            mem = im;
            return true;
        }
        return false;
    }

    private static bool TryDescribeSourceChunk(
        ISILControlFlowGraph graph,
        MemoryOperand mem,
        Dictionary<LocalVariable, Instruction?> allDefs,
        Dictionary<LocalVariable, Instruction> singleDefs,
        int ptrSize,
        out SourceKey key,
        out TypeAnalysisContext elemType,
        out long relOffset,
        out Func<IOperand> makeSrcOp,
        out List<LocalVariable> srcLocals)
    {
        key = default;
        elemType = null!;
        relOffset = 0;
        makeSrcOp = null!;
        srcLocals = [];

        // 1. Struct array element: `[arr + 0x20 + idx * elemSize + relOff]`
        if (StructArrayFieldRecovery.TryMatchArrayElementSlice(mem, singleDefs, ptrSize,
                out var arr, out var idxOp, out var arrElemType, out var elemRelOff))
        {
            var idxLocal = idxOp as LocalVariable;
            long? idxConst = idxOp is Immediate imm ? imm.Value : null;
            if (idxLocal == null && idxConst == null) return false;
            key = new SourceKey(SourceKind.ArrayElem, arr, idxLocal, idxConst, null);
            elemType = arrElemType;
            relOffset = elemRelOff;
            makeSrcOp = () => new ArrayAccess(arr, idxOp);
            srcLocals.Add(arr);
            if (idxLocal != null) srcLocals.Add(idxLocal);
            return true;
        }

        // 2. Direct struct local / storage / ByRef or struct field inside a typed owner
        if (mem is { Base: LocalVariable owner, Index: null, Scale: 0 })
        {
            var resolved = owner.Register.IsStorage ? owner : ResolveSimple(owner, allDefs, 64);
            if (resolved is not LocalVariable { Type: { } rawSrcType } value) return false;
            var srcType = rawSrcType is ByRefTypeAnalysisContext byRefSrc ? byRefSrc.ElementType : rawSrcType;
            if (srcType.IsValueType && !srcType.IsEnumType && NativeScalarValueLayout.Width(srcType) == null)
            {
                var sz = TypeSizes.UnboxedSize(srcType, ptrSize);
                if (sz is > 8 and <= 4096 && mem.Addend >= 0 && mem.Addend < sz && NativeReferenceValueCopies.IsSafeSource(graph, value, srcType.AppContext))
                {
                    owner.Type ??= rawSrcType;
                    key = new SourceKey(SourceKind.DirectLocal, owner, null, null, null);
                    elemType = srcType;
                    relOffset = mem.Addend;
                    makeSrcOp = rawSrcType is ByRefTypeAnalysisContext
                        ? () => new MemoryOperand(owner, addend: 0) { IsWholeValue = true }
                        : () => owner;
                    srcLocals.Add(owner);
                    return true;
                }
            }
            if (!mem.IsLocalStorage && srcType is not (ReferencedTypeAnalysisContext and not (GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext))
                && srcType is not PointerTypeAnalysisContext)
            {
                var srcField = NativeReferenceValueCopies.FindContainingStructField(srcType, mem.Addend, ptrSize);
                if (srcField != null && (!srcType.IsValueType || NativeReferenceValueCopies.IsSafeSource(graph, value, srcType.AppContext)))
                {
                    owner.Type ??= rawSrcType;
                    key = new SourceKey(SourceKind.StructField, owner, null, null, srcField);
                    elemType = srcField.FieldType;
                    relOffset = mem.Addend - srcField.Offset;
                    makeSrcOp = () => new FieldReference(srcField, owner, srcField.Offset);
                    srcLocals.Add(owner);
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryResolveDest(
        MemoryOperand firstStore,
        LocalVariable destination,
        List<Instruction> body,
        int position,
        Dictionary<LocalVariable, Instruction?> allDefs,
        int ptrSize,
        TypeAnalysisContext? expectedElemType,
        int expectedSize,
        long firstChunkRelOffset,
        ISILControlFlowGraph graph,
        out DestInfo info)
    {
        info = null!;
        var resolvedDest = destination.Register.IsStorage ? destination : ResolveSimple(destination, allDefs, 64) as LocalVariable ?? destination;
        var isReturnBufferAlias = resolvedDest.Name == "returnBuffer";
        var destType = destination.Type ?? (isReturnBufferAlias ? resolvedDest.Type : null);
        LocalVariable? addFieldOwner = null;
        long addFieldBaseOffset = 0;

        if (destType == null && !firstStore.IsLocalStorage
            && destination.Register.IsStorage && destination.Register.Name.StartsWith("native_stack_wide_")
            && expectedElemType != null && expectedSize > 0
            && firstStore.Addend == firstChunkRelOffset
            && AllWideStorageAccessesWithinBounds(graph, destination, expectedSize))
        {
            info = new DestInfo(destination, expectedElemType, 0, true, false, destination);
            return true;
        }

        if (destType == null && !firstStore.IsLocalStorage
            && allDefs.TryGetValue(destination, out var destDef)
            && destDef is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: { } addOwnerType } addOwner, Immediate addOff] }
            && addOff.Value > 0)
        {
            addFieldOwner = addOwner;
            addFieldBaseOffset = addOff.Value;
            destType = addOwnerType;
        }
        if (destType == null) return false;

        TypeAnalysisContext? type = null;
        long baseOffset = 0;
        FieldAnalysisContext? targetField = null;
        var isStorageLocal = addFieldOwner == null && (firstStore.IsLocalStorage || destination.Register.IsStorage || isReturnBufferAlias);

        if (addFieldOwner == null && (isStorageLocal || destType is ByRefTypeAnalysisContext { ElementType.IsValueType: true }))
        {
            var candidate = destType is ByRefTypeAnalysisContext byRefDest ? byRefDest.ElementType : destType;
            if (candidate.IsValueType && !candidate.IsEnumType)
            {
                var candidateSize = TypeSizes.UnboxedSize(candidate, ptrSize);
                if (isStorageLocal && (NativeReferenceValueCopies.ContainsReferences(candidate) || candidate is GenericInstanceTypeAnalysisContext || candidateSize > 8)
                    || !isStorageLocal && candidateSize > 8 && candidateSize <= 4096)
                    type = candidate;
            }
        }
        if (type == null && !firstStore.IsLocalStorage)
        {
            var ownerType = destType is ByRefTypeAnalysisContext b ? b.ElementType : destType;
            if (ownerType != null && ownerType is not (ReferencedTypeAnalysisContext and not (GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext))
                && ownerType is not PointerTypeAnalysisContext)
            {
                var matched = NativeReferenceValueCopies.FindContainingStructField(ownerType, addFieldBaseOffset + firstStore.Addend, ptrSize);
                if (matched != null)
                {
                    targetField = matched;
                    type = matched.FieldType;
                    baseOffset = matched.Offset - addFieldBaseOffset;
                }
            }
        }
        else if (type != null && isStorageLocal && targetField == null && firstStore.Addend > 0)
        {
            var subField = NativeReferenceValueCopies.FindContainingStructField(type, firstStore.Addend, ptrSize);
            if (subField != null && firstStore.Addend == subField.Offset)
            {
                var writesOuterBase = false;
                for (var probe = position; probe < body.Count; probe++)
                {
                    var pi = body[probe];
                    if (pi.IsCall || !pi.IsFallThrough) break;
                    if (pi is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable pw, Index: null, Scale: 0 } ps, _] }
                        && pw == destination && ps.Addend == 0)
                    { writesOuterBase = true; break; }
                }
                if (!writesOuterBase)
                {
                    targetField = subField;
                    type = subField.FieldType;
                    baseOffset = subField.Offset;
                    isStorageLocal = false;
                }
            }
        }
        if (type == null || !type.IsValueType || type.IsEnumType) return false;

        IOperand dstOp = targetField != null
            ? new FieldReference(targetField, addFieldOwner ?? destination, targetField.Offset)
            : isReturnBufferAlias || destination.Type is ByRefTypeAnalysisContext
                ? new MemoryOperand(destination, addend: 0) { IsWholeValue = true }
                : destination;
        info = new DestInfo(dstOp, type, baseOffset, isStorageLocal, isReturnBufferAlias, addFieldOwner ?? destination);
        return true;
    }

    private static bool AllWideStorageAccessesWithinBounds(ISILControlFlowGraph graph, LocalVariable wideLocal, int size)
    {
        foreach (var ins in graph.Instructions)
        {
            foreach (var op in ins.Operands)
            {
                if (op is MemoryOperand m && ReferenceEquals(m.Base, wideLocal))
                {
                    if (m.Index != null || m.Scale != 0) return false;
                    var w = Math.Max(1, m.WidthBits / 8);
                    if (m.Addend < 0 || m.Addend + w > size) return false;
                }
            }
        }
        return true;
    }

    private static bool IsValidWholeValueType(TypeAnalysisContext type, int ptrSize, out int size, out bool isClosedGenericOrAuto)
    {
        size = 0;
        isClosedGenericOrAuto = false;
        if (!type.IsValueType || type.IsEnumType) return false;

        var rawSize = TypeSizes.UnboxedSize(type, ptrSize);
        if (rawSize is <= 8 or > 4096) return false;

        isClosedGenericOrAuto = type is GenericInstanceTypeAnalysisContext
            || (NativeStackValueArguments.HasNestedAutoOrGenericLayout(type)
                && (rawSize > 16 || NativeReferenceValueCopies.ContainsReferences(type)));
        if (isClosedGenericOrAuto)
        {
            if (!NativeStackValueArguments.IsManagedWholeValueLayout(type)) return false;
            size = (int)rawSize;
            return true;
        }
        if (NativeReferenceValueCopies.ContainsReferences(type))
        {
            try
            {
                size = NativeReferenceValueCopies.RequireCompleteLayout(type);
                return size > 8;
            }
            catch (DecompilerException) { return false; }
        }
        try
        {
            NativeStackValueArguments.RequireStorageLayout(type, emitted: false, allowReferences: false);
            size = (int)rawSize;
            return true;
        }
        catch (DecompilerException) { return false; }
    }

    private static bool MayInterleaveWithSourceLoad(Instruction ins, LocalVariable sourceOwner)
    {
        if (ins.IsCall || !ins.IsFallThrough || ins.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier or OpCode.AtomicOr or OpCode.CompareExchange)
            return false;
        if (ins.OpCode == OpCode.Move && ins.Operands.Count > 0)
        {
            // Stores to a private stack local storage different from sourceOwner cannot alias the source.
            if (ins.Operands[0] is MemoryOperand mem)
                return (mem.IsLocalStorage || (mem.Base is LocalVariable ml && ml.Register.IsStorage))
                    && !ReferenceEquals(mem.Base, sourceOwner);
            if (ins.Operands[0] is FieldReference or ArrayAccess)
                return false;
        }
        return true;
    }

    private static bool IsZeroLiteral(IOperand op) =>
        op is VectorZeroLiteral or Immediate { Value: 0 } or DoubleLiteral { Value: 0.0 } or FloatLiteral { Value: 0.0f };

    private static IOperand ResolveSimple(IOperand operand, Dictionary<LocalVariable, Instruction?> allDefs, int expectedWidthBits)
    {
        var visited = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && visited.Add(local) && allDefs.TryGetValue(local, out var def) && def != null)
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, LocalVariable or VectorZeroLiteral or Immediate or FloatLiteral or DoubleLiteral] })
            {
                operand = def.Operands[1];
                continue;
            }
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, Immediate { Value: 0 }, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
            {
                return new Immediate(0);
            }
            if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, LocalVariable extSrc, Immediate extW, Immediate { Value: 0 }, Immediate { Value: 0 }] }
                && extW.Value == expectedWidthBits)
            {
                operand = extSrc;
                continue;
            }
            break;
        }
        return operand;
    }
}
