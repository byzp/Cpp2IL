using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recovers IL2CPP's inlined value-type unboxing check:
//   checkBlock:
//     targetElem = [typeof(V) + 0x40]
//     objElem    = [obj->klass + 0x40]
//     if (objElem != targetElem) goto throwBlock (Call RaiseInvalidCast(obj, typeof(V)))
//   okBlock:
//     val = [obj + 0x10] (width matching V's scalar/unboxed size)
// Replaces the check + throw block + [obj+0x10] load with `OpCode.UnboxAny val, V, obj`
// (CIL `unbox.any V`) when `V` is a closed, non-nullable scalar value type whose boxed
// representation has exact element_class equality (and `obj != null` is already proven
// or preserves NullReferenceException via `unbox.any V` which throws NRE on null!).
internal static class UnboxRecovery
{
    private const long ElementClassOffset64 = 0x40;
    private const long BoxedPayloadOffset64 = 0x10;

    internal static bool Run(MethodAnalysisContext method, Func<ulong, bool>? isInvalidCastRaiser = null)
    {
        if (method.AppContext.Binary.is32Bit || method.AppContext.MetadataVersion is < 27 or > 31.1f)
            return false;

        var cfg = method.ControlFlowGraph!;
        var checkRaiser = isInvalidCastRaiser ?? (va => X86ExceptionHelpers.IsInvalidCastRaiser(method.AppContext, va));
        if (!cfg.Instructions.Any(i => i.IsCall && i.Operands.Count >= 3 && i.Operands[0] is Immediate target
                && checkRaiser(target.UnsignedValue)))
            return false;

        var changed = false;
        while (TryRecoverOne(method, cfg, checkRaiser))
            changed = true;

        if (changed)
        {
            DeadCodeEliminator.Run(method);
            cfg.RemoveUnreachableBlocks();
            method.DominatorInfo = new DominatorInfo(cfg);
        }
        return changed;
    }

    private static bool TryRecoverOne(MethodAnalysisContext method, ISILControlFlowGraph cfg, Func<ulong, bool> isInvalidCastRaiser)
    {
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);

        foreach (var checkBlock in cfg.Blocks.ToList())
        {
            if (checkBlock.Successors.Count != 2
                || checkBlock.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } checkJump)
                continue;

            if (ElementClassPredicate(checkJump.Operands[1], definitions, new HashSet<LocalVariable>()) is not { } pred)
                continue;

            var valueType = pred.TargetType;
            // Restrict to closed, non-Nullable value types where `unbox.any V` matches IL2CPP's
            // element_class check + NullReferenceException on null.
            if (!IsSupportedScalarValueType(valueType)) continue;
            var expectedWidthBitsOpt = NativeScalarValueLayout.Width(valueType) is { } scalarB
                ? scalarB * 8
                : NativeScalarValueLayout.AbiRegisterWidth(valueType);
            var hasScalarFastPath = expectedWidthBitsOpt is 8 or 16 or 32 or 64;
            var expectedWidthBits = hasScalarFastPath ? expectedWidthBitsOpt!.Value : 0;

            var obj = pred.Object;
            var target = JumpTarget(cfg, checkJump);
            if (target == null || !checkBlock.Successors.Contains(target)) continue;
            var other = checkBlock.Successors.Single(s => s != target);
            var throwBlock = pred.IsEqual ? other : target;
            var okBlock = pred.IsEqual ? target : other;

            if (okBlock == checkBlock || okBlock == cfg.ExitBlock || okBlock.Predecessors is not [var okPred] || okPred != checkBlock)
                continue;

            if (!IsMatchingThrowBlock(throwBlock, obj, valueType, definitions, isInvalidCastRaiser))
                continue;

            // Find the payload load `[obj + 0x10]` in `okBlock` first (direct fast path), OR across blocks
            // dominated by `okBlock` (when MSVC scheduled e.g. a field load + null-check guard between the
            // element_class check and the payload load), OR field-wise/multi-chunk loads for structs.
            if (hasScalarFastPath && TryFindPayloadLoadInBlock(okBlock, obj, expectedWidthBits, definitions, out var payloadLoad, out var payloadAddrAdd))
            {
                if (payloadLoad!.Destination is not LocalVariable unboxedDest) continue;
                payloadLoad.OpCode = OpCode.UnboxAny;
                payloadLoad.SetOperands(unboxedDest, valueType, obj);
                unboxedDest.Type = valueType;
                if (payloadAddrAdd != null && payloadAddrAdd.Destination is LocalVariable addrLocal
                    && !cfg.Instructions.Any(i => !ReferenceEquals(i, payloadAddrAdd) && DeadCodeEliminator.UsedLocals(i).Contains(addrLocal)))
                {
                    payloadAddrAdd.OpCode = OpCode.Nop;
                    payloadAddrAdd.SetOperands();
                }
            }
            else if (hasScalarFastPath && TryRecoverDominatedScalarLoads(method, cfg, okBlock, checkJump, obj, valueType, expectedWidthBits, definitions))
            {
                // Handled by single-width dominated scalar path.
            }
            else if (TryRecoverWholeStructPayloadLoads(method, cfg, okBlock, throwBlock, checkJump, obj, valueType, definitions))
            {
                // Handled by 128-bit single-load or contiguous multi-chunk struct copy unbox path.
            }
            else if (TryRecoverStructFieldPayloadLoads(method, cfg, okBlock, checkJump, obj, valueType, definitions))
            {
                // Handled by multi-field/multi-chunk struct payload unbox path.
            }
            else
            {
                continue;
            }

            // 2. Replace `checkBlock`'s conditional jump to `throwBlock` with unconditional `Jump okBlock`.
            checkBlock.Instructions.RemoveAt(checkBlock.Instructions.Count - 1);
            checkBlock.Instructions.Add(new Instruction(checkJump.Index, OpCode.Jump, okBlock));

            checkBlock.Successors.Remove(throwBlock);
            throwBlock.Predecessors.Remove(checkBlock);
            if (throwBlock.Predecessors.Count == 0)
            {
                foreach (var s in throwBlock.Successors) s.Predecessors.Remove(throwBlock);
                cfg.Blocks.Remove(throwBlock);
            }
            checkBlock.CalculateBlockType();

            // 3. Clean up dead `[typeof(V)+0x40]`, `[klass+0x40]`, and `[obj+0]` metadata reads.
            DeadCodeEliminator.Run(method);
            var usedAfter = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
            foreach (var readIns in new[] { pred.TargetElemLoad, pred.ObjElemLoad, pred.KlassLoad })
            {
                if (readIns != null && readIns.Destination is LocalVariable dst && !usedAfter.Contains(dst))
                {
                    readIns.OpCode = OpCode.Nop;
                    readIns.SetOperands();
                }
            }
            DeadCodeEliminator.Run(method);
            usedAfter = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
            if (pred.KlassLoad != null && pred.KlassLoad.Destination is LocalVariable kDst && !usedAfter.Contains(kDst))
            {
                pred.KlassLoad.OpCode = OpCode.Nop;
                pred.KlassLoad.SetOperands();
                DeadCodeEliminator.Run(method);
            }
            return true;
        }
        return false;
    }

    private static bool TryRecoverDominatedScalarLoads(MethodAnalysisContext method, ISILControlFlowGraph cfg,
        Block okBlock, Instruction checkJump, LocalVariable obj, TypeAnalysisContext valueType, int expectedWidthBits,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var dominators = new DominatorInfo(cfg);
        var dominatedLoads = new List<(Instruction Load, Instruction? AddrAdd)>();
        foreach (var domBlock in cfg.Blocks)
        {
            if (!dominators.Dominates(okBlock, domBlock)) continue;
            foreach (var ins in domBlock.Instructions)
            {
                if (TryMatchPayloadLoad(ins, obj, expectedWidthBits, definitions, out var addrAdd))
                {
                    dominatedLoads.Add((ins, addrAdd));
                    continue;
                }
                if (ins.Destination is MemoryOperand { Base: LocalVariable wb } && MetadataValueProof.SameValue(wb, obj, definitions))
                    return false;
                if (ins.IsCall && ins.Operands.Any(o => o is LocalVariable lv && MetadataValueProof.SameValue(lv, obj, definitions)))
                    return false;
            }
        }
        if (dominatedLoads.Count == 0) return false;

        var unboxedTmp = new LocalVariable("unboxed_" + okBlock.ID,
            new Register(null, "UNBOX_TMP_" + okBlock.ID), valueType);
        method.Locals.Add(unboxedTmp);
        var insertPos = 0;
        while (insertPos < okBlock.Instructions.Count && okBlock.Instructions[insertPos].OpCode == OpCode.Phi)
            insertPos++;
        okBlock.Instructions.Insert(insertPos, new Instruction(checkJump.Index, OpCode.UnboxAny, unboxedTmp, valueType, obj));

        foreach (var (domLoad, addrAdd) in dominatedLoads)
        {
            if (domLoad.Destination is not LocalVariable loadDest) continue;
            if (domLoad.OpCode == OpCode.Move)
            {
                domLoad.SetOperand(1, unboxedTmp);
                if (loadDest.Type == null) loadDest.Type = valueType;
            }
            else if (domLoad.OpCode == OpCode.IntegerInsert)
            {
                if (domLoad.Operands is [_, _, MemoryOperand { ClearUpper32: true }, Immediate { Value: 32 }, Immediate { Value: 0 }]
                    || domLoad.Operands is [_, _, MemoryOperand { WidthBits: 32 }, Immediate { Value: 32 }, Immediate { Value: 0 }])
                    domLoad.SetOperand(1, new Immediate(0));
                domLoad.SetOperand(2, unboxedTmp);
            }
            else if (domLoad.OpCode == OpCode.IntegerExtract)
            {
                domLoad.SetOperand(1, unboxedTmp);
            }
            if (addrAdd != null && addrAdd.Destination is LocalVariable addrLocal
                && !cfg.Instructions.Any(i => !ReferenceEquals(i, addrAdd) && DeadCodeEliminator.UsedLocals(i).Contains(addrLocal)))
            {
                addrAdd.OpCode = OpCode.Nop;
                addrAdd.SetOperands();
            }
        }
        return true;
    }

    // Recovers whole-struct unboxing for:
    //  (1) 16-byte closed non-Nullable value types loaded via a single 128-bit `Move dst, [obj+0x10]`
    //      (e.g. UnityEngine.Quaternion, System.Decimal, Color, Vector4, Rect); and
    //  (2) >8B closed non-Nullable value types copied chunk-by-chunk from `[obj+0x10 .. +0x10+size)`
    //      into a storage destination local (e.g. 24-byte `KeyValuePair<string, ES3Data>` in ES3Writer::Merge).
    private static bool TryRecoverWholeStructPayloadLoads(MethodAnalysisContext method, ISILControlFlowGraph cfg,
        Block okBlock, Block throwBlock, Instruction checkJump, LocalVariable obj, TypeAnalysisContext valueType,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (valueType.IsEnumType) return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var unboxedSize = TypeSizes.UnboxedSize(valueType, ptrSize);
        if (unboxedSize <= 8 || unboxedSize > 4096) return false;

        // Case 1: 16-byte value type loaded directly via `Move dst, [obj + 0x10]` (128-bit) in `okBlock`.
        if (unboxedSize == 16)
        {
            foreach (var ins in okBlock.Instructions)
            {
                if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable dst, MemoryOperand { Base: LocalVariable mb, Index: null, Scale: 0, IsLocalStorage: false, WidthBits: 128 } mem] }
                    && mem.Addend == 0x10 && MetadataValueProof.SameValue(mb, obj, definitions))
                {
                    ins.OpCode = OpCode.UnboxAny;
                    ins.SetOperands(dst, valueType, obj);
                    dst.Type = valueType;
                    return true;
                }
                if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump)
                    break;
            }
        }

        // Case 2: Contiguous multi-chunk copy from `[obj + 0x10 .. + 0x10 + unboxedSize)` into a storage local in `okBlock`.
        var size = checked((int)unboxedSize);
        var covered = new bool[size];
        var loads = new List<(Instruction Ins, LocalVariable Reg, int RelOff, int WidthBytes)>();
        var stores = new List<(Instruction Ins, LocalVariable Dst, int RelOff, int WidthBytes)>();
        LocalVariable? copyDst = null;

        for (var i = 0; i < okBlock.Instructions.Count; i++)
        {
            var ins = okBlock.Instructions[i];
            if (ins.OpCode == OpCode.Nop) continue;
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                break;

            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable loadReg, MemoryOperand { Base: LocalVariable lb, Index: null, Scale: 0, IsLocalStorage: false } lm] }
                && MetadataValueProof.SameValue(lb, obj, definitions)
                && lm.Addend >= 0x10 && lm.WidthBits is 8 or 16 or 32 or 64 or 128)
            {
                var rel = (int)(lm.Addend - 0x10);
                var w = lm.WidthBits / 8;
                if (rel < 0 || rel + w > size) return false;
                loads.Add((ins, loadReg, rel, w));
                continue;
            }

            if (ins is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable sb, Index: null, Scale: 0 } sm, LocalVariable srcReg] }
                && sb.Register.IsStorage && sm.WidthBits is 8 or 16 or 32 or 64 or 128)
            {
                var matchedLoad = loads.LastOrDefault(l => ReferenceEquals(l.Reg, srcReg));
                if (matchedLoad.Ins == null) continue;
                var w = sm.WidthBits / 8;
                if (w != matchedLoad.WidthBytes || sm.Addend != matchedLoad.RelOff) return false;
                if (copyDst != null && !ReferenceEquals(copyDst, sb)) return false;
                if (sb.Type != null && !NativeMethodInfoDispatchRecovery.SameType(sb.Type, valueType)) return false;
                copyDst = sb;
                for (var b = matchedLoad.RelOff; b < matchedLoad.RelOff + w; b++)
                {
                    if (covered[b]) return false;
                    covered[b] = true;
                }
                stores.Add((ins, sb, matchedLoad.RelOff, w));
                if (covered.All(x => x)) break;
            }
        }

        if (copyDst == null || loads.Count < 2 || stores.Count != loads.Count || !covered.All(x => x))
            return false;

        // Verify none of the chunk registers escape outside `stores` except into `throwBlock` (when being deleted)
        // or callee-unused speculative native argument slots (reached directly or transitively through Move/Phi).
        var storeSet = new HashSet<Instruction>(stores.Select(s => s.Ins));
        var loadSet = new HashSet<Instruction>(loads.Select(l => l.Ins));
        var throwSet = throwBlock.Predecessors.Count == 1 ? new HashSet<Instruction>(throwBlock.Instructions) : null;
        var benignSpeculativeClears = new List<(Instruction Call, int OpIdx, bool IsXmm)>();
        foreach (var l in loads)
        {
            var reached = new HashSet<LocalVariable> { l.Reg };
            var queue = new Queue<LocalVariable>();
            queue.Enqueue(l.Reg);
            while (queue.Count > 0)
            {
                var cur = queue.Dequeue();
                foreach (var other in cfg.Instructions)
                {
                    if (storeSet.Contains(other) || loadSet.Contains(other)) continue;
                    if (throwSet != null && throwSet.Contains(other)) continue;
                    if (!DeadCodeEliminator.UsedLocals(other).Contains(cur)) continue;
                    if (other is { OpCode: OpCode.Move or OpCode.Phi, Destination: LocalVariable nextLocal }
                        && other.Operands.Skip(1).All(o => !ReferenceEquals(o, cur) || o is LocalVariable))
                    {
                        if (reached.Add(nextLocal)) queue.Enqueue(nextLocal);
                        continue;
                    }
                    if (other.IsCall)
                    {
                        var argStart = other.OpCode == OpCode.Call ? 2 : 1;
                        var allBenign = true;
                        for (var oi = 0; oi < other.Operands.Count; oi++)
                        {
                            if (other.OpCode == OpCode.Call && oi == 1) continue;
                            var op = other.Operands[oi];
                            if (ReferenceEquals(op, cur))
                            {
                                if (oi >= argStart && NativeReferenceValueCopies.CalleeDoesNotReadRegArg(method.AppContext, other, oi))
                                {
                                    benignSpeculativeClears.Add((other, oi, cur.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)));
                                    continue;
                                }
                                allBenign = false;
                                break;
                            }
                            if (oi != 0 && KeyFunctionRecovery.ReadLocals(op).Contains(cur))
                            {
                                allBenign = false;
                                break;
                            }
                        }
                        if (allBenign) continue;
                    }
                    return false;
                }
            }
        }
        foreach (var other in cfg.Instructions)
        {
            foreach (var op in other.Operands)
            {
                if (op is MemoryOperand m && ReferenceEquals(m.Base, copyDst))
                {
                    if (m.Index != null || m.Scale != 0) return false;
                    var mw = System.Math.Max(1, m.WidthBits / 8);
                    if (m.Addend < 0 || m.Addend + mw > size) return false;
                }
            }
        }

        // Neutralize any surviving callee-unused speculative slots so dead Move/Phi chains collapse cleanly.
        foreach (var (specCall, opIdx, isXmm) in benignSpeculativeClears)
            specCall.SetOperand(opIdx, isXmm ? NativeReferenceValueCopies.DefaultClobberedArg(specCall, opIdx) : new Immediate(0));

        // Rewrite into `UnboxAny copyDst, valueType, obj`!
        copyDst.Type = valueType;
        foreach (var l in loads) { l.Ins.OpCode = OpCode.Nop; l.Ins.SetOperands(); }
        for (var s = 0; s < stores.Count - 1; s++)
        {
            stores[s].Ins.OpCode = OpCode.Nop;
            stores[s].Ins.SetOperands();
        }
        var lastStore = stores[^1].Ins;
        lastStore.OpCode = OpCode.UnboxAny;
        lastStore.SetOperands(copyDst, valueType, obj);
        return true;
    }

    // Recovers multi-field / multi-chunk struct unboxing (e.g. `Vector3` loaded as 8B `x__word64` + 4B `z`,
    // or `ValueTuple<float, float>` loaded as 4B `Item1` + 4B `Item2`) by emitting `UnboxAny unboxedTmp, V, obj`
    // and rewriting each `[obj + 0x10 + relOff]` load to read `unboxedTmp.<fieldOrSpan>`.
    private static bool TryRecoverStructFieldPayloadLoads(MethodAnalysisContext method, ISILControlFlowGraph cfg,
        Block okBlock, Instruction checkJump, LocalVariable obj, TypeAnalysisContext valueType,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        if (valueType.IsEnumType) return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var unboxedSize = TypeSizes.UnboxedSize(valueType, ptrSize);
        if (unboxedSize <= 0 || unboxedSize > 4096) return false;

        var dominators = new DominatorInfo(cfg);
        var matchedLoads = new List<(Instruction Load, int MemOpIdx, FieldAnalysisContext ResolvedField, long RelOffset, bool ZeroUpper32)>();

        foreach (var domBlock in cfg.Blocks)
        {
            if (!dominators.Dominates(okBlock, domBlock)) continue;
            foreach (var ins in domBlock.Instructions)
            {
                if (ins.Destination is MemoryOperand { Base: LocalVariable wb } && MetadataValueProof.SameValue(wb, obj, definitions))
                    return false;
                if (ins.IsCall && ins.Operands.Any(o => o is LocalVariable lv && MetadataValueProof.SameValue(lv, obj, definitions)))
                    return false;

                MemoryOperand? mem = null;
                var memOpIdx = -1;
                var zeroUpper32 = false;
                if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, IsLocalStorage: false } mMove] })
                {
                    mem = mMove;
                    memOpIdx = 1;
                }
                else if (ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable, _, MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, IsLocalStorage: false } mIns, Immediate { Value: 32 }, Immediate { Value: 0 }] }
                    && mIns.WidthBits == 32)
                {
                    mem = mIns;
                    memOpIdx = 2;
                    zeroUpper32 = true;
                }
                else if (ins is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable, Index: null, Scale: 0, IsLocalStorage: false } mExt, Immediate wExt, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                    && mExt.WidthBits == wExt.Value)
                {
                    mem = mExt;
                    memOpIdx = 1;
                }

                if (mem is not { Base: LocalVariable memBase } m) continue;
                if (!MetadataValueProof.SameValue(memBase, obj, definitions)) continue;
                if (m.Addend < 0x10) continue;
                var relOff = m.Addend - 0x10;
                var widthBytes = m.WidthBits / 8;
                if (widthBytes is not (1 or 2 or 4 or 8) || relOff < 0 || relOff + widthBytes > unboxedSize)
                    return false;

                var resolvedField = ResolveStructPayloadField(valueType, relOff, m, ptrSize);
                if (resolvedField == null) return false;
                matchedLoads.Add((ins, memOpIdx, resolvedField, relOff, zeroUpper32));
            }
        }
        if (matchedLoads.Count == 0) return false;

        var unboxedTmp = new LocalVariable("unboxed_" + okBlock.ID,
            new Register(null, "UNBOX_TMP_" + okBlock.ID), valueType);
        method.Locals.Add(unboxedTmp);
        var insertPos = 0;
        while (insertPos < okBlock.Instructions.Count && okBlock.Instructions[insertPos].OpCode == OpCode.Phi)
            insertPos++;
        okBlock.Instructions.Insert(insertPos, new Instruction(checkJump.Index, OpCode.UnboxAny, unboxedTmp, valueType, obj));

        foreach (var (load, memOpIdx, resolvedField, relOff, zeroUpper32) in matchedLoads)
        {
            var fieldRef = new FieldReference(resolvedField, unboxedTmp, (int)relOff);
            if (zeroUpper32)
            {
                // x86-64 `mov r32, [mem]` zero-extends bits 32..63; replace any dead previous register value
                // (which may hold typeof(Il2CppClass<V>)) with 0 so dead metadata pointers vanish cleanly.
                load.SetOperand(1, new Immediate(0));
            }
            load.SetOperand(memOpIdx, fieldRef);
            if (load.OpCode == OpCode.Move && load.Destination is LocalVariable dst && dst.Type == null)
                dst.Type = resolvedField.FieldType;
        }
        return true;
    }

    private static FieldAnalysisContext? ResolveStructPayloadField(TypeAnalysisContext valueType, long relOff, MemoryOperand mem, int ptrSize)
    {
        var widthBytes = mem.WidthBits / 8;
        // 1. Exact instance field at relOff matching widthBytes (works for both ordinary and closed GenericInstance structs).
        if (GenericInstanceFieldLayout.FindFieldAtOffset(valueType, relOff) is { } exactField)
        {
            var fWidth = NativeScalarValueLayout.Width(exactField.FieldType)
                ?? (!exactField.FieldType.IsValueType ? (int?)ptrSize : null);
            if (fWidth == widthBytes)
                return exactField;
            // 8-byte adjacent-dword span (e.g. Vector3.x + Vector3.y) on sequential/explicit layout structs.
            if (widthBytes == 8 && fWidth == 4)
            {
                try
                {
                    return NativeFieldSpanAnalysisContext.Create(exactField, mem.IsFloatingPoint);
                }
                catch (DecompilerException)
                {
                    return null;
                }
            }
        }
        return null;
    }

    private static bool TryFindPayloadLoadInBlock(Block block, LocalVariable obj, int expectedWidthBits,
        Dictionary<LocalVariable, Instruction> definitions, out Instruction? payloadLoad, out Instruction? payloadAddrAdd)
    {
        payloadLoad = null;
        payloadAddrAdd = null;
        foreach (var ins in block.Instructions)
        {
            if (TryMatchPayloadLoad(ins, obj, expectedWidthBits, definitions, out payloadAddrAdd))
            {
                payloadLoad = ins;
                return true;
            }
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump)
                break;
        }
        return false;
    }

    private static bool TryMatchPayloadLoad(Instruction ins, LocalVariable obj, int expectedWidthBits,
        Dictionary<LocalVariable, Instruction> definitions, out Instruction? payloadAddrAdd)
    {
        payloadAddrAdd = null;
        MemoryOperand? loadMem = null;
        if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable,
                Index: null, Scale: 0, IsLocalStorage: false } moveMem] }
            && moveMem.WidthBits == expectedWidthBits)
        {
            loadMem = moveMem;
        }
        else if (expectedWidthBits == 32
            && ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable, _, MemoryOperand { Base: LocalVariable,
                Index: null, Scale: 0, IsLocalStorage: false } insMem, Immediate { Value: 32 }, Immediate { Value: 0 }] }
            && insMem.WidthBits == 32)
        {
            loadMem = insMem;
        }
        else if (expectedWidthBits is 8 or 16
            && ins is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable,
                Index: null, Scale: 0, IsLocalStorage: false } extMem, Immediate extW, Immediate { Value: 0 }, Immediate] }
            && extW.Value == expectedWidthBits && extMem.WidthBits == expectedWidthBits)
        {
            loadMem = extMem;
        }

        if (loadMem is { Base: LocalVariable baseLocal } foundMem)
        {
            if (foundMem.Addend == BoxedPayloadOffset64 && MetadataValueProof.SameValue(baseLocal, obj, definitions))
                return true;
            if (foundMem.Addend == 0 && definitions.TryGetValue(baseLocal, out var addDef)
                && addDef is { OpCode: OpCode.Add, Operands: [_, var addBase, Immediate { Value: BoxedPayloadOffset64 }] }
                && MetadataValueProof.SameValue(addBase, obj, definitions))
            {
                payloadAddrAdd = addDef;
                return true;
            }
        }
        return false;
    }

    private sealed record ElemPred(LocalVariable Object, TypeAnalysisContext TargetType, bool IsEqual,
        Instruction? KlassLoad, Instruction? ObjElemLoad, Instruction? TargetElemLoad);

    private static ElemPred? ElementClassPredicate(IOperand operand, Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ElementClassPredicate(src, definitions, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ElementClassPredicate(inner, definitions, seen) is { } inv)
            return inv with { IsEqual = !inv.IsEqual };

        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var lhs, var rhs, Immediate { Value: 64 }, Immediate { Value: (int)IntegerFlag.Zero }] }
            || def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var lhs2, var rhs2] })
        {
            var isEq = def.OpCode != OpCode.CheckNotEqual;
            var left = def.OpCode == OpCode.IntegerCompareFlag ? def.Operands[1] : def.Operands[1];
            var right = def.OpCode == OpCode.IntegerCompareFlag ? def.Operands[2] : def.Operands[2];

            if (IsObjElemRead(left, definitions) is { } o1 && IsTargetElemRead(right, definitions) is { } t1)
                return new ElemPred(o1.Object, t1.TargetType, isEq, o1.KlassLoad, o1.ElemLoad, t1.ElemLoad);
            if (IsObjElemRead(right, definitions) is { } o2 && IsTargetElemRead(left, definitions) is { } t2)
                return new ElemPred(o2.Object, t2.TargetType, isEq, o2.KlassLoad, o2.ElemLoad, t2.ElemLoad);
        }
        return null;
    }

    private static (LocalVariable Object, Instruction? KlassLoad, Instruction? ElemLoad)? IsObjElemRead(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        Instruction? elemLoad = null;
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (src is MemoryOperand) elemLoad = def;
            operand = src;
        }
        if (operand is not MemoryOperand { Base: LocalVariable klassLocal, Index: null, Scale: 0, Addend: ElementClassOffset64,
                WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false })
            return null;

        Instruction? klassLoad = null;
        IOperand cur = klassLocal;
        var seenK = new HashSet<LocalVariable>();
        while (cur is LocalVariable kl && seenK.Add(kl) && definitions.TryGetValue(kl, out var kDef)
            && kDef is { OpCode: OpCode.Move, Operands: [_, var kSrc] })
        {
            if (kSrc is MemoryOperand) klassLoad = kDef;
            cur = kSrc;
        }
        if (cur is MemoryOperand { Base: LocalVariable obj, Index: null, Scale: 0, Addend: 0, WidthBits: 64,
                IsFloatingPoint: false, SignExtend: false, ClearUpper32: false, IsLocalStorage: false })
            return (obj, klassLoad, elemLoad);
        return null;
    }

    private static (TypeAnalysisContext TargetType, Instruction? ElemLoad)? IsTargetElemRead(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        Instruction? elemLoad = null;
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (src is MemoryOperand) elemLoad = def;
            operand = src;
        }
        if (operand is not MemoryOperand { Base: LocalVariable targetKlass, Index: null, Scale: 0, Addend: ElementClassOffset64,
                WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false })
            return null;
        if (MetadataValueProof.ExactType(targetKlass, definitions) is not { } targetType) return null;
        return (targetType, elemLoad);
    }

    private static bool IsMatchingThrowBlock(Block block, LocalVariable obj,
        TypeAnalysisContext targetType, Dictionary<LocalVariable, Instruction> definitions, Func<ulong, bool> isInvalidCastRaiser)
    {
        Instruction? raiseCall = null;
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Interrupt or OpCode.Return) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] })
                continue;
            if (raiseCall == null && ins.IsCall && ins.Operands.Count >= 3 && ins.Operands[0] is Immediate target
                && isInvalidCastRaiser(target.UnsignedValue))
            {
                var firstArg = ins.OpCode == OpCode.Call ? 2 : 1;
                if (ins.Operands.Count <= firstArg + 1) return false;
                if (ins.NativeArgumentRegisters is { } regs && (regs.Count < 2 || regs[0] != "rcx" || regs[1] != "rdx"))
                    return false;
                if (!MetadataValueProof.SameValue(ins.Operands[firstArg], obj, definitions)) return false;
                var resolvedArgType = MetadataValueProof.ExactType(ins.Operands[firstArg + 1], definitions);
                if (resolvedArgType == null || !NativeMethodInfoDispatchRecovery.SameType(resolvedArgType, targetType)) return false;
                raiseCall = ins;
                continue;
            }
            return false;
        }
        return raiseCall != null;
    }

    private static bool IsSupportedScalarValueType(TypeAnalysisContext type) =>
        type.IsValueType
        && MetadataValueProof.IsClosedClassToken(type)
        && KeyFunctionRecovery.IsInstTarget(type)
        && !(type is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" });

    private static Block? JumpTarget(ISILControlFlowGraph cfg, Instruction jump) => jump.Operands[0] switch
    {
        Block b => b,
        Instruction ins => cfg.FindBlockByInstruction(ins),
        _ => null,
    };
}
