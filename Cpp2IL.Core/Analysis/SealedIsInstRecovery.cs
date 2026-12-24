using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Collapses IL2CPP's sealed `other as SealedClass` idiom:
//   if (obj != null && obj->klass == SealedT) result = obj; else result = null;
// into `OpCode.IsInst result, SealedT, obj`.
// Only valid for closed, sealed, non-value, non-interface, non-array reference
// classes where exact runtime class equality is identical to CLR `isinst`.
internal static class SealedIsInstRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var bits = method.AppContext.Binary.PointerSizeBytes * 8;
        var changed = false;

        while (TryRecoverOne(method, cfg, bits) || TryRecoverDominatedOne(method, cfg, bits))
            changed = true;

        if (changed)
        {
            DeadCodeEliminator.Run(method);
            method.DominatorInfo = new DominatorInfo(cfg);
        }
        return changed;
    }

    private static bool TryRecoverOne(MethodAnalysisContext method, ISILControlFlowGraph cfg, int bits)
    {
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);

        foreach (var guard in cfg.Blocks.ToList())
        {
            if (guard.Successors.Count != 2
                || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } guardJump
                || NullPredicate(guardJump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is not { } nullPred)
                continue;

            var obj = nullPred.Object;
            if (!IsManagedReference(obj.Type)) continue;

            var guardTarget = JumpTarget(cfg, guardJump);
            if (guardTarget == null || !guard.Successors.Contains(guardTarget)) continue;
            var guardOther = guard.Successors.Single(s => s != guardTarget);

            var nullEdgeBlock = nullPred.IsNull ? guardTarget : guardOther;
            var check = nullPred.IsNull ? guardOther : guardTarget;

            if (check == guard || check == cfg.EntryBlock || check == cfg.ExitBlock
                || check.Predecessors is not [var checkPred] || checkPred != guard
                || check.Successors.Count != 2
                || check.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } checkJump)
                continue;

            if (ClassEqualityPredicate(checkJump.Operands[1], obj, definitions, bits, new HashSet<LocalVariable>()) is not { } classPred)
                continue;

            var sealedType = classPred.TargetType;
            if (!IsSealedReferenceClass(sealedType)) continue;

            // Verify check block contains only pure instructions (header read, compare, not, pure moves, jump).
            if (!IsPureCheckBlock(check, obj, bits, definitions)) continue;

            var checkTarget = JumpTarget(cfg, checkJump);
            if (checkTarget == null || !check.Successors.Contains(checkTarget)) continue;
            var checkOther = check.Successors.Single(s => s != checkTarget);

            var matchBranch = classPred.IsEqual ? checkTarget : checkOther;
            var failBranch = classPred.IsEqual ? checkOther : checkTarget;

            // Identify merge block and optional pure pass-through edge blocks.
            var (merge, matchBlock, nullBlock, failBlock) = ResolveMerge(cfg, guard, check, matchBranch, nullEdgeBlock, failBranch);
            if (merge == null || merge == guard || merge == check || merge == cfg.EntryBlock || merge == cfg.ExitBlock)
                continue;

            var region = new HashSet<Block> { check };
            if (matchBlock != null) region.Add(matchBlock);
            if (nullBlock != null) region.Add(nullBlock);
            if (failBlock != null) region.Add(failBlock);

            // Validate any pass-through blocks have single predecessor inside {guard, check} and only pure moves/nops/jumps.
            if (matchBlock != null && (matchBlock.Predecessors is not [var mp] || mp != check || !IsPurePassThrough(matchBlock))) continue;
            if (nullBlock != null && (nullBlock.Predecessors is not [var np] || np != guard || !IsPurePassThrough(nullBlock))) continue;
            if (failBlock != null && (failBlock.Predecessors is not [var fp] || fp != check || !IsPurePassThrough(failBlock))) continue;

            // Map each incoming predecessor of merge from our diamond to whether it is the match path or null/fail path.
            var matchPred = matchBlock ?? check;
            var nullPredBlock = nullBlock ?? guard;
            var failPredBlock = failBlock ?? check;

            // Guard against degenerate collisions (e.g., matchPred == failPredBlock).
            if (matchPred == nullPredBlock || matchPred == failPredBlock) continue;

            var diamondPreds = new HashSet<Block> { matchPred, nullPredBlock, failPredBlock };
            if (!diamondPreds.All(p => merge.Predecessors.Contains(p))) continue;

            // Find the Phi in merge selecting obj on matchPred and 0 on nullPredBlock & failPredBlock.
            Instruction? castPhi = null;
            var phisValid = true;
            foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi))
            {
                if (phi.Operands.Count != merge.Predecessors.Count + 1 || phi.Destination is not LocalVariable)
                { phisValid = false; break; }

                var matchIdx = merge.Predecessors.IndexOf(matchPred);
                var nullIdx = merge.Predecessors.IndexOf(nullPredBlock);
                var failIdx = merge.Predecessors.IndexOf(failPredBlock);

                var matchVal = phi.Operands[matchIdx + 1];
                var nullVal = phi.Operands[nullIdx + 1];
                var failVal = phi.Operands[failIdx + 1];

                if (castPhi == null
                    && MetadataValueProof.SameValue(matchVal, obj, definitions)
                    && IsZeroValue(nullVal, definitions)
                    && IsZeroValue(failVal, definitions))
                {
                    castPhi = phi;
                }
                else
                {
                    // Any other phi must have identical values across all diamond predecessors.
                    if (!MetadataValueProof.SameValue(matchVal, nullVal, definitions)
                        || !MetadataValueProof.SameValue(matchVal, failVal, definitions))
                    { phisValid = false; break; }
                }
            }
            if (!phisValid || castPhi == null) continue;

            // Ensure no local defined inside `region` is used outside `region` (except via merge phis on diamond edges).
            var regionOutputs = new HashSet<LocalVariable>(region.SelectMany(b => b.Instructions)
                .Select(i => i.Destination).OfType<LocalVariable>());
            var escaped = false;
            foreach (var block in cfg.Blocks)
            {
                if (region.Contains(block)) continue;
                foreach (var ins in block.Instructions)
                {
                    if (block == merge && ins.OpCode == OpCode.Phi)
                    {
                        for (var p = 0; p < merge.Predecessors.Count; p++)
                            if (!diamondPreds.Contains(merge.Predecessors[p]) && p + 1 < ins.Operands.Count
                                && ins.Operands[p + 1] is LocalVariable l && regionOutputs.Contains(l))
                            { escaped = true; break; }
                        if (escaped) break;
                        continue;
                    }
                    if (DeadCodeEliminator.UsedLocals(ins).Any(regionOutputs.Contains))
                    { escaped = true; break; }
                }
                if (escaped) break;
            }
            if (escaped) continue;

            // Rewrite the diamond into `OpCode.IsInst` at the end of `guard`!
            var externalPreds = merge.Predecessors.Where(p => !diamondPreds.Contains(p)).ToList();
            LocalVariable isInstDest;
            if (externalPreds.Count == 0)
            {
                isInstDest = (LocalVariable)castPhi.Destination!;
                isInstDest.Type = sealedType;
                merge.Instructions.Remove(castPhi);
            }
            else
            {
                isInstDest = new LocalVariable("isinst", new Register(null, "isinst_" + guardJump.Index), sealedType);
                method.Locals.Add(isInstDest);
            }

            // Rewrite remaining Phis in `merge`: collapse diamondPreds into a single entry for `guard`.
            var keepIndices = new List<int>();
            var representativeIdx = merge.Predecessors.IndexOf(matchPred);
            for (var p = 0; p < merge.Predecessors.Count; p++)
                if (!diamondPreds.Contains(merge.Predecessors[p]))
                    keepIndices.Add(p);

            foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi).ToList())
            {
                var newOps = new List<IOperand> { phi.Operands[0] };
                foreach (var k in keepIndices) newOps.Add(phi.Operands[k + 1]);
                newOps.Add(ReferenceEquals(phi, castPhi) ? isInstDest : phi.Operands[representativeIdx + 1]);
                if (newOps.Count == 2)
                {
                    phi.OpCode = OpCode.Move;
                    phi.SetOperands(newOps[0], newOps[1]);
                }
                else
                {
                    phi.SetOperands(newOps);
                }
            }

            // Update CFG edges.
            foreach (var removed in region)
            {
                foreach (var s in removed.Successors) s.Predecessors.Remove(removed);
                foreach (var p in removed.Predecessors) p.Successors.Remove(removed);
                cfg.Blocks.Remove(removed);
            }

            guard.Instructions.RemoveAt(guard.Instructions.Count - 1);
            guard.Instructions.Add(new Instruction(guardJump.Index, OpCode.IsInst, isInstDest, sealedType, obj));
            guard.Instructions.Add(new Instruction(guardJump.Index, OpCode.Jump, merge));

            guard.Successors.Clear();
            guard.Successors.Add(merge);

            merge.Predecessors.Clear();
            foreach (var p in externalPreds) merge.Predecessors.Add(p);
            merge.Predecessors.Add(guard);

            guard.CalculateBlockType();
            merge.CalculateBlockType();
            return true;
        }
        return false;
    }

    // 2-way non-null-dominated sealed `isinst`: when an earlier guard already branched away on `obj == null`
    // (e.g. Protobuf `Equals(object other)`: `if (other == null) return false; var o = other as MyMsg;`),
    // `check` tests `obj->klass == SealedT` with `match -> obj`, `fail -> 0` merging into a 2-pred `merge` Phi.
    private static bool TryRecoverDominatedOne(MethodAnalysisContext method, ISILControlFlowGraph cfg, int bits)
    {
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);

        foreach (var check in cfg.Blocks.ToList())
        {
            if (check == cfg.EntryBlock || check == cfg.ExitBlock || check.Successors.Count != 2
                || check.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } checkJump)
                continue;

            if (AnySealedClassEqualityPredicate(checkJump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is not { } pred)
                continue;
            var obj = pred.Object;
            var sealedType = pred.TargetType;
            if (!IsManagedReference(obj.Type) || !IsSealedReferenceClass(sealedType)) continue;
            if (!IsCheckTailPure(check, obj, bits, definitions)) continue;
            if (!CastClassRecovery.IsDominatedByNonNullCheck(cfg, definitions, obj, check)) continue;

            var checkTarget = JumpTarget(cfg, checkJump);
            if (checkTarget == null || !check.Successors.Contains(checkTarget)) continue;
            var checkOther = check.Successors.Single(s => s != checkTarget);
            var matchBranch = pred.IsEqual ? checkTarget : checkOther;
            var failBranch = pred.IsEqual ? checkOther : checkTarget;

            Block? merge = null;
            Block? matchBlock = null;
            Block? failBlock = null;
            if (matchBranch.Successors.Count == 1 && failBranch.Successors.Count == 1
                && matchBranch.Successors[0] == failBranch.Successors[0])
            {
                merge = matchBranch.Successors[0];
                matchBlock = matchBranch;
                failBlock = failBranch;
            }
            else if (matchBranch.Successors.Count == 1 && matchBranch.Successors[0] == failBranch)
            {
                merge = failBranch;
                matchBlock = matchBranch;
            }
            else if (failBranch.Successors.Count == 1 && failBranch.Successors[0] == matchBranch)
            {
                merge = matchBranch;
                failBlock = failBranch;
            }
            if (merge == null || merge == check || merge == cfg.EntryBlock || merge == cfg.ExitBlock) continue;

            if (matchBlock != null && (matchBlock.Predecessors is not [var mp] || mp != check || !IsPurePassThrough(matchBlock))) continue;
            if (failBlock != null && (failBlock.Predecessors is not [var fp] || fp != check || !IsPurePassThrough(failBlock))) continue;

            var matchPred = matchBlock ?? check;
            var failPred = failBlock ?? check;
            if (matchPred == failPred) continue;

            var diamondPreds = new HashSet<Block> { matchPred, failPred };
            if (!diamondPreds.All(p => merge.Predecessors.Contains(p))) continue;

            Instruction? castPhi = null;
            var phisValid = true;
            foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi))
            {
                if (phi.Operands.Count != merge.Predecessors.Count + 1 || phi.Destination is not LocalVariable)
                { phisValid = false; break; }
                var matchVal = phi.Operands[merge.Predecessors.IndexOf(matchPred) + 1];
                var failVal = phi.Operands[merge.Predecessors.IndexOf(failPred) + 1];
                if (castPhi == null && MetadataValueProof.SameValue(matchVal, obj, definitions) && IsZeroValue(failVal, definitions))
                    castPhi = phi;
                else if (!MetadataValueProof.SameValue(matchVal, failVal, definitions))
                { phisValid = false; break; }
            }
            if (!phisValid || castPhi == null) continue;

            var region = new HashSet<Block>();
            if (matchBlock != null) region.Add(matchBlock);
            if (failBlock != null) region.Add(failBlock);
            var regionOutputs = new HashSet<LocalVariable>(region.SelectMany(b => b.Instructions)
                .Select(i => i.Destination).OfType<LocalVariable>());
            var escaped = false;
            foreach (var b in cfg.Blocks)
            {
                if (region.Contains(b)) continue;
                foreach (var ins in b.Instructions)
                {
                    if (b == merge && ins.OpCode == OpCode.Phi)
                    {
                        for (var p = 0; p < merge.Predecessors.Count; p++)
                            if (!diamondPreds.Contains(merge.Predecessors[p]) && p + 1 < ins.Operands.Count
                                && ins.Operands[p + 1] is LocalVariable l && regionOutputs.Contains(l))
                            { escaped = true; break; }
                        if (escaped) break;
                        continue;
                    }
                    if (DeadCodeEliminator.UsedLocals(ins).Any(regionOutputs.Contains)) { escaped = true; break; }
                }
                if (escaped) break;
            }
            if (escaped) continue;

            var externalPreds = merge.Predecessors.Where(p => !diamondPreds.Contains(p)).ToList();
            LocalVariable isInstDest;
            if (externalPreds.Count == 0)
            {
                isInstDest = (LocalVariable)castPhi.Destination!;
                isInstDest.Type = sealedType;
                merge.Instructions.Remove(castPhi);
            }
            else
            {
                isInstDest = new LocalVariable("isinst", new Register(null, "isinst_dom_" + checkJump.Index), sealedType);
                method.Locals.Add(isInstDest);
            }

            var keepIndices = new List<int>();
            var representativeIdx = merge.Predecessors.IndexOf(matchPred);
            for (var p = 0; p < merge.Predecessors.Count; p++)
                if (!diamondPreds.Contains(merge.Predecessors[p]))
                    keepIndices.Add(p);

            foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi).ToList())
            {
                var newOps = new List<IOperand> { phi.Operands[0] };
                foreach (var k in keepIndices) newOps.Add(phi.Operands[k + 1]);
                newOps.Add(ReferenceEquals(phi, castPhi) ? isInstDest : phi.Operands[representativeIdx + 1]);
                if (newOps.Count == 2) { phi.OpCode = OpCode.Move; phi.SetOperands(newOps[0], newOps[1]); }
                else phi.SetOperands(newOps);
            }

            foreach (var removed in region)
            {
                foreach (var s in removed.Successors) s.Predecessors.Remove(removed);
                foreach (var p in removed.Predecessors) p.Successors.Remove(removed);
                cfg.Blocks.Remove(removed);
            }

            check.Instructions.RemoveAt(check.Instructions.Count - 1);
            check.Instructions.Add(new Instruction(checkJump.Index, OpCode.IsInst, isInstDest, sealedType, obj));
            check.Instructions.Add(new Instruction(checkJump.Index, OpCode.Jump, merge));

            check.Successors.Clear();
            check.Successors.Add(merge);

            merge.Predecessors.Clear();
            foreach (var ext in externalPreds) merge.Predecessors.Add(ext);
            merge.Predecessors.Add(check);

            check.CalculateBlockType();
            merge.CalculateBlockType();
            return true;
        }
        return false;
    }

    private static (LocalVariable Object, TypeAnalysisContext TargetType, bool IsEqual)? AnySealedClassEqualityPredicate(
        IOperand operand, Dictionary<LocalVariable, Instruction> definitions, int bits, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return AnySealedClassEqualityPredicate(src, definitions, bits, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && AnySealedClassEqualityPredicate(inner, definitions, bits, seen) is { } inv)
            return (inv.Object, inv.TargetType, !inv.IsEqual);
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var left, var right, Immediate width, Immediate { Value: (int)IntegerFlag.Zero }] }
            && width.Value == bits)
        {
            if (HeaderOwner(left, bits, definitions) is { } lo && MetadataValueProof.ExactType(right, definitions) is { } rt) return (lo, rt, true);
            if (HeaderOwner(right, bits, definitions) is { } ro && MetadataValueProof.ExactType(left, definitions) is { } lt) return (ro, lt, true);
        }
        if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] })
        {
            var isEq = def.OpCode == OpCode.CheckEqual;
            if (HeaderOwner(a, bits, definitions) is { } ao && MetadataValueProof.ExactType(b, definitions) is { } bt) return (ao, bt, isEq);
            if (HeaderOwner(b, bits, definitions) is { } bo && MetadataValueProof.ExactType(a, definitions) is { } at) return (bo, at, isEq);
        }
        return null;
    }

    // Because TryRecoverDominatedOne keeps `check` intact (only replacing its trailing ConditionalJump
    // with `IsInst + Jump`), unrelated preceding statements (e.g. a field store before a second delegate
    // cast) remain in place safely; we only require no side-effecting instruction between the header read
    // `[obj+0]` / `GetType(obj)` and the trailing ConditionalJump.
    private static bool IsCheckTailPure(Block check, LocalVariable obj, int bits, Dictionary<LocalVariable, Instruction> definitions)
    {
        var startIdx = 0;
        for (var i = check.Instructions.Count - 1; i >= 0; i--)
        {
            var ins = check.Instructions[i];
            if ((ins is { OpCode: OpCode.GetType, Operands: [LocalVariable, LocalVariable recv] }
                    && MetadataValueProof.SameValue(recv, obj, definitions))
                || (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable baseLocal, Index: null, Scale: 0, Addend: 0,
                        IsFloatingPoint: false, SignExtend: false, IsLocalStorage: false } mem] }
                    && mem.WidthBits == bits && (bits == 32 || !mem.ClearUpper32)
                    && MetadataValueProof.SameValue(baseLocal, obj, definitions)))
            {
                startIdx = i;
                break;
            }
        }
        for (var i = startIdx; i < check.Instructions.Count; i++)
        {
            var ins = check.Instructions[i];
            if (ins.OpCode is OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag) continue;
            if (ins is { OpCode: OpCode.GetType, Operands: [LocalVariable, LocalVariable recv] }
                && MetadataValueProof.SameValue(recv, obj, definitions)) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] }) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable baseLocal, Index: null, Scale: 0, Addend: 0,
                    IsFloatingPoint: false, SignExtend: false, IsLocalStorage: false } mem] }
                && mem.WidthBits == bits && (bits == 32 || !mem.ClearUpper32)
                && MetadataValueProof.SameValue(baseLocal, obj, definitions)) continue;
            return false;
        }
        return true;
    }

    private static LocalVariable? HeaderOwner(IOperand operand, int bits, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { operand = src; continue; }
            if (def is { OpCode: OpCode.GetType, Operands: [_, LocalVariable recv] }) return recv;
            return null;
        }
        return operand is MemoryOperand { Base: LocalVariable baseLocal, Index: null, Scale: 0, Addend: 0,
            IsFloatingPoint: false, SignExtend: false, IsLocalStorage: false } mem
            && mem.WidthBits == bits && (bits == 32 || !mem.ClearUpper32)
            ? baseLocal : null;
    }

    private static (Block? Merge, Block? MatchBlock, Block? NullBlock, Block? FailBlock) ResolveMerge(
        ISILControlFlowGraph cfg, Block guard, Block check, Block matchBranch, Block nullEdgeBlock, Block failBranch)
    {
        // Case 1: nullEdgeBlock IS merge, failBranch IS merge, matchBranch -> merge (standard cmove diamond).
        if (nullEdgeBlock == failBranch && matchBranch != nullEdgeBlock
            && matchBranch.Successors is [var ms] && ms == nullEdgeBlock)
            return (nullEdgeBlock, matchBranch, null, null);

        // Case 2: matchBranch IS merge (rare), or any subset uses single-successor pass-through blocks to a common merge.
        Block? CandidateMerge(Block b) => b.Successors is [var next] && next != cfg.ExitBlock ? next : null;

        var candidates = new HashSet<Block> { nullEdgeBlock, failBranch, matchBranch };
        if (CandidateMerge(nullEdgeBlock) is { } nm) candidates.Add(nm);
        if (CandidateMerge(failBranch) is { } fm) candidates.Add(fm);
        if (CandidateMerge(matchBranch) is { } mm) candidates.Add(mm);

        foreach (var merge in candidates)
        {
            if (merge == guard || merge == check || merge == cfg.ExitBlock) continue;
            var matchBlock = matchBranch == merge ? null : matchBranch.Successors is [var s1] && s1 == merge ? matchBranch : null;
            if (matchBranch != merge && matchBlock == null) continue;
            var nullBlock = nullEdgeBlock == merge ? null : nullEdgeBlock.Successors is [var s2] && s2 == merge ? nullEdgeBlock : null;
            if (nullEdgeBlock != merge && nullBlock == null) continue;
            var failBlock = failBranch == merge ? null : failBranch.Successors is [var s3] && s3 == merge ? failBranch : null;
            if (failBranch != merge && failBlock == null) continue;
            return (merge, matchBlock, nullBlock, failBlock);
        }
        return (null, null, null, null);
    }

    private static bool IsPureCheckBlock(Block check, LocalVariable obj, int bits, Dictionary<LocalVariable, Instruction> definitions)
    {
        foreach (var ins in check.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag) continue;
            if (ins is { OpCode: OpCode.GetType, Operands: [LocalVariable, LocalVariable recv] }
                && MetadataValueProof.SameValue(recv, obj, definitions)) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] }) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable baseLocal, Index: null, Scale: 0, Addend: 0,
                    IsFloatingPoint: false, SignExtend: false, IsLocalStorage: false } mem] }
                && mem.WidthBits == bits && (bits == 32 || !mem.ClearUpper32)
                && MetadataValueProof.SameValue(baseLocal, obj, definitions)) continue;
            return false;
        }
        return true;
    }

    private static bool IsPurePassThrough(Block block)
    {
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Jump) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate] }) continue;
            return false;
        }
        return true;
    }

    private static (LocalVariable Object, bool IsNull)? NullPredicate(IOperand operand, Dictionary<LocalVariable, Instruction> definitions, int bits, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return NullPredicate(src, definitions, bits, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && NullPredicate(inner, definitions, bits, seen) is { } inv)
            return (inv.Object, !inv.IsNull);
        if (def is { OpCode: OpCode.IntegerTestFlag, Operands: [_, LocalVariable left, LocalVariable right, Immediate width, Immediate { Value: (int)IntegerFlag.Zero }] }
            && width.Value == bits && ReferenceEquals(left, right))
            return (left, true);
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var a, var b, Immediate cmpWidth, Immediate { Value: (int)IntegerFlag.Zero }] }
            && cmpWidth.Value == bits)
        {
            if (a is LocalVariable la && IsZeroValue(b, definitions)) return (la, true);
            if (b is LocalVariable lb && IsZeroValue(a, definitions)) return (lb, true);
        }
        if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var x, var y] })
        {
            var isNull = def.OpCode == OpCode.CheckEqual;
            if (x is LocalVariable lx && IsZeroValue(y, definitions)) return (lx, isNull);
            if (y is LocalVariable ly && IsZeroValue(x, definitions)) return (ly, isNull);
        }
        return null;
    }

    private static (TypeAnalysisContext TargetType, bool IsEqual)? ClassEqualityPredicate(IOperand operand, LocalVariable obj,
        Dictionary<LocalVariable, Instruction> definitions, int bits, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ClassEqualityPredicate(src, obj, definitions, bits, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ClassEqualityPredicate(inner, obj, definitions, bits, seen) is { } inv)
            return (inv.TargetType, !inv.IsEqual);
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var left, var right, Immediate width, Immediate { Value: (int)IntegerFlag.Zero }] }
            && width.Value == bits)
        {
            if (IsHeaderOf(left, obj, bits, definitions) && MetadataValueProof.ExactType(right, definitions) is { } rt) return (rt, true);
            if (IsHeaderOf(right, obj, bits, definitions) && MetadataValueProof.ExactType(left, definitions) is { } lt) return (lt, true);
        }
        if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] })
        {
            var isEq = def.OpCode == OpCode.CheckEqual;
            if (IsHeaderOf(a, obj, bits, definitions) && MetadataValueProof.ExactType(b, definitions) is { } bt) return (bt, isEq);
            if (IsHeaderOf(b, obj, bits, definitions) && MetadataValueProof.ExactType(a, definitions) is { } at) return (at, isEq);
        }
        return null;
    }

    private static bool IsHeaderOf(IOperand operand, LocalVariable obj, int bits, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { operand = src; continue; }
            if (def is { OpCode: OpCode.GetType, Operands: [_, LocalVariable recv] })
                return MetadataValueProof.SameValue(recv, obj, definitions);
            return false;
        }
        return operand is MemoryOperand { Base: LocalVariable baseLocal, Index: null, Scale: 0, Addend: 0,
            IsFloatingPoint: false, SignExtend: false, IsLocalStorage: false } mem
            && mem.WidthBits == bits && (bits == 32 || !mem.ClearUpper32)
            && MetadataValueProof.SameValue(baseLocal, obj, definitions);
    }

    private static bool IsZeroValue(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
            operand = src;
        return operand is Immediate { Value: 0 };
    }

    private static Block? JumpTarget(ISILControlFlowGraph cfg, Instruction jump) => jump.Operands[0] switch
    {
        Block b => b,
        Instruction ins => cfg.FindBlockByInstruction(ins),
        _ => null,
    };

    private static bool IsSealedReferenceClass(TypeAnalysisContext type) =>
        MetadataValueProof.IsClosedClassToken(type)
        && (type.Attributes & TypeAttributes.Sealed) != 0
        && !type.IsValueType && !type.IsInterface
        && type is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext)
        && KeyFunctionRecovery.IsInstTarget(type);

    private static bool IsManagedReference(TypeAnalysisContext? type) => type is { IsValueType: false }
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);
}
