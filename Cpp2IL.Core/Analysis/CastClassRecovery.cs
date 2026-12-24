using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Folds IL2CPP's proven checked-cast diamonds ending in il2cpp_codegen_raise_invalid_cast_exception
// into `OpCode.CastClass dest, T, obj` (CIL `castclass T`):
//   1. Non-sealed/interface: if (obj != null) { tmp = IsInst(obj, T); if (tmp == null) RaiseInvalidCast(obj, T); }
//   2. Sealed class:         if (obj != null) { tmp = (obj->klass == T) ? obj : null; if (tmp == null) RaiseInvalidCast(obj, T); }
// Never replaces a standalone RaiseInvalidCast(obj, T) call without the full cast diamond.
internal static class CastClassRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i.IsCall && i.Operands.Count >= 3 && i.Operands[0] is Immediate target
                && X86ExceptionHelpers.IsInvalidCastRaiser(method.AppContext, target.UnsignedValue)))
            return false;

        var bits = method.AppContext.Binary.PointerSizeBytes * 8;
        var changed = false;
        while (TryRecoverOne(method, cfg, bits))
            changed = true;

        if (changed)
        {
            DeadCodeEliminator.Run(method);
            cfg.RemoveUnreachableBlocks();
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
                || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } guardJump)
                continue;

            // Direct IsInst + invalid-cast raiser (produced by HierarchyIsInstRecovery or il2cpp_vm_object_is_inst
            // when the outer null-check was in an earlier block or guarded by NullCheck).
            if (TryMatchDirectIsInstCast(method, cfg, guard, guardJump, definitions, bits))
                return true;

            // Direct sealed exact-class check + invalid-cast raiser when obj is already proven non-null.
            if (TryMatchDirectSealedCast(method, cfg, guard, guardJump, definitions, bits))
                return true;

            if (NullPredicate(guardJump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is not { } nullPred)
                continue;

            var obj = nullPred.Object;
            if (!IsManagedReference(obj.Type)) continue;

            var guardTarget = JumpTarget(cfg, guardJump);
            if (guardTarget == null || !guard.Successors.Contains(guardTarget)) continue;
            var guardOther = guard.Successors.Single(s => s != guardTarget);

            var nullEdge = nullPred.IsNull ? guardTarget : guardOther;
            var check = nullPred.IsNull ? guardOther : guardTarget;

            if (check == guard || check == cfg.EntryBlock || check == cfg.ExitBlock
                || check.Predecessors is not [var checkPred] || checkPred != guard
                || check.Successors.Count != 2
                || check.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } checkJump)
                continue;

            // Try Shape 1: Non-sealed / Interface IsInst + RaiseInvalidCast
            if (TryMatchIsInstCast(method, cfg, guard, guardJump, obj, nullEdge, check, checkJump, definitions, bits))
                return true;

            // Try Shape 2: Sealed exact-class-equality + RaiseInvalidCast (both 2-step cmove and direct branch)
            if (TryMatchSealedCast(method, cfg, guard, guardJump, obj, nullEdge, check, checkJump, definitions, bits))
                return true;
        }
        return false;
    }

    // Handles the case where `block` directly runs:
    //   IsInst tmp, T, obj
    //   if (tmp == null) goto throwBlock (Call RaiseInvalidCast(obj, T)) else goto okBlock
    // When `obj` is already known non-null (preceding null check skipped to okBlock or threw NRE),
    // replacing `IsInst + if (tmp == null) RaiseInvalidCast` with `CastClass tmp, T, obj` and
    // jumping directly to `okBlock` is 100% semantically equivalent and eliminates `Call 180431230`
    // and types `tmp` as `T`!
    private static bool TryMatchDirectIsInstCast(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block,
        Instruction jump, Dictionary<LocalVariable, Instruction> definitions, int bits)
    {
        if (NullPredicate(jump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is not { } resNullPred)
            return false;
        if (!definitions.TryGetValue(resNullPred.Object, out var isInstDef)
            || isInstDef is not { OpCode: OpCode.IsInst, Operands: [LocalVariable tmp, TypeAnalysisContext castType, LocalVariable obj] }
            || !ReferenceEquals(tmp, resNullPred.Object)
            || !IsCastReferenceTarget(castType, method))
            return false;

        // `ISILControlFlowGraph` splits a block after every `Call`, so `IsInst` (rewritten from
        // `Call il2cpp_vm_object_is_inst`) may sit at the end of `block`'s sole fallthrough predecessor.
        Block? isInstBlock = null;
        if (block.Instructions.Contains(isInstDef))
            isInstBlock = block;
        else if (block.Predecessors is [var pred] && pred.Successors is [var sole] && sole == block
            && pred.Instructions.Contains(isInstDef)
            && IsFallthroughSplitClean(pred, isInstDef, block, jump))
            isInstBlock = pred;
        if (isInstBlock == null)
            return false;

        var target = JumpTarget(cfg, jump);
        if (target == null || !block.Successors.Contains(target)) return false;
        var other = block.Successors.Single(s => s != target);
        var throwBlock = resNullPred.IsNull ? target : other;
        var okBlock = resNullPred.IsNull ? other : target;

        if (!IsMatchingThrowBlock(method, throwBlock, obj, castType, definitions)) return false;

        // Require either a preceding NullCheck on `obj` in `isInstBlock`/`block` OR a dominating null-check edge proving `obj != null`,
        // because if `obj == null` then `IsInst(null, T) == null` would call `RaiseInvalidCast(null, T)` (NRE),
        // whereas `CastClass(null, T)` succeeds with null unless guarded!
        var hasLocalNullCheck = isInstBlock.Instructions.Any(i => i.OpCode == OpCode.NullCheck && i.Operands.Count >= 1
            && MetadataValueProof.SameValue(i.Operands[0], obj, definitions))
            || (isInstBlock != block && block.Instructions.Any(i => i.OpCode == OpCode.NullCheck && i.Operands.Count >= 1
                && MetadataValueProof.SameValue(i.Operands[0], obj, definitions)));
        if (!hasLocalNullCheck && !IsDominatedByNonNullCheck(cfg, definitions, obj, isInstBlock))
            return false;

        // Replace `IsInst tmp, T, obj` with `CastClass tmp, T, obj`, remove the conditional jump to throwBlock,
        // and replace uses of `obj` dominated by `okBlock`? Keeping `tmp` typed as `castType` is already clean,
        // AND if `tmp` has 0 other uses we can keep `CastClass tmp, T, obj` (side-effecting cast check!).
        isInstDef.OpCode = OpCode.CastClass;
        tmp.Type = castType;

        block.Instructions.RemoveAt(block.Instructions.Count - 1);
        block.Instructions.Add(new Instruction(jump.Index, OpCode.Jump, okBlock));

        block.Successors.Remove(throwBlock);
        throwBlock.Predecessors.Remove(block);

        // If `okBlock` itself ends with a redundant `if (obj == null) goto throwBlock` (now guaranteed
        // non-null because `CastClass` succeeded on non-null `obj`), fold that check to unconditional jump!
        if (okBlock.Successors.Count == 2 && okBlock.Successors.Contains(throwBlock)
            && okBlock.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump } okJump
            && NullPredicate(okJump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is { } okNullPred
            && MetadataValueProof.SameValue(okNullPred.Object, obj, definitions))
        {
            var okTarget = JumpTarget(cfg, okJump);
            var okOther = okTarget != null && okBlock.Successors.Contains(okTarget) ? okBlock.Successors.Single(s => s != okTarget) : null;
            var okNullBranch = okNullPred.IsNull ? okTarget : okOther;
            var okNonNullBranch = okNullPred.IsNull ? okOther : okTarget;
            if (okNullBranch == throwBlock && okNonNullBranch != null)
            {
                okBlock.Instructions.RemoveAt(okBlock.Instructions.Count - 1);
                okBlock.Instructions.Add(new Instruction(okJump.Index, OpCode.Jump, okNonNullBranch));
                okBlock.Successors.Remove(throwBlock);
                throwBlock.Predecessors.Remove(okBlock);
                okBlock.CalculateBlockType();
            }
        }

        if (throwBlock.Predecessors.Count == 0)
        {
            foreach (var s in throwBlock.Successors) s.Predecessors.Remove(throwBlock);
            cfg.Blocks.Remove(throwBlock);
        }

        block.CalculateBlockType();

        // In blocks strictly dominated by `okBlock`, `obj` is guaranteed to be an instance of `castType`.
        // Re-point field/memory/call reads of `obj` in `okBlock`-dominated blocks (and Phi edges coming
        // from `okBlock`-dominated predecessors) to `tmp` (which has type `castType`).
        var domAfter = new DominatorInfo(cfg);
        foreach (var domBlock in cfg.Blocks)
        {
            var blockDominated = domAfter.Dominates(okBlock, domBlock);
            foreach (var ins in domBlock.Instructions)
            {
                if (ReferenceEquals(ins, isInstDef)) continue;
                if (ins.OpCode == OpCode.Phi)
                {
                    for (var p = 0; p < domBlock.Predecessors.Count && p + 1 < ins.Operands.Count; p++)
                    {
                        if (ReferenceEquals(ins.Operands[p + 1], obj) && domAfter.Dominates(okBlock, domBlock.Predecessors[p]))
                            ins.SetOperand(p + 1, tmp);
                    }
                    continue;
                }
                if (!blockDominated) continue;
                for (var opIdx = 0; opIdx < ins.Operands.Count; opIdx++)
                {
                    if (ins.Operands[opIdx] is MemoryOperand mem)
                    {
                        var changedMem = false;
                        if (ReferenceEquals(mem.Base, obj)) { mem.Base = tmp; changedMem = true; }
                        if (changedMem) ins.SetOperand(opIdx, mem);
                    }
                    else if (ReferenceEquals(ins.Operands[opIdx], obj) && !ReferenceEquals(ins.Destination, obj))
                    {
                        ins.SetOperand(opIdx, tmp);
                    }
                }
            }
        }
        return true;
    }

    private static bool TryMatchDirectSealedCast(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block,
        Instruction jump, Dictionary<LocalVariable, Instruction> definitions, int bits)
    {
        if (AnyClassEqualityPredicate(jump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is not { } eqPred)
            return false;
        var obj = eqPred.Object;
        var castType = eqPred.TargetType;
        if (!IsManagedReference(obj.Type) || !IsSealedReferenceClass(castType))
            return false;

        var target = JumpTarget(cfg, jump);
        if (target == null || !block.Successors.Contains(target)) return false;
        var other = block.Successors.Single(s => s != target);
        var okBlock = eqPred.IsEqual ? target : other;
        var throwBlock = eqPred.IsEqual ? other : target;

        if (!IsMatchingThrowBlock(method, throwBlock, obj, castType, definitions))
            return false;

        var hasLocalNullCheck = block.Instructions.Any(i => i.OpCode == OpCode.NullCheck && i.Operands.Count >= 1
            && MetadataValueProof.SameValue(i.Operands[0], obj, definitions));
        if (!hasLocalNullCheck && !IsDominatedByNonNullCheck(cfg, definitions, obj, block))
            return false;

        var castDest = new LocalVariable("casted_" + block.ID, new Register(null, "CAST_SEALED_" + block.ID), castType);
        method.Locals.Add(castDest);

        block.Instructions.RemoveAt(block.Instructions.Count - 1);
        var castIns = new Instruction(jump.Index, OpCode.CastClass, castDest, castType, obj);
        block.Instructions.Add(castIns);
        block.Instructions.Add(new Instruction(jump.Index, OpCode.Jump, okBlock));

        block.Successors.Remove(throwBlock);
        throwBlock.Predecessors.Remove(block);
        if (throwBlock.Predecessors.Count == 0)
        {
            foreach (var s in throwBlock.Successors) s.Predecessors.Remove(throwBlock);
            cfg.Blocks.Remove(throwBlock);
        }
        block.CalculateBlockType();

        // Re-point uses of obj in blocks dominated by okBlock to castDest (typed as castType).
        var domAfter = new DominatorInfo(cfg);
        foreach (var domBlock in cfg.Blocks)
        {
            if (!domAfter.Dominates(okBlock, domBlock)) continue;
            foreach (var ins in domBlock.Instructions)
            {
                if (ReferenceEquals(ins, castIns)) continue;
                for (var opIdx = 0; opIdx < ins.Operands.Count; opIdx++)
                {
                    if (ins.Operands[opIdx] is MemoryOperand mem && ReferenceEquals(mem.Base, obj))
                    {
                        mem.Base = castDest;
                        ins.SetOperand(opIdx, mem);
                    }
                    else if (ReferenceEquals(ins.Operands[opIdx], obj) && !ReferenceEquals(ins.Destination, obj))
                    {
                        ins.SetOperand(opIdx, castDest);
                    }
                }
            }
        }
        return true;
    }

    private static (LocalVariable Object, TypeAnalysisContext TargetType, bool IsEqual)? AnyClassEqualityPredicate(
        IOperand operand, Dictionary<LocalVariable, Instruction> definitions, int bits, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return AnyClassEqualityPredicate(src, definitions, bits, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && AnyClassEqualityPredicate(inner, definitions, bits, seen) is { } inv)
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

    private static bool IsFallthroughSplitClean(Block pred, Instruction isInstDef, Block block, Instruction jump)
    {
        var idx = pred.Instructions.IndexOf(isInstDef);
        if (idx < 0) return false;
        for (var i = idx + 1; i < pred.Instructions.Count; i++)
        {
            var ins = pred.Instructions[i];
            if (ins.OpCode is OpCode.Nop or OpCode.Jump) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate] }) continue;
            return false;
        }
        foreach (var ins in block.Instructions)
        {
            if (ReferenceEquals(ins, jump)) break;
            if (ins.OpCode is OpCode.Nop or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate] }) continue;
            return false;
        }
        return true;
    }

    private static LocalVariable? PeelNonNullIdentity(IOperand op, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (op is LocalVariable local && seen.Add(local))
        {
            if (definitions.TryGetValue(local, out var def))
            {
                if (def is { OpCode: OpCode.Move, Operands: [_, LocalVariable src] }) { op = src; continue; }
                // `castclass` preserves nullness (null -> null, non-null -> non-null or throws InvalidCastException).
                if (def is { OpCode: OpCode.CastClass, Operands: [_, _, LocalVariable castSrc] }) { op = castSrc; continue; }
            }
            return local;
        }
        return op as LocalVariable;
    }

    internal static bool IsDominatedByNonNullCheck(ISILControlFlowGraph cfg, Dictionary<LocalVariable, Instruction> definitions,
        LocalVariable obj, Block atBlock)
    {
        var dominators = new DominatorInfo(cfg);
        var canonical = PeelNonNullIdentity(obj, definitions) ?? obj;
        var visited = new HashSet<Block>();
        var cur = atBlock;
        while (cur != null && cur != cfg.EntryBlock && visited.Add(cur))
        {
            // A dominating NullCheck on obj proves obj != null at atBlock.
            if (cur != atBlock && cur.Instructions.Any(i => i.OpCode == OpCode.NullCheck && i.Operands.Count >= 1
                && ReferenceEquals(PeelNonNullIdentity(i.Operands[0], definitions) ?? i.Operands[0] as LocalVariable, canonical)))
                return true;

            if (cur.Successors.Count == 2
                && cur.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump } predJump)
            {
                var target = JumpTarget(cfg, predJump);
                if (target != null && cur.Successors.Contains(target)
                    && NullPredicate(predJump.Operands[1], definitions, 64, new HashSet<LocalVariable>()) is { } predInfo)
                {
                    var testedCanon = PeelNonNullIdentity(predInfo.Object, definitions) ?? predInfo.Object;
                    if (ReferenceEquals(testedCanon, canonical))
                    {
                        var nullEdge = predInfo.IsNull ? target : cur.Successors.Single(s => s != target);
                        var nonNullEdge = predInfo.IsNull ? cur.Successors.Single(s => s != target) : target;
                        // Check that atBlock is reachable from nonNullEdge and CANNOT be reached from nullEdge without going back through cur.
                        if (nonNullEdge == atBlock || (!CanReachWithout(nullEdge, atBlock, cur) && CanReachWithout(nonNullEdge, atBlock, cur)))
                            return true;
                    }
                }
            }
            if (!dominators.ImmediateDominators.TryGetValue(cur, out var idom) || idom == cur) break;
            cur = idom;
        }
        return false;
    }

    private static bool CanReachWithout(Block start, Block target, Block barrier)
    {
        var seen = new HashSet<Block> { barrier };
        var stack = new Stack<Block>();
        stack.Push(start);
        while (stack.Count > 0)
        {
            var b = stack.Pop();
            if (b == target) return true;
            if (!seen.Add(b)) continue;
            foreach (var s in b.Successors) stack.Push(s);
        }
        return false;
    }

    private static bool TryMatchIsInstCast(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block guard, Instruction guardJump,
        LocalVariable obj, Block nullEdge, Block check, Instruction checkJump,
        Dictionary<LocalVariable, Instruction> definitions, int bits)
    {
        if (NullPredicate(checkJump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is not { } resNullPred)
            return false;
        if (!definitions.TryGetValue(resNullPred.Object, out var isInstDef)
            || isInstDef is not { OpCode: OpCode.IsInst, Operands: [LocalVariable tmp, TypeAnalysisContext castType, var testedObj] }
            || !ReferenceEquals(tmp, resNullPred.Object)
            || !MetadataValueProof.SameValue(testedObj, obj, definitions)
            || !IsCastReferenceTarget(castType, method)
            || !check.Instructions.Contains(isInstDef))
            return false;

        // Check block must only contain IsInst + pure instructions.
        foreach (var ins in check.Instructions)
        {
            if (ReferenceEquals(ins, isInstDef)) continue;
            if (ins.OpCode is OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] }) continue;
            return false;
        }

        var checkTarget = JumpTarget(cfg, checkJump);
        if (checkTarget == null || !check.Successors.Contains(checkTarget)) return false;
        var checkOther = check.Successors.Single(s => s != checkTarget);
        var throwBlock = resNullPred.IsNull ? checkTarget : checkOther;
        var okEdge = resNullPred.IsNull ? checkOther : checkTarget;

        if (!IsMatchingThrowBlock(method, throwBlock, obj, castType, definitions)) return false;

        var region = new HashSet<Block> { check };
        return RewriteToCastClass(method, cfg, guard, guardJump, obj, castType, tmp, nullEdge, okEdge, check, throwBlock, region, definitions);
    }

    private static bool TryMatchSealedCast(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block guard, Instruction guardJump,
        LocalVariable obj, Block nullEdge, Block check, Instruction checkJump,
        Dictionary<LocalVariable, Instruction> definitions, int bits)
    {
        if (ClassEqualityPredicate(checkJump.Operands[1], obj, definitions, bits, new HashSet<LocalVariable>()) is not { } classPred)
            return false;
        var castType = classPred.TargetType;
        if (!IsSealedReferenceClass(castType)) return false;
        if (!IsPureCheckBlock(check, obj, bits, definitions)) return false;

        var checkTarget = JumpTarget(cfg, checkJump);
        if (checkTarget == null || !check.Successors.Contains(checkTarget)) return false;
        var checkOther = check.Successors.Single(s => s != checkTarget);
        var matchBranch = classPred.IsEqual ? checkTarget : checkOther;
        var failBranch = classPred.IsEqual ? checkOther : checkTarget;

        // Sub-shape B2 (direct): matchBranch -> merge, failBranch -> throwBlock
        if (IsMatchingThrowBlock(method, failBranch, obj, castType, definitions))
        {
            var region = new HashSet<Block> { check };
            return RewriteToCastClass(method, cfg, guard, guardJump, obj, castType, obj, nullEdge, matchBranch, check, failBranch, region, definitions);
        }

        // Sub-shape B1 (cmove): matchBranch -> testBlock (passing obj), failBranch -> testBlock (passing 0)
        // testBlock: phi tmp = (obj, 0); if (tmp == 0) goto throwBlock else goto okEdge
        Block? testBlock = null;
        Block? matchPass = null;
        Block? failPass = null;
        if (matchBranch.Successors is [var mNext] && failBranch == mNext)
        { testBlock = mNext; matchPass = matchBranch; }
        else if (failBranch.Successors is [var fNext] && matchBranch == fNext)
        { testBlock = fNext; failPass = failBranch; }
        else if (matchBranch.Successors is [var mNext2] && failBranch.Successors is [var fNext2] && mNext2 == fNext2)
        { testBlock = mNext2; matchPass = matchBranch; failPass = failBranch; }

        if (testBlock == null || testBlock == guard || testBlock == check || testBlock == cfg.EntryBlock || testBlock == cfg.ExitBlock)
            return false;
        if (matchPass != null && (matchPass.Predecessors is not [var mp] || mp != check || !IsPurePassThrough(matchPass))) return false;
        if (failPass != null && (failPass.Predecessors is not [var fp] || fp != check || !IsPurePassThrough(failPass))) return false;

        var matchPred = matchPass ?? check;
        var failPred = failPass ?? check;
        if (matchPred == failPred || testBlock.Predecessors.Count != 2
            || !testBlock.Predecessors.Contains(matchPred) || !testBlock.Predecessors.Contains(failPred))
            return false;

        if (testBlock.Successors.Count != 2
            || testBlock.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } testJump
            || NullPredicate(testJump.Operands[1], definitions, bits, new HashSet<LocalVariable>()) is not { } tmpNullPred)
            return false;

        // Verify testBlock has a Phi defining tmpNullPred.Object as (obj on matchPred, 0 on failPred) and no side effects.
        var tmp = tmpNullPred.Object;
        Instruction? tmpPhi = null;
        foreach (var ins in testBlock.Instructions)
        {
            if (ins.OpCode == OpCode.Phi)
            {
                if (ins.Operands.Count != 3 || ins.Destination is not LocalVariable dest) return false;
                var mIdx = testBlock.Predecessors.IndexOf(matchPred);
                var fIdx = testBlock.Predecessors.IndexOf(failPred);
                if (ReferenceEquals(dest, tmp)
                    && MetadataValueProof.SameValue(ins.Operands[mIdx + 1], obj, definitions)
                    && IsZeroValue(ins.Operands[fIdx + 1], definitions))
                {
                    tmpPhi = ins;
                    continue;
                }
                if (MetadataValueProof.SameValue(ins.Operands[mIdx + 1], ins.Operands[fIdx + 1], definitions))
                    continue;
                return false;
            }
            if (ins.OpCode is OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate] }) continue;
            return false;
        }
        if (tmpPhi == null) return false;

        var testTarget = JumpTarget(cfg, testJump);
        if (testTarget == null || !testBlock.Successors.Contains(testTarget)) return false;
        var testOther = testBlock.Successors.Single(s => s != testTarget);
        var throwBlock = tmpNullPred.IsNull ? testTarget : testOther;
        var okEdge = tmpNullPred.IsNull ? testOther : testTarget;

        if (!IsMatchingThrowBlock(method, throwBlock, obj, castType, definitions)) return false;

        var cmoveRegion = new HashSet<Block> { check, testBlock };
        if (matchPass != null) cmoveRegion.Add(matchPass);
        if (failPass != null) cmoveRegion.Add(failPass);

        return RewriteToCastClass(method, cfg, guard, guardJump, obj, castType, tmp, nullEdge, okEdge, testBlock, throwBlock, cmoveRegion, definitions);
    }

    private static bool RewriteToCastClass(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block guard, Instruction guardJump,
        LocalVariable obj, TypeAnalysisContext castType, LocalVariable okValue,
        Block nullEdge, Block okEdge, Block okSource, Block throwBlock, HashSet<Block> region,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        // Resolve common merge block (with optional single-predecessor pure pass-through blocks on nullEdge and/or okEdge).
        Block? merge = null;
        Block? nullPass = null;
        Block? okPass = null;

        if (nullEdge == okEdge)
        { merge = nullEdge; }
        else if (nullEdge.Successors is [var nNext] && nNext == okEdge)
        { merge = okEdge; nullPass = nullEdge; }
        else if (okEdge.Successors is [var oNext] && oNext == nullEdge)
        { merge = nullEdge; okPass = okEdge; }
        else if (nullEdge.Successors is [var nNext2] && okEdge.Successors is [var oNext2] && nNext2 == oNext2)
        { merge = nNext2; nullPass = nullEdge; okPass = okEdge; }

        if (merge == null || merge == guard || merge == cfg.EntryBlock || merge == cfg.ExitBlock || region.Contains(merge))
            return false;

        if (nullPass != null)
        {
            if (nullPass == guard || region.Contains(nullPass) || nullPass.Predecessors is not [var np] || np != guard || !IsPurePassThrough(nullPass))
                return false;
            region.Add(nullPass);
        }
        if (okPass != null)
        {
            if (okPass == guard || region.Contains(okPass) || okPass.Predecessors is not [var op] || op != okSource || !IsPurePassThrough(okPass))
                return false;
            region.Add(okPass);
        }

        var nullPredBlock = nullPass ?? guard;
        var okPredBlock = okPass ?? okSource;
        if (nullPredBlock == okPredBlock) return false;
        if (!merge.Predecessors.Contains(nullPredBlock) || !merge.Predecessors.Contains(okPredBlock)) return false;

        var diamondPreds = new HashSet<Block> { nullPredBlock, okPredBlock };

        // Validate phis in merge: find cast result phi (0 on nullPredBlock, okValue/obj on okPredBlock).
        Instruction? castPhi = null;
        foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi))
        {
            if (phi.Operands.Count != merge.Predecessors.Count + 1 || phi.Destination is not LocalVariable) return false;
            var nullIdx = merge.Predecessors.IndexOf(nullPredBlock);
            var okIdx = merge.Predecessors.IndexOf(okPredBlock);
            var nullVal = phi.Operands[nullIdx + 1];
            var okVal = phi.Operands[okIdx + 1];

            if (castPhi == null
                && IsZeroValue(nullVal, definitions)
                && (MetadataValueProof.SameValue(okVal, okValue, definitions) || MetadataValueProof.SameValue(okVal, obj, definitions)))
            {
                castPhi = phi;
            }
            else if (!MetadataValueProof.SameValue(nullVal, okVal, definitions))
            {
                return false;
            }
        }

        // Verify no local defined inside `region` (including throwBlock if exclusively owned) escapes outside `region`.
        var exclusiveThrow = throwBlock.Predecessors.All(p => region.Contains(p));
        var checkedRegion = new HashSet<Block>(region);
        if (exclusiveThrow) checkedRegion.Add(throwBlock);

        var regionOutputs = new HashSet<LocalVariable>(checkedRegion.SelectMany(b => b.Instructions)
            .Select(i => i.Destination).OfType<LocalVariable>());
        foreach (var block in cfg.Blocks)
        {
            if (checkedRegion.Contains(block)) continue;
            foreach (var ins in block.Instructions)
            {
                if (block == merge && ins.OpCode == OpCode.Phi)
                {
                    for (var p = 0; p < merge.Predecessors.Count; p++)
                        if (!diamondPreds.Contains(merge.Predecessors[p]) && p + 1 < ins.Operands.Count
                            && ins.Operands[p + 1] is LocalVariable l && regionOutputs.Contains(l))
                            return false;
                    continue;
                }
                if (DeadCodeEliminator.UsedLocals(ins).Any(regionOutputs.Contains))
                    return false;
            }
        }

        // Perform the rewrite into `OpCode.CastClass` at the end of `guard`.
        var externalPreds = merge.Predecessors.Where(p => !diamondPreds.Contains(p)).ToList();
        LocalVariable castDest;
        if (castPhi != null && externalPreds.Count == 0)
        {
            castDest = (LocalVariable)castPhi.Destination!;
            castDest.Type = castType;
            merge.Instructions.Remove(castPhi);
        }
        else
        {
            castDest = new LocalVariable("cast", new Register(null, "cast_" + guardJump.Index), castType);
            method.Locals.Add(castDest);
        }

        var keepIndices = new List<int>();
        var repIdx = merge.Predecessors.IndexOf(okPredBlock);
        for (var p = 0; p < merge.Predecessors.Count; p++)
            if (!diamondPreds.Contains(merge.Predecessors[p]))
                keepIndices.Add(p);

        foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi).ToList())
        {
            var newOps = new List<IOperand> { phi.Operands[0] };
            foreach (var k in keepIndices) newOps.Add(phi.Operands[k + 1]);
            newOps.Add(ReferenceEquals(phi, castPhi) ? castDest : phi.Operands[repIdx + 1]);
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

        foreach (var removed in checkedRegion)
        {
            foreach (var s in removed.Successors) s.Predecessors.Remove(removed);
            foreach (var p in removed.Predecessors) p.Successors.Remove(removed);
            cfg.Blocks.Remove(removed);
        }

        guard.Instructions.RemoveAt(guard.Instructions.Count - 1);
        guard.Instructions.Add(new Instruction(guardJump.Index, OpCode.CastClass, castDest, castType, obj));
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

    private static bool IsMatchingThrowBlock(MethodAnalysisContext method, Block block, LocalVariable obj,
        TypeAnalysisContext targetType, Dictionary<LocalVariable, Instruction> definitions)
    {
        Instruction? raiseCall = null;
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Interrupt or OpCode.Return) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] })
                continue;
            if (raiseCall == null && ins.IsCall && ins.Operands.Count >= 3 && ins.Operands[0] is Immediate target
                && X86ExceptionHelpers.IsInvalidCastRaiser(method.AppContext, target.UnsignedValue))
            {
                var firstArg = ins.OpCode == OpCode.Call ? 2 : 1;
                if (ins.Operands.Count <= firstArg + 1) return false;
                if (ins.NativeArgumentRegisters is { } regs && (regs.Count < 2 || regs[0] != "rcx" || regs[1] != "rdx"))
                    return false;
                var argObj = ins.Operands[firstArg];
                var argType = ins.Operands[firstArg + 1];
                if (!MetadataValueProof.SameValue(argObj, obj, definitions)) return false;
                var resolvedArgType = MetadataValueProof.ExactType(argType, definitions, method);
                if (resolvedArgType == null || !NativeMethodInfoDispatchRecovery.SameType(resolvedArgType, targetType)) return false;
                raiseCall = ins;
                continue;
            }
            return false;
        }
        return raiseCall != null;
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

    private static bool IsCastReferenceTarget(TypeAnalysisContext type, MethodAnalysisContext? method = null) =>
        (method != null ? MetadataValueProof.IsValidClassTokenInMethod(type, method) : MetadataValueProof.IsClosedClassToken(type))
        && !type.IsValueType && KeyFunctionRecovery.IsInstTarget(type);

    private static bool IsSealedReferenceClass(TypeAnalysisContext type)
    {
        if (!IsCastReferenceTarget(type)) return false;
        if (type is SzArrayTypeAnalysisContext szArray)
        {
            var elem = szArray.ElementType;
            return elem.IsValueType || (!elem.IsInterface && (elem.Attributes & TypeAttributes.Sealed) != 0);
        }
        return (type.Attributes & TypeAttributes.Sealed) != 0
            && !type.IsInterface
            && type is not ArrayTypeAnalysisContext;
    }

    private static bool IsManagedReference(TypeAnalysisContext? type) => type is { IsValueType: false }
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);
}
