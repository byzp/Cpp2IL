using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Recovers IL2CPP's inlined non-sealed class hierarchy check:
//   klass = [obj + 0]
//   targetDepth = [typeof(T) + 0x12C] (u8)
//   objDepth    = [klass + 0x12C] (u8)
//   if (objDepth < targetDepth) goto fail;
//   hier  = [klass + 0xC8]
//   entry = [hier + targetDepth * 8 - 8]
//   if (entry != typeof(T)) goto fail; else goto match;
// Rewrites the 2-block hierarchy check into:
//   OpCode.IsInst tmp, T, obj
//   CheckEqual / CheckNotEqual + ConditionalJump fail/match
// When `fail` is a proven InvalidCastException raiser (`CastClassRecovery`) or `match`/`fail`
// feed an `isinst` merge, subsequent passes (CastClassRecovery / DeadCodeEliminator) fold it cleanly
// and eliminate every native Il2CppClass* pointer!
internal static class HierarchyIsInstRecovery
{
    private const long TypeHierarchyOffset64 = 0xC8;
    private const long TypeHierarchyDepthOffset64 = 0x12C;

    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.is32Bit || method.AppContext.MetadataVersion is < 27 or > 31.1f)
            return false;

        var cfg = method.ControlFlowGraph!;
        var changed = false;
        while (TryRecoverOne(method, cfg))
            changed = true;

        if (changed)
        {
            DeadCodeEliminator.Run(method);
            cfg.RemoveUnreachableBlocks();
            method.DominatorInfo = new DominatorInfo(cfg);
        }
        return changed;
    }

    private static bool TryRecoverOne(MethodAnalysisContext method, ISILControlFlowGraph cfg)
    {
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);

        foreach (var depthBlock in cfg.Blocks.ToList())
        {
            if (depthBlock.Successors.Count != 2
                || depthBlock.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } depthJump)
                continue;

            if (DepthComparePredicate(depthJump.Operands[1], definitions, new HashSet<LocalVariable>()) is not { } depthPred)
                continue;

            var targetType = depthPred.TargetType;
            if (!IsHierarchyTarget(targetType)) continue;

            var obj = depthPred.Object;
            if (!IsManagedReference(obj.Type)) continue;

            var depthTarget = JumpTarget(cfg, depthJump);
            if (depthTarget == null || !depthBlock.Successors.Contains(depthTarget)) continue;
            var depthOther = depthBlock.Successors.Single(s => s != depthTarget);

            // Unsigned objDepth < targetDepth => CF == 1 => fail.
            var failBlock = depthPred.IsLessThan ? depthTarget : depthOther;
            var hierBlock = depthPred.IsLessThan ? depthOther : depthTarget;

            if (hierBlock == depthBlock || hierBlock == cfg.EntryBlock || hierBlock == cfg.ExitBlock
                || hierBlock.Predecessors is not [var hierPred] || hierPred != depthBlock
                || hierBlock.Successors.Count != 2
                || hierBlock.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } hierJump)
                continue;

            if (HierarchyEntryPredicate(hierJump.Operands[1], depthPred.KlassLocal, depthPred.TargetDepthLocal, targetType, definitions, new HashSet<LocalVariable>())
                is not { } hierPredInfo)
                continue;

            var hierTarget = JumpTarget(cfg, hierJump);
            if (hierTarget == null || !hierBlock.Successors.Contains(hierTarget)) continue;
            var hierOther = hierBlock.Successors.Single(s => s != hierTarget);

            var matchEdge = hierPredInfo.IsEqual ? hierTarget : hierOther;
            var hierFailEdge = hierPredInfo.IsEqual ? hierOther : hierTarget;
            if (hierFailEdge != failBlock) continue;

            // Ensure hierBlock contains only pure hierarchy-lookup instructions (no side effects).
            if (!IsPureHierarchyBlock(hierBlock, depthPred.KlassLocal, depthPred.TargetDepthLocal, definitions))
                continue;

            // Ensure no local defined in hierBlock escapes outside hierBlock!
            var hierOutputs = new HashSet<LocalVariable>(hierBlock.Instructions
                .Select(i => i.Destination).OfType<LocalVariable>());
            var escaped = false;
            foreach (var block in cfg.Blocks)
            {
                if (block == hierBlock) continue;
                foreach (var ins in block.Instructions)
                {
                    if (block == failBlock && ins.OpCode == OpCode.Phi)
                    {
                        var hIdx = failBlock.Predecessors.IndexOf(hierBlock);
                        var dIdx = failBlock.Predecessors.IndexOf(depthBlock);
                        if (hIdx < 0 || dIdx < 0 || ins.Operands.Count != failBlock.Predecessors.Count + 1)
                        { escaped = true; break; }
                        if (!MetadataValueProof.SameValue(ins.Operands[hIdx + 1], ins.Operands[dIdx + 1], definitions))
                        { escaped = true; break; }
                        continue;
                    }
                    if (DeadCodeEliminator.UsedLocals(ins).Any(hierOutputs.Contains))
                    { escaped = true; break; }
                }
                if (escaped) break;
            }
            if (escaped) continue;

            // Check matchEdge phis don't reference hierOutputs.
            foreach (var phi in matchEdge.Instructions.Where(i => i.OpCode == OpCode.Phi))
            {
                var hIdx = matchEdge.Predecessors.IndexOf(hierBlock);
                if (hIdx >= 0 && hIdx + 1 < phi.Operands.Count && phi.Operands[hIdx + 1] is LocalVariable l && hierOutputs.Contains(l))
                { escaped = true; break; }
            }
            if (escaped) continue;

            // Also verify whether a dominating null check proves `obj != null` at depthBlock
            // (so excising the `[obj+0]` header read does not drop a NullReferenceException fault),
            // OR preserve a `NullCheck obj` before `IsInst` if `obj` is not proven non-null!
            var objProvenNonNull = IsProvenNonNullAtBlock(cfg, new DominatorInfo(cfg), definitions, obj, depthBlock);

            // Rewrite:
            // Remove hierBlock, replace depthBlock's trailing ConditionalJump with:
            //   [NullCheck obj] (if not already proven non-null)
            //   IsInst tmp, targetType, obj
            //   CheckEqual isNull, tmp, 0
            //   ConditionalJump failBlock, isNull
            // and NOP the dead metadata reads (`[typeof(T)+0x12C]`, `[klass+0x12C]`, and `[obj+0]` if unused elsewhere).
            var isInstResult = new LocalVariable("isinst", new Register(null, "hier_isinst_" + depthJump.Index), targetType);
            var isNullFlag = new LocalVariable("isinstNull", new Register(null, "hier_null_" + depthJump.Index), method.AppContext.SystemTypes.SystemBooleanType);
            method.Locals.Add(isInstResult);
            method.Locals.Add(isNullFlag);

            // Update Phis in failBlock: remove the hierBlock incoming edge (already verified identical to depthBlock's edge).
            var failHierIdx = failBlock.Predecessors.IndexOf(hierBlock);
            if (failHierIdx >= 0)
            {
                foreach (var phi in failBlock.Instructions.Where(i => i.OpCode == OpCode.Phi).ToList())
                {
                    if (failHierIdx + 1 < phi.Operands.Count)
                        phi.RemoveOperandAt(failHierIdx + 1);
                    if (phi.Operands.Count == 2)
                    {
                        phi.OpCode = OpCode.Move;
                        phi.SetOperands(phi.Operands[0], phi.Operands[1]);
                    }
                }
                failBlock.Predecessors.RemoveAt(failHierIdx);
            }

            // Update Phis/predecessors in matchEdge: replace hierBlock predecessor with depthBlock.
            var matchHierIdx = matchEdge.Predecessors.IndexOf(hierBlock);
            if (matchHierIdx >= 0)
                matchEdge.Predecessors[matchHierIdx] = depthBlock;

            // Excise hierBlock.
            cfg.Blocks.Remove(hierBlock);

            // Rewrite depthBlock terminator.
            depthBlock.Instructions.RemoveAt(depthBlock.Instructions.Count - 1);
            if (!objProvenNonNull)
                depthBlock.Instructions.Add(new Instruction(depthJump.Index, OpCode.NullCheck, obj));
            depthBlock.Instructions.Add(new Instruction(depthJump.Index, OpCode.IsInst, isInstResult, targetType, obj));
            depthBlock.Instructions.Add(new Instruction(depthJump.Index, OpCode.CheckEqual, isNullFlag, isInstResult, new Immediate(0)));
            depthBlock.Instructions.Add(new Instruction(depthJump.Index, OpCode.ConditionalJump, failBlock, isNullFlag));

            depthBlock.Successors.Clear();
            depthBlock.Successors.Add(matchEdge);
            depthBlock.Successors.Add(failBlock);
            if (!failBlock.Predecessors.Contains(depthBlock)) failBlock.Predecessors.Add(depthBlock);

            depthBlock.CalculateBlockType();
            failBlock.CalculateBlockType();
            matchEdge.CalculateBlockType();

            // Clean up now-dead depth/header metadata reads whose destinations have 0 remaining uses!
            // (DeadCodeEliminator skips MemoryOperand reads conservatively due to MayFault, so we
            // explicitly NOP these proven-infallible metadata loads once their consumers are gone.)
            DeadCodeEliminator.Run(method);
            var usedAfter = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
            foreach (var readIns in new[] { depthPred.TargetDepthLoad, depthPred.ObjDepthLoad, depthPred.KlassLoad })
            {
                if (readIns != null && readIns.Destination is LocalVariable dst && !usedAfter.Contains(dst))
                {
                    readIns.OpCode = OpCode.Nop;
                    readIns.SetOperands();
                }
            }
            DeadCodeEliminator.Run(method);
            // Re-run used check for KlassLoad in case ObjDepthLoad was its only user.
            usedAfter = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
            if (depthPred.KlassLoad != null && depthPred.KlassLoad.Destination is LocalVariable kDst && !usedAfter.Contains(kDst))
            {
                depthPred.KlassLoad.OpCode = OpCode.Nop;
                depthPred.KlassLoad.SetOperands();
                DeadCodeEliminator.Run(method);
            }
            TryFoldIsInstAsDiamond(method, cfg, depthBlock, matchEdge, failBlock, isInstResult, obj);
            return true;
        }
        return false;
    }

    // Folds the immediately following `as`-operator diamond produced by MSVC's
    // `match: flag=1; fail: flag=0; merge: flag!=0 ? obj : null` directly into
    // `dst = isinst` (preserving exact subtype `targetType` on downstream field accesses).
    private static void TryFoldIsInstAsDiamond(MethodAnalysisContext method, ISILControlFlowGraph cfg,
        Block depthBlock, Block matchEdge, Block failBlock, LocalVariable isInstResult, LocalVariable obj)
    {
        if (matchEdge.Predecessors.Count != 1 || failBlock.Predecessors.Count != 1
            || matchEdge.Successors.Count != 1 || failBlock.Successors.Count != 1)
            return;
        var flagMerge = matchEdge.Successors[0];
        if (flagMerge != failBlock.Successors[0] || flagMerge.Predecessors.Count != 2 || flagMerge.Successors.Count != 2)
            return;
        if (matchEdge == depthBlock || failBlock == depthBlock || flagMerge == depthBlock) return;
        if (!IsPureFlagEdge(matchEdge) || !IsPureFlagEdge(failBlock)) return;

        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var mIdx = flagMerge.Predecessors.IndexOf(matchEdge);
        var fIdx = flagMerge.Predecessors.IndexOf(failBlock);
        if (mIdx < 0 || fIdx < 0) return;

        Instruction? flagPhi = null;
        foreach (var phi in flagMerge.Instructions.Where(i => i.OpCode == OpCode.Phi))
        {
            if (phi.Operands.Count != 3 || phi.Destination is not LocalVariable) return;
            var mVal = ResolveIntConst(phi.Operands[1 + mIdx], definitions);
            var fVal = ResolveIntConst(phi.Operands[1 + fIdx], definitions);
            if (mVal == 1 && fVal == 0 && flagPhi == null) flagPhi = phi;
            else if (!MetadataValueProof.SameValue(phi.Operands[1 + mIdx], phi.Operands[1 + fIdx], definitions)) return;
        }
        if (flagPhi?.Destination is not LocalVariable flagLocal) return;

        if (flagMerge.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block jumpTarget, var condOp] })
            return;
        if (!IsPureFlagMerge(flagMerge, flagLocal, condOp, definitions, out var jumpsWhenZero)) return;

        var fallthrough = flagMerge.Successors.FirstOrDefault(s => s != jumpTarget);
        if (fallthrough == null) return;
        var trueBranch = jumpsWhenZero ? fallthrough : jumpTarget;
        var falseBranch = jumpsWhenZero ? jumpTarget : fallthrough;

        // Match `trueBranch` -> `finalMerge` (supplying `obj`) and `falseBranch` -> `finalMerge` (supplying `0`),
        // allowing `falseBranch` to be `finalMerge` itself (when `cmovne` skipped a single-block assignment).
        Block finalMerge;
        Block truePred;
        Block falsePred;
        var excise = new HashSet<Block> { matchEdge, failBlock, flagMerge };

        if (trueBranch.Predecessors.Count == 1 && trueBranch.Successors.Count == 1 && IsPureEmptyOrMoveOnly(trueBranch))
        {
            finalMerge = trueBranch.Successors[0];
            truePred = trueBranch;
            excise.Add(trueBranch);
        }
        else return;

        if (falseBranch == finalMerge)
        {
            falsePred = flagMerge;
        }
        else if (falseBranch.Predecessors.Count == 1 && falseBranch.Successors.Count == 1
            && falseBranch.Successors[0] == finalMerge && IsPureEmptyOrMoveOnly(falseBranch))
        {
            falsePred = falseBranch;
            excise.Add(falseBranch);
        }
        else return;

        if (excise.Contains(finalMerge) || excise.Contains(depthBlock)) return;

        var tPredIdx = finalMerge.Predecessors.IndexOf(truePred);
        var fPredIdx = finalMerge.Predecessors.IndexOf(falsePred);
        if (tPredIdx < 0 || fPredIdx < 0 || tPredIdx == fPredIdx) return;

        // Ensure no local defined inside `excise` escapes outside `excise` except through `finalMerge` Phis.
        var internalDefs = new HashSet<LocalVariable>(excise.SelectMany(b => b.Instructions)
            .Select(i => i.Destination).OfType<LocalVariable>());
        foreach (var b in cfg.Blocks)
        {
            if (excise.Contains(b)) continue;
            foreach (var ins in b.Instructions)
            {
                if (b == finalMerge && ins.OpCode == OpCode.Phi) continue;
                if (DeadCodeEliminator.UsedLocals(ins).Any(internalDefs.Contains)) return;
            }
        }

        // Verify every Phi in `finalMerge` either selects `(obj, 0)` on `(tPredIdx, fPredIdx)` or is identical on both!
        var resultPhis = new List<Instruction>();
        foreach (var phi in finalMerge.Instructions.Where(i => i.OpCode == OpCode.Phi))
        {
            if (phi.Operands.Count != 1 + finalMerge.Predecessors.Count) return;
            var tOp = phi.Operands[1 + tPredIdx];
            var fOp = phi.Operands[1 + fPredIdx];
            if (MetadataValueProof.SameValue(tOp, obj, definitions) && ResolveIntConst(fOp, definitions) == 0)
            {
                resultPhis.Add(phi);
            }
            else if (!MetadataValueProof.SameValue(tOp, fOp, definitions))
            {
                return;
            }
        }
        if (resultPhis.Count == 0) return;

        // Rewrite `depthBlock` to jump directly to `finalMerge`, collapsing `(tPredIdx, fPredIdx)` into `depthBlock`
        // and supplying `isInstResult` on every result Phi!
        var keepIdx = System.Math.Min(tPredIdx, fPredIdx);
        var dropIdx = System.Math.Max(tPredIdx, fPredIdx);
        foreach (var phi in finalMerge.Instructions.Where(i => i.OpCode == OpCode.Phi).ToList())
        {
            if (resultPhis.Contains(phi))
                phi.SetOperand(1 + keepIdx, isInstResult);
            phi.RemoveOperandAt(1 + dropIdx);
            if (phi.Operands.Count == 2)
            {
                phi.OpCode = OpCode.Move;
                phi.SetOperands(phi.Operands[0], phi.Operands[1]);
            }
        }
        finalMerge.Predecessors[keepIdx] = depthBlock;
        finalMerge.Predecessors.RemoveAt(dropIdx);

        // Remove the `CheckEqual isNull` and `ConditionalJump failBlock` at the end of `depthBlock`, replacing with `Jump finalMerge`.
        if (depthBlock.Instructions.Count >= 2
            && depthBlock.Instructions[^1].OpCode == OpCode.ConditionalJump
            && depthBlock.Instructions[^2].OpCode == OpCode.CheckEqual)
        {
            depthBlock.Instructions.RemoveRange(depthBlock.Instructions.Count - 2, 2);
        }
        else
        {
            depthBlock.Instructions.RemoveAt(depthBlock.Instructions.Count - 1);
        }
        depthBlock.Instructions.Add(new Instruction(-1, OpCode.Jump, finalMerge));
        depthBlock.Successors.Clear();
        depthBlock.Successors.Add(finalMerge);
        depthBlock.CalculateBlockType();
        finalMerge.CalculateBlockType();

        foreach (var ex in excise) cfg.Blocks.Remove(ex);
        DeadCodeEliminator.Run(method);

        static bool IsPureFlagEdge(Block b) => b.Instructions.All(ins =>
            ins.OpCode is OpCode.Nop or OpCode.Jump or OpCode.Move or OpCode.IntegerInsert or OpCode.IntegerExtract
                or OpCode.Xor or OpCode.And or OpCode.Or or OpCode.Not
                or (>= OpCode.CheckEqual and <= OpCode.FloatCompareFlag)
            && !ins.Operands.Any(DeadCodeEliminator.MayFault));

        static bool IsPureEmptyOrMoveOnly(Block b) => b.Instructions.All(ins =>
            ins.OpCode is OpCode.Nop or OpCode.Jump or OpCode.Move && !ins.Operands.Any(DeadCodeEliminator.MayFault));

        static bool IsPureFlagMerge(Block b, LocalVariable flag, IOperand cond, Dictionary<LocalVariable, Instruction> defs, out bool jumpsWhenZero)
        {
            jumpsWhenZero = false;
            if (!b.Instructions.All(ins => ins.OpCode is OpCode.Phi or OpCode.Nop or OpCode.ConditionalJump
                or OpCode.Move or OpCode.IntegerTestFlag or OpCode.IntegerCompareFlag or OpCode.CheckEqual or OpCode.Not
                or OpCode.IntegerExtract && !ins.Operands.Any(DeadCodeEliminator.MayFault)))
                return false;
            var cur = cond;
            var inverted = false;
            var seen = new HashSet<LocalVariable>();
            while (cur is LocalVariable lv && seen.Add(lv) && defs.TryGetValue(lv, out var def))
            {
                if (def is { OpCode: OpCode.Not, Operands: [_, var inner] }) { inverted = !inverted; cur = inner; continue; }
                if (def is { OpCode: OpCode.Move, Operands: [_, var mSrc] }) { cur = mSrc; continue; }
                if (def is { OpCode: OpCode.IntegerTestFlag, Operands: [_, var a, var bOp, _, Immediate { Value: (int)IntegerFlag.Zero }] }
                    && MetadataValueProof.SameValue(a, flag, defs) && MetadataValueProof.SameValue(bOp, flag, defs))
                { jumpsWhenZero = !inverted; return true; }
                if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var a2, Immediate { Value: 0 }, _, Immediate { Value: (int)IntegerFlag.Zero }] }
                    && MetadataValueProof.SameValue(a2, flag, defs))
                { jumpsWhenZero = !inverted; return true; }
                if (def is { OpCode: OpCode.CheckEqual, Operands: [_, var a3, Immediate { Value: 0 }] }
                    && MetadataValueProof.SameValue(a3, flag, defs))
                { jumpsWhenZero = !inverted; return true; }
                break;
            }
            return false;
        }

        static long? ResolveIntConst(IOperand op, Dictionary<LocalVariable, Instruction> defs)
        {
            var cur = op;
            var seen = new HashSet<LocalVariable>();
            while (cur is LocalVariable lv && seen.Add(lv) && defs.TryGetValue(lv, out var def))
            {
                if (def is { OpCode: OpCode.Move, Operands: [_, var s] }) { cur = s; continue; }
                if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, var s2, _, Immediate { Value: 0 }, _] }) { cur = s2; continue; }
                if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var s3, _, Immediate { Value: 0 }] }) { cur = s3; continue; }
                break;
            }
            return cur is Immediate imm ? imm.Value : null;
        }
    }

    private sealed record DepthPred(LocalVariable Object, LocalVariable KlassLocal, LocalVariable TargetDepthLocal,
        TypeAnalysisContext TargetType, bool IsLessThan,
        Instruction? KlassLoad, Instruction? ObjDepthLoad, Instruction? TargetDepthLoad);

    private static DepthPred? DepthComparePredicate(IOperand operand, Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return DepthComparePredicate(src, definitions, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && DepthComparePredicate(inner, definitions, seen) is { } inv)
            return inv with { IsLessThan = !inv.IsLessThan };

        // Unsigned 8-bit compare: IntegerCompareFlag(cf, objDepth, targetDepth, 8, Carry)
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var lhs, var rhs, Immediate { Value: 8 }, Immediate { Value: (int)IntegerFlag.Carry }] })
        {
            if (IsObjDepthRead(lhs, definitions) is { } objInfo && IsTargetDepthRead(rhs, definitions) is { } tgtInfo)
                return new DepthPred(objInfo.Object, objInfo.KlassLocal, tgtInfo.DepthLocal, tgtInfo.TargetType, IsLessThan: true,
                    objInfo.KlassLoad, objInfo.ObjDepthLoad, tgtInfo.TargetDepthLoad);
        }
        return null;
    }

    private static (LocalVariable Object, LocalVariable KlassLocal, Instruction? KlassLoad, Instruction? ObjDepthLoad)? IsObjDepthRead(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        Instruction? objDepthLoad = null;
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (src is MemoryOperand) objDepthLoad = def;
            operand = src;
        }
        if (operand is not MemoryOperand { Base: LocalVariable klassLocal, Index: null, Scale: 0, Addend: TypeHierarchyDepthOffset64,
                WidthBits: 8, IsFloatingPoint: false, IsLocalStorage: false })
            return null;
        if (ResolveObjectFromHeader(klassLocal, definitions) is not { } header) return null;
        return (header.Object, klassLocal, header.KlassLoad, objDepthLoad);
    }

    private static (LocalVariable DepthLocal, TypeAnalysisContext TargetType, Instruction? TargetDepthLoad)? IsTargetDepthRead(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (operand is not LocalVariable depthLocal) return null;
        Instruction? targetDepthLoad = null;
        var cur = operand;
        var seen = new HashSet<LocalVariable>();
        while (cur is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] })
            {
                if (src is MemoryOperand) targetDepthLoad = def;
                cur = src; continue;
            }
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var val, Immediate { Value: 32 }, Immediate { Value: 0 }] }) { cur = val; continue; }
            if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, var src2, Immediate { Value: 8 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }) { cur = src2; continue; }
            break;
        }
        if (cur is not MemoryOperand { Base: LocalVariable targetKlass, Index: null, Scale: 0, Addend: TypeHierarchyDepthOffset64,
                WidthBits: 8, IsFloatingPoint: false, IsLocalStorage: false })
            return null;
        if (MetadataValueProof.ExactType(targetKlass, definitions) is not { } targetType) return null;
        return (depthLocal, targetType, targetDepthLoad);
    }

    private static (LocalVariable Object, Instruction? KlassLoad)? ResolveObjectFromHeader(LocalVariable klassLocal, Dictionary<LocalVariable, Instruction> definitions)
    {
        Instruction? klassLoad = null;
        IOperand cur = klassLocal;
        var seen = new HashSet<LocalVariable>();
        while (cur is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (src is MemoryOperand) klassLoad = def;
            cur = src;
        }
        if (cur is MemoryOperand { Base: LocalVariable obj, Index: null, Scale: 0, Addend: 0, WidthBits: 64,
                IsFloatingPoint: false, SignExtend: false, ClearUpper32: false, IsLocalStorage: false })
            return (obj, klassLoad);
        return null;
    }

    private static bool IsProvenNonNullAtBlock(ISILControlFlowGraph cfg, DominatorInfo dominators,
        Dictionary<LocalVariable, Instruction> definitions, LocalVariable obj, Block atBlock)
    {
        var canonical = MetadataValueProof.Origin(obj, definitions) as LocalVariable ?? obj;
        var visited = new HashSet<Block>();
        var cur = atBlock;
        while (cur != null && cur != cfg.EntryBlock && visited.Add(cur))
        {
            if (cur.Predecessors is [var pred] && pred.Successors.Count == 2
                && pred.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump, Operands: [var targetOp, var condOp] })
            {
                var target = JumpTarget(cfg, pred.Instructions[^1]);
                if (target != null && pred.Successors.Contains(target)
                    && NullPred(condOp, definitions, new HashSet<LocalVariable>()) is { } predInfo)
                {
                    var testedCanon = MetadataValueProof.Origin(predInfo.Tested, definitions) as LocalVariable ?? predInfo.Tested;
                    if (ReferenceEquals(testedCanon, canonical))
                    {
                        var nonNullEdge = predInfo.IsNullWhenTrue ? pred.Successors.Single(s => s != target) : target;
                        if (cur == nonNullEdge) return true;
                    }
                }
            }
            if (!dominators.ImmediateDominators.TryGetValue(cur, out var idom) || idom == cur) break;
            cur = idom;
        }
        return false;

        static (LocalVariable Tested, bool IsNullWhenTrue)? NullPred(IOperand op, Dictionary<LocalVariable, Instruction> defs, HashSet<LocalVariable> seen)
        {
            if (op is not LocalVariable l || !seen.Add(l) || !defs.TryGetValue(l, out var d)) return null;
            if (d is { OpCode: OpCode.Move, Operands: [_, var s] }) return NullPred(s, defs, seen);
            if (d is { OpCode: OpCode.Not, Operands: [_, var inner] } && NullPred(inner, defs, seen) is { } inv)
                return (inv.Tested, !inv.IsNullWhenTrue);
            if (d is { OpCode: OpCode.IntegerTestFlag, Operands: [_, LocalVariable a, LocalVariable b, Immediate { Value: 64 }, Immediate { Value: (int)IntegerFlag.Zero }] }
                && ReferenceEquals(a, b))
                return (a, true);
            if (d is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable x, Immediate { Value: 0 }] })
                return (x, d.OpCode == OpCode.CheckEqual);
            return null;
        }
    }

    private static (bool IsEqual, LocalVariable EntryLocal)? HierarchyEntryPredicate(IOperand operand,
        LocalVariable klassLocal, LocalVariable targetDepthLocal, TypeAnalysisContext targetType,
        Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] })
            return HierarchyEntryPredicate(src, klassLocal, targetDepthLocal, targetType, definitions, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] }
            && HierarchyEntryPredicate(inner, klassLocal, targetDepthLocal, targetType, definitions, seen) is { } inv)
            return (!inv.IsEqual, inv.EntryLocal);

        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var left, var right, Immediate { Value: 64 }, Immediate { Value: (int)IntegerFlag.Zero }] })
        {
            if (IsHierarchySlotRead(left, klassLocal, targetDepthLocal, definitions) && ReferenceEquals(MetadataValueProof.ExactType(right, definitions), targetType))
                return (true, left as LocalVariable ?? local);
            if (IsHierarchySlotRead(right, klassLocal, targetDepthLocal, definitions) && ReferenceEquals(MetadataValueProof.ExactType(left, definitions), targetType))
                return (true, right as LocalVariable ?? local);
        }
        if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] })
        {
            var isEq = def.OpCode == OpCode.CheckEqual;
            if (IsHierarchySlotRead(a, klassLocal, targetDepthLocal, definitions) && ReferenceEquals(MetadataValueProof.ExactType(b, definitions), targetType))
                return (isEq, a as LocalVariable ?? local);
            if (IsHierarchySlotRead(b, klassLocal, targetDepthLocal, definitions) && ReferenceEquals(MetadataValueProof.ExactType(a, definitions), targetType))
                return (isEq, b as LocalVariable ?? local);
        }
        return null;
    }

    private static bool IsHierarchySlotRead(IOperand operand, LocalVariable klassLocal, LocalVariable targetDepthLocal,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
            operand = src;
        if (operand is not MemoryOperand { Base: LocalVariable hierLocal, Index: LocalVariable idxLocal, Scale: 8,
                Addend: -8, WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false })
            return false;
        if (!MetadataValueProof.SameValue(idxLocal, targetDepthLocal, definitions))
        {
            IOperand unwrappedIdx = idxLocal;
            var seenIdx = new HashSet<LocalVariable>();
            var matchedDepth = false;
            while (unwrappedIdx is LocalVariable il && seenIdx.Add(il) && definitions.TryGetValue(il, out var idxDef))
            {
                if (idxDef is { OpCode: OpCode.Move, Operands: [_, var iSrc] })
                {
                    if (MetadataValueProof.SameValue(iSrc, targetDepthLocal, definitions)) { matchedDepth = true; break; }
                    unwrappedIdx = iSrc;
                    continue;
                }
                if (idxDef is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var iSrc32, Immediate { Value: 32 }, Immediate { Value: 0 }] })
                {
                    if (MetadataValueProof.SameValue(iSrc32, targetDepthLocal, definitions)) { matchedDepth = true; break; }
                    unwrappedIdx = iSrc32;
                    continue;
                }
                break;
            }
            if (!matchedDepth) return false;
        }

        // Verify hierLocal = [klassLocal + 0xC8]
        IOperand cur = hierLocal;
        var seenH = new HashSet<LocalVariable>();
        while (cur is LocalVariable hl && seenH.Add(hl) && definitions.TryGetValue(hl, out var hDef)
            && hDef is { OpCode: OpCode.Move, Operands: [_, var hSrc] })
            cur = hSrc;
        return cur is MemoryOperand { Base: LocalVariable hb, Index: null, Scale: 0, Addend: TypeHierarchyOffset64,
            WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false }
            && MetadataValueProof.SameValue(hb, klassLocal, definitions);
    }

    private static bool IsPureHierarchyBlock(Block block, LocalVariable klassLocal, LocalVariable targetDepthLocal,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] })
                continue;
            if (ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable, _, var insSrc, Immediate { Value: 32 }, Immediate { Value: 0 }] }
                && MetadataValueProof.SameValue(insSrc, targetDepthLocal, definitions))
                continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable hb, Index: null, Scale: 0, Addend: TypeHierarchyOffset64, WidthBits: 64 }] }
                && MetadataValueProof.SameValue(hb, klassLocal, definitions))
                continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Index: LocalVariable, Scale: 8, Addend: -8, WidthBits: 64 } slotMem] }
                && IsHierarchySlotRead(slotMem, klassLocal, targetDepthLocal, definitions))
                continue;
            return false;
        }
        return true;
    }

    private static Block? JumpTarget(ISILControlFlowGraph cfg, Instruction jump) => jump.Operands[0] switch
    {
        Block b => b,
        Instruction ins => cfg.FindBlockByInstruction(ins),
        _ => null,
    };

    private static bool IsHierarchyTarget(TypeAnalysisContext type) =>
        MetadataValueProof.IsClosedClassToken(type)
        && !type.IsValueType && !type.IsInterface
        && type is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext)
        && KeyFunctionRecovery.IsInstTarget(type);

    private static bool IsManagedReference(TypeAnalysisContext? type) => type is { IsValueType: false }
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);
}
