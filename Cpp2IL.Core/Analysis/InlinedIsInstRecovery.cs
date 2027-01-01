using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using NativeInstruction = Iced.Intel.Instruction;
using NativeRegister = Iced.Intel.Register;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Analysis;

// Recovers MSVC LTCG-inlined copies of `il2cpp::vm::Object::IsInst(obj, T)`:
//   1. Fast path: `Class::IsAssignableFrom(T, obj->klass)` (often mapped as RuntimeTypeHandle.type_is_assignable_from)
//   2. COM fallback: `obj->klass->flags2 & importMask` -> interface / VAR / MVAR -> `interopData->guid` -> `COM::QueryInterface(obj, guid)`
//   3. Object-class fallback: `T == il2cpp_defaults.object_class ? obj : null`
// Rewrites the entire ~14-block subgraph into `[NullCheck obj] + OpCode.IsInst` (and NOPs the dead `[obj+0]`
// header read), allowing CastClassRecovery to immediately fold checked casts into `OpCode.CastClass`.
// Zero hardcoded VAs/offsets: every address, offset, and mask is dynamically extracted from the binary's own
// `il2cpp_vm_object_is_inst` helper.
internal static class InlinedIsInstRecovery
{
    internal sealed record InlinedIsInstSignature(
        ulong IsAssignableFromVa,
        ulong ComQueryInterfaceVa,
        ulong ObjectClassSlotVa,
        long ImportFlagsOffset,
        byte ImportFlagsMask,
        long TypeFlagsOffset,
        byte InterfaceFlagMask,
        long ByvalTypeOffset,
        byte VarTypeCode,
        byte MVarTypeCode,
        long InteropDataOffset,
        long GuidOffset);

    private sealed class CachedSignature(InlinedIsInstSignature? value)
    {
        internal readonly InlinedIsInstSignature? Value = value;
    }

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, CachedSignature> SignatureCache = new();

    internal static bool Run(MethodAnalysisContext method)
    {
        var sig = SignatureCache.GetValue(method.AppContext,
            app => new CachedSignature(ExtractSignature(app))).Value;
        if (sig == null) return false;

        return Run(method, sig);
    }

    internal static bool Run(MethodAnalysisContext method, InlinedIsInstSignature sig)
    {

        var cfg = method.ControlFlowGraph;
        if (cfg == null || !cfg.Instructions.Any(i => IsAssignableFromCall(i, sig)))
            return false;

        var changed = false;
        while (TryRecoverOne(method, cfg, sig))
            changed = true;

        if (changed)
        {
            DeadCodeEliminator.Run(method);
            cfg.RemoveUnreachableBlocks();
            method.DominatorInfo = new DominatorInfo(cfg);
        }
        return changed;
    }

    private static bool IsAssignableFromCall(Instruction ins, InlinedIsInstSignature sig) =>
        ins.OpCode == OpCode.Call && ins.Operands.Count >= 4 && ins.Operands[1] is LocalVariable
        && (ins.Operands[0] is MethodAnalysisContext m && (m.UnderlyingPointer == sig.IsAssignableFromVa
                || (m.AppContext.MethodsByAddress.TryGetValue(sig.IsAssignableFromVa, out var mapped) && mapped.Contains(m)))
            || ins.Operands[0] is Immediate imm && imm.UnsignedValue == sig.IsAssignableFromVa);

    private static InlinedIsInstSignature? ExtractSignature(ApplicationAnalysisContext app)
    {
        if (app.Binary.is32Bit || app.InstructionSet is not X86InstructionSet) return null;
        var isInstVa = app.GetOrCreateKeyFunctionAddresses().il2cpp_vm_object_is_inst;
        if (isInstVa == 0) return null;

        InstructionList rawBody;
        try { rawBody = X86Utils.GetMethodBodyAtVirtAddressNew(isInstVa, false, app); }
        catch { return null; }

        var body = new List<NativeInstruction>(rawBody.Count);
        foreach (var ins in rawBody)
        {
            if (ins.Mnemonic == Mnemonic.Nop) continue;
            if (ins.Mnemonic == Mnemonic.Int3) break;
            body.Add(ins);
        }
        if (body.Count < 20 || body.Count > 120) return null;

        var ipToIdx = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++) ipToIdx[body[i].IP] = i;

        // 1. Track entry registers (`rcx` = obj, `rdx` = targetClass) up to Call #1 (IsAssignableFrom).
        var savedObjReg = NativeRegister.RCX;
        var targetClassReg = NativeRegister.RDX;
        var objKlassReg = NativeRegister.None;
        var call1Idx = -1;
        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.FlowControl == FlowControl.Call)
            {
                if (ins.Op0Kind != OpKind.NearBranch64) return null;
                call1Idx = i;
                break;
            }
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 8)
            {
                if (ins.Op1Kind == OpKind.Register && ins.Op1Register.GetSize() == 8)
                {
                    if (ins.Op1Register == savedObjReg && ins.Op0Register != NativeRegister.RCX && ins.Op0Register != NativeRegister.RDX)
                        savedObjReg = ins.Op0Register;
                    else if (ins.Op1Register == targetClassReg && ins.Op0Register != NativeRegister.RCX && ins.Op0Register != NativeRegister.RDX)
                        targetClassReg = ins.Op0Register;
                }
                else if (ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == NativeRegister.None
                    && ins.MemoryDisplacement64 == 0 && ins.MemorySize.GetSize() == 8
                    && (ins.MemoryBase == NativeRegister.RCX || ins.MemoryBase == savedObjReg))
                {
                    objKlassReg = ins.Op0Register;
                }
            }
        }
        if (call1Idx < 0 || objKlassReg == NativeRegister.None) return null;
        var isAssignableFromVa = body[call1Idx].NearBranchTarget;

        // 2. After Call #1: `test al, al; jne retObjVa` (or `je comFlagVa`).
        var idx = call1Idx + 1;
        if (idx + 1 >= body.Count || body[idx].Mnemonic != Mnemonic.Test
            || body[idx].Op0Register != NativeRegister.AL || body[idx].Op1Register != NativeRegister.AL)
            return null;
        idx++;
        if (body[idx].Mnemonic is not (Mnemonic.Jne or Mnemonic.Je)) return null;
        int comFlagIdx;
        if (body[idx].Mnemonic == Mnemonic.Jne)
            comFlagIdx = idx + 1;
        else if (!ipToIdx.TryGetValue(body[idx].NearBranchTarget, out comFlagIdx))
            return null;

        // 3. COM import flag check: `test byte ptr [objKlassReg + disp], imm8; je ret0Va`
        if (comFlagIdx + 1 >= body.Count || body[comFlagIdx].Mnemonic != Mnemonic.Test
            || body[comFlagIdx].Op0Kind != OpKind.Memory || body[comFlagIdx].MemoryBase != objKlassReg
            || body[comFlagIdx].MemoryIndex != NativeRegister.None || body[comFlagIdx].MemorySize.GetSize() != 1
            || !body[comFlagIdx].Op1Kind.IsImmediate() || body[comFlagIdx + 1].Mnemonic != Mnemonic.Je)
            return null;
        var importFlagsOffset = checked((long)body[comFlagIdx].MemoryDisplacement64);
        var importFlagsMask = checked((byte)body[comFlagIdx].GetImmediate(1));

        // 4. Interface flag check: `test byte ptr [targetClassReg + disp], imm8; jne interopVa`
        var typeFlagsIdx = comFlagIdx + 2;
        if (typeFlagsIdx + 1 >= body.Count || body[typeFlagsIdx].Mnemonic != Mnemonic.Test
            || body[typeFlagsIdx].Op0Kind != OpKind.Memory || body[typeFlagsIdx].MemoryBase != targetClassReg
            || body[typeFlagsIdx].MemoryIndex != NativeRegister.None || body[typeFlagsIdx].MemorySize.GetSize() != 1
            || !body[typeFlagsIdx].Op1Kind.IsImmediate() || body[typeFlagsIdx + 1].Mnemonic != Mnemonic.Jne)
            return null;
        var typeFlagsOffset = checked((long)body[typeFlagsIdx].MemoryDisplacement64);
        var interfaceFlagMask = checked((byte)body[typeFlagsIdx].GetImmediate(1));
        var interopVa = body[typeFlagsIdx + 1].NearBranchTarget;

        // 5. VAR / MVAR type check: `movzx eax, byte ptr [targetClassReg + disp]; cmp al, varCode; je interopVa; cmp al, mvarCode; jne objClassVa`
        var byvalIdx = typeFlagsIdx + 2;
        if (byvalIdx + 4 >= body.Count || body[byvalIdx].Mnemonic != Mnemonic.Movzx
            || body[byvalIdx].Op1Kind != OpKind.Memory || body[byvalIdx].MemoryBase != targetClassReg
            || body[byvalIdx].MemoryIndex != NativeRegister.None || body[byvalIdx].MemorySize.GetSize() != 1
            || body[byvalIdx + 1].Mnemonic != Mnemonic.Cmp || !body[byvalIdx + 1].Op1Kind.IsImmediate()
            || body[byvalIdx + 2].Mnemonic != Mnemonic.Je || body[byvalIdx + 2].NearBranchTarget != interopVa
            || body[byvalIdx + 3].Mnemonic != Mnemonic.Cmp || !body[byvalIdx + 3].Op1Kind.IsImmediate()
            || body[byvalIdx + 4].Mnemonic != Mnemonic.Jne)
            return null;
        var byvalTypeOffset = checked((long)body[byvalIdx].MemoryDisplacement64);
        var varTypeCode = checked((byte)body[byvalIdx + 1].GetImmediate(1));
        var mvarTypeCode = checked((byte)body[byvalIdx + 3].GetImmediate(1));
        var objClassVa = body[byvalIdx + 4].NearBranchTarget;

        // 6. InteropData -> Guid -> COM::QueryInterface:
        if (!ipToIdx.TryGetValue(interopVa, out var ioIdx) || ioIdx + 8 >= body.Count) return null;
        if (body[ioIdx].Mnemonic != Mnemonic.Mov || body[ioIdx].Op0Kind != OpKind.Register
            || body[ioIdx].Op1Kind != OpKind.Memory || body[ioIdx].MemoryBase != targetClassReg
            || body[ioIdx].MemoryIndex != NativeRegister.None || body[ioIdx].MemorySize.GetSize() != 8)
            return null;
        var interopReg = body[ioIdx].Op0Register;
        var interopDataOffset = checked((long)body[ioIdx].MemoryDisplacement64);
        if (body[ioIdx + 1].Mnemonic != Mnemonic.Test || body[ioIdx + 2].Mnemonic != Mnemonic.Je
            || body[ioIdx + 2].NearBranchTarget != objClassVa)
            return null;

        var guidLoadIdx = ioIdx + 3;
        if (body[guidLoadIdx].Mnemonic != Mnemonic.Mov || body[guidLoadIdx].Op0Kind != OpKind.Register
            || body[guidLoadIdx].Op1Kind != OpKind.Memory || body[guidLoadIdx].MemoryBase != interopReg
            || body[guidLoadIdx].MemoryIndex != NativeRegister.None || body[guidLoadIdx].MemorySize.GetSize() != 8)
            return null;
        var guidOffset = checked((long)body[guidLoadIdx].MemoryDisplacement64);
        if (body[guidLoadIdx + 1].Mnemonic != Mnemonic.Test || body[guidLoadIdx + 2].Mnemonic != Mnemonic.Je
            || body[guidLoadIdx + 2].NearBranchTarget != objClassVa)
            return null;

        ulong comQueryInterfaceVa = 0;
        for (var k = guidLoadIdx + 3; k < body.Count && k <= guidLoadIdx + 6; k++)
        {
            if (body[k].FlowControl == FlowControl.Call && body[k].Op0Kind == OpKind.NearBranch64)
            {
                comQueryInterfaceVa = body[k].NearBranchTarget;
                break;
            }
        }
        if (comQueryInterfaceVa == 0 || comQueryInterfaceVa == isAssignableFromVa) return null;

        // 7. Object-class fallback at `objClassVa`: `xor eax, eax; cmp targetClassReg, [rip+slot]; cmove rax, savedObjReg`
        if (!ipToIdx.TryGetValue(objClassVa, out var ocIdx) || ocIdx + 2 >= body.Count) return null;
        ulong objectClassSlotVa = 0;
        var sawCmove = false;
        for (var k = ocIdx; k < body.Count && k <= ocIdx + 5; k++)
        {
            var ins = body[k];
            if (ins.Mnemonic == Mnemonic.Cmp && ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8
                && (ins.Op0Kind == OpKind.Register && ins.Op0Register == targetClassReg
                    || ins.Op1Kind == OpKind.Register && ins.Op1Register == targetClassReg))
                objectClassSlotVa = ins.IPRelativeMemoryAddress;
            if (ins.Mnemonic == Mnemonic.Cmove && ins.Op1Kind == OpKind.Register && ins.Op1Register == savedObjReg)
                sawCmove = true;
        }
        if (objectClassSlotVa == 0 || !sawCmove) return null;

        return new InlinedIsInstSignature(
            isAssignableFromVa, comQueryInterfaceVa, objectClassSlotVa,
            importFlagsOffset, importFlagsMask, typeFlagsOffset, interfaceFlagMask,
            byvalTypeOffset, varTypeCode, mvarTypeCode, interopDataOffset, guidOffset);
    }

    private static bool TryRecoverOne(MethodAnalysisContext method, ISILControlFlowGraph cfg, InlinedIsInstSignature sig)
    {
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);

        foreach (var assignBlock in cfg.Blocks.ToList())
        {
            Instruction? assignCall = null;
            var assignIdx = -1;
            for (var i = 0; i < assignBlock.Instructions.Count; i++)
            {
                if (IsAssignableFromCall(assignBlock.Instructions[i], sig))
                {
                    assignCall = assignBlock.Instructions[i];
                    assignIdx = i;
                    break;
                }
            }
            if (assignCall == null || assignCall.Operands[1] is not LocalVariable assignResult)
                continue;

            // 1. Extract targetType and obj from `IsAssignableFrom(targetClass, obj->klass)`.
            IOperand arg0, arg1;
            if (assignCall.Operands[0] is MethodAnalysisContext)
            {
                arg0 = assignCall.Operands[2];
                arg1 = assignCall.Operands[3];
            }
            else if (assignCall.NativeArgumentRegisters is { } regs)
            {
                var rcxPos = regs.IndexOf("rcx");
                var rdxPos = regs.IndexOf("rdx");
                if (rcxPos < 0 || rdxPos < 0 || 2 + rcxPos >= assignCall.Operands.Count || 2 + rdxPos >= assignCall.Operands.Count)
                    continue;
                arg0 = assignCall.Operands[2 + rcxPos];
                arg1 = assignCall.Operands[2 + rdxPos];
            }
            else continue;

            var targetType = MetadataValueProof.ExactType(arg0, definitions, method);
            var arrayTarget = targetType == null ? ArrayElementClass(method, assignBlock, assignCall, arg0, definitions) : null;
            if (targetType == null ? arrayTarget == null
                : !(MetadataValueProof.IsClosedClassToken(targetType)
                    || method is OpenGenericSharedMethodAnalysisContext && MetadataValueProof.IsValidClassTokenInMethod(targetType, method))
                    || !KeyFunctionRecovery.IsInstTarget(targetType))
                continue;
            var targetLocal = arrayTarget?.Element;

            if (MetadataValueProof.Origin(arg1, definitions) is not LocalVariable objKlassLocal
                || !definitions.TryGetValue(objKlassLocal, out var objKlassLoad)
                || objKlassLoad is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable obj, Index: null, Scale: 0, Addend: 0, WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false }] }
                || !IsManagedReference(obj.Type))
                continue;

            // Locate assignTestBlock (either assignBlock itself or sole fallthrough successor after Call split).
            Block assignTestBlock;
            if (assignBlock.Successors.Count == 2 && assignBlock.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump })
            {
                if (!RangeIsPure(assignBlock, assignIdx + 1, assignBlock.Instructions.Count - 1)) continue;
                assignTestBlock = assignBlock;
            }
            else if (assignIdx == assignBlock.Instructions.Count - 1 && assignBlock.Successors is [var nextBlk]
                && nextBlk.Predecessors is [var np] && np == assignBlock
                && nextBlk.Successors.Count == 2 && nextBlk.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump }
                && RangeIsPure(nextBlk, 0, nextBlk.Instructions.Count - 1))
            {
                assignTestBlock = nextBlk;
            }
            else continue;

            if (!MatchZeroBranch(cfg, assignTestBlock, assignResult, definitions, 8, out var comFlagBlock, out var fastMatchBranch))
                continue;

            // 2. Match comFlagBlock: `(byte)[objKlass + ImportFlagsOffset] & ImportFlagsMask == 0`.
            if (comFlagBlock.Predecessors is not [var cfp] || cfp != assignTestBlock || comFlagBlock.Successors.Count != 2)
                continue;
            if (!MatchByteMaskBranch(method, cfg, comFlagBlock, objKlassLocal, null, sig.ImportFlagsOffset, sig.ImportFlagsMask,
                    definitions, out var comFailBranch, out var typeFlagsBlock))
                continue;

            // 3. Match typeFlagsBlock -> varTypeBlock -> mvarTypeBlock.
            if (typeFlagsBlock.Predecessors is not [var tfp] || tfp != comFlagBlock || typeFlagsBlock.Successors.Count != 2)
                continue;
            if (!MatchByteMaskBranch(method, cfg, typeFlagsBlock, targetLocal, targetType, sig.TypeFlagsOffset, sig.InterfaceFlagMask,
                    definitions, out var varTypeBlock, out var interopBlock))
                continue;

            if (varTypeBlock.Predecessors is not [var vtp] || vtp != typeFlagsBlock || varTypeBlock.Successors.Count != 2)
                continue;
            if (!MatchByteEqBranch(method, cfg, varTypeBlock, targetLocal, targetType, sig.ByvalTypeOffset, sig.VarTypeCode,
                    definitions, out var kindLocal, out var varEqTarget, out var mvarTypeBlock)
                || varEqTarget != interopBlock)
                continue;

            if (mvarTypeBlock.Predecessors is not [var mvtp] || mvtp != varTypeBlock || mvarTypeBlock.Successors.Count != 2)
                continue;
            if (!MatchLocalByteEqBranch(cfg, mvarTypeBlock, kindLocal, sig.MVarTypeCode,
                    definitions, out var mvarEqTarget, out var objClassBlock)
                || mvarEqTarget != interopBlock)
                continue;

            // 4. Match interopBlock -> guidBlock -> qiBlock (+ optional qiTestBlock).
            var expectedInteropPreds = new HashSet<Block> { typeFlagsBlock, varTypeBlock, mvarTypeBlock };
            if (interopBlock.Predecessors.Count != 3 || !expectedInteropPreds.SetEquals(interopBlock.Predecessors)
                || interopBlock.Successors.Count != 2 || interopBlock.Instructions.Any(i => i.OpCode == OpCode.Phi))
                continue;
            if (!MatchQwordNullLoadBranch(method, cfg, interopBlock, targetLocal, targetType, sig.InteropDataOffset,
                    definitions, out var interopLocal, out var interopNullTarget, out var guidBlock)
                || interopNullTarget != objClassBlock)
                continue;

            if (guidBlock.Predecessors is not [var gp] || gp != interopBlock || guidBlock.Successors.Count != 2)
                continue;
            if (!MatchQwordNullLoadBranch(method, cfg, guidBlock, interopLocal, null, sig.GuidOffset,
                    definitions, out var guidLocal, out var guidNullTarget, out var qiBlock)
                || guidNullTarget != objClassBlock)
                continue;

            if (qiBlock.Predecessors is not [var qp] || qp != guidBlock) continue;
            var qiCallIdx = -1;
            Instruction? qiCall = null;
            for (var i = 0; i < qiBlock.Instructions.Count; i++)
            {
                var ins = qiBlock.Instructions[i];
                if (ins.OpCode == OpCode.Call && ins.Operands.Count >= 4 && ins.Operands[1] is LocalVariable
                    && (ins.Operands[0] is Immediate qImm && qImm.UnsignedValue == sig.ComQueryInterfaceVa
                        || ins.Operands[0] is MethodAnalysisContext qm && qm.UnderlyingPointer == sig.ComQueryInterfaceVa))
                { qiCall = ins; qiCallIdx = i; break; }
            }
            if (qiCall == null || qiCall.Operands[1] is not LocalVariable qiRes) continue;
            if (!VerifyQiCallArgs(qiCall, obj, guidLocal, definitions)) continue;

            Block qiTestBlock;
            if (qiBlock.Successors.Count == 2 && qiBlock.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump }
                && RangeIsPure(qiBlock, qiCallIdx + 1, qiBlock.Instructions.Count - 1))
            {
                qiTestBlock = qiBlock;
            }
            else if (qiCallIdx == qiBlock.Instructions.Count - 1 && qiBlock.Successors is [var qNext]
                && qNext.Predecessors is [var qnp] && qnp == qiBlock
                && qNext.Successors.Count == 2 && qNext.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump }
                && RangeIsPure(qNext, 0, qNext.Instructions.Count - 1))
            {
                qiTestBlock = qNext;
            }
            else continue;

            if (!MatchZeroBranch(cfg, qiTestBlock, qiRes, definitions, 64, out var qiNullTarget, out var comMatchBranch)
                || qiNullTarget != objClassBlock)
                continue;

            // 5. Match objClassBlock + cmove diamond (Case A: castclass branch-on-null; Case B: isinst merge).
            var expectedObjPreds = new HashSet<Block> { mvarTypeBlock, interopBlock, guidBlock, qiTestBlock };
            if (objClassBlock.Predecessors.Count != 4 || !expectedObjPreds.SetEquals(objClassBlock.Predecessors)
                || objClassBlock.Successors.Count != 2 || objClassBlock.Instructions.Any(i => i.OpCode == OpCode.Phi))
                continue;
            if (!MatchObjectClassEqBranch(method, cfg, objClassBlock, targetLocal, targetType, sig.ObjectClassSlotVa,
                    definitions, out var cmoveTrueBranch, out var cmoveFalseBranch))
                continue;

            if (!ResolveTwoWayJoin(cfg, objClassBlock, cmoveTrueBranch, cmoveFalseBranch,
                    out var cmoveJoin, out var cmoveTruePass, out var cmoveFalsePass))
                continue;
            var cmoveTruePred = cmoveTruePass ?? objClassBlock;
            var cmoveFalsePred = cmoveFalsePass ?? objClassBlock;

            bool isCaseA;
            Block failExit;
            Block objMatchBranch;
            LocalVariable? cmoveVal = null;

            if (cmoveJoin.Predecessors.Count == 2
                && cmoveJoin.Predecessors.Contains(cmoveTruePred)
                && cmoveJoin.Predecessors.Contains(cmoveFalsePred)
                && cmoveJoin.Successors.Count == 2
                && cmoveJoin.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump }
                && MatchCmoveJoinCaseA(cfg, cmoveJoin, cmoveTruePred, cmoveFalsePred, obj, definitions,
                    out cmoveVal, out var cmoveZeroTarget, out objMatchBranch)
                && cmoveZeroTarget == comFailBranch)
            {
                isCaseA = true;
                failExit = comFailBranch;
            }
            else
            {
                // Case B: pure `isinst` merge (cmoveJoin reaches/is matchExit, comFailBranch also reaches matchExit).
                isCaseA = false;
                objMatchBranch = cmoveJoin;
                failExit = null!;
            }

            // 6. Converge match edges onto a single matchExit (allowing single-pred pure pass-throughs).
            if (!ResolveConvergence(cfg, fastMatchBranch, comMatchBranch, objMatchBranch, isCaseA ? null : comFailBranch,
                    out var matchExit, out var fastPass, out var comPass, out var objPass, out var failPass))
                continue;
            if (!isCaseA) failExit = matchExit;

            var region = new HashSet<Block>
            {
                comFlagBlock, typeFlagsBlock, varTypeBlock, mvarTypeBlock,
                interopBlock, guidBlock, qiBlock, objClassBlock,
            };
            if (assignTestBlock != assignBlock) region.Add(assignTestBlock);
            if (qiTestBlock != qiBlock) region.Add(qiTestBlock);
            if (cmoveTruePass != null) region.Add(cmoveTruePass);
            if (cmoveFalsePass != null) region.Add(cmoveFalsePass);
            if (isCaseA) region.Add(cmoveJoin);
            if (fastPass != null) region.Add(fastPass);
            if (comPass != null) region.Add(comPass);
            if (objPass != null) region.Add(objPass);
            if (failPass != null) region.Add(failPass);

            if (region.Contains(cfg.EntryBlock) || region.Contains(cfg.ExitBlock)
                || region.Contains(assignBlock) || region.Contains(matchExit) || region.Contains(failExit))
                continue;

            // Every predecessor of every block in `region` must lie in `region ∪ {assignBlock}`.
            if (region.Any(b => b.Predecessors.Any(p => !region.Contains(p) && p != assignBlock)))
                continue;

            // Verify matchExit Phis and failExit Phis + no escaping internal locals.
            var regionPredsOfMatch = matchExit.Predecessors.Where(p => region.Contains(p) || p == assignBlock).ToList();
            if (regionPredsOfMatch.Count == 0) continue;

            var resultPhis = new HashSet<Instruction>();
            if (!ValidateExitPhis(matchExit, region, assignBlock, obj, cmoveVal, isCaseA,
                    fastPass ?? assignTestBlock, comPass ?? qiTestBlock,
                    isCaseA ? (objPass ?? cmoveJoin) : (cmoveTruePass ?? objClassBlock),
                    definitions, resultPhis))
                continue;

            if (isCaseA)
            {
                var failRegionPreds = failExit.Predecessors.Where(p => region.Contains(p)).ToList();
                if (failRegionPreds.Count == 0) continue;
                var failPhisOk = true;
                foreach (var phi in failExit.Instructions.Where(i => i.OpCode == OpCode.Phi))
                {
                    IOperand? common = null;
                    foreach (var p in failRegionPreds)
                    {
                        var pIdx = failExit.Predecessors.IndexOf(p);
                        if (pIdx < 0 || 1 + pIdx >= phi.Operands.Count) { failPhisOk = false; break; }
                        var v = phi.Operands[1 + pIdx];
                        if (common == null) common = v;
                        else if (!MetadataValueProof.SameValue(common, v, definitions)) { failPhisOk = false; break; }
                    }
                    if (!failPhisOk) break;
                }
                if (!failPhisOk) continue;
            }

            // Ensure no local defined inside `region` (or `assignResult`) escapes outside `region` except via exit Phis.
            var internalDefs = new HashSet<LocalVariable>(region.SelectMany(b => b.Instructions)
                .Select(i => i.Destination).OfType<LocalVariable>()) { assignResult };
            var escaped = false;
            foreach (var b in cfg.Blocks)
            {
                if (region.Contains(b)) continue;
                foreach (var ins in b.Instructions)
                {
                    if (ReferenceEquals(ins, assignCall)) continue;
                    if ((b == matchExit || b == failExit) && ins.OpCode == OpCode.Phi)
                    {
                        for (var p = 0; p < b.Predecessors.Count; p++)
                            if (!region.Contains(b.Predecessors[p]) && b.Predecessors[p] != assignBlock
                                && 1 + p < ins.Operands.Count
                                && ins.Operands[1 + p] is LocalVariable l && internalDefs.Contains(l))
                            { escaped = true; break; }
                        if (escaped) break;
                        continue;
                    }
                    if (b == assignBlock && assignBlock.Instructions.IndexOf(ins) >= assignIdx) continue;
                    if (DeadCodeEliminator.UsedLocals(ins).Any(internalDefs.Contains))
                    { escaped = true; break; }
                }
                if (escaped) break;
            }
            if (escaped) continue;

            if (arrayTarget != null && !ArrayClassUsesAreContained(cfg, arrayTarget, assignBlock, assignCall, objKlassLoad, region))
                continue;

            // 7. Rewrite CFG cleanly!
            var objProvenNonNull = CastClassRecovery.IsDominatedByNonNullCheck(cfg, definitions, obj, assignBlock)
                || assignBlock.Instructions.Take(assignIdx).Any(i => i.OpCode == OpCode.NullCheck
                    && i.Operands.Count >= 1 && MetadataValueProof.SameValue(i.Operands[0], obj, definitions));

            var isInstResult = new LocalVariable("isinst",
                new Register(null, "inlined_isinst_" + assignCall.Index),
                targetType == null ? method.AppContext.SystemTypes.SystemObjectType : KeyFunctionRecovery.IsInstResultType(targetType, method.AppContext));
            method.Locals.Add(isInstResult);

            // Truncate assignBlock from assignIdx onwards.
            assignBlock.Instructions.RemoveRange(assignIdx, assignBlock.Instructions.Count - assignIdx);
            if (!objProvenNonNull)
                assignBlock.Instructions.Add(new Instruction(assignCall.Index, OpCode.NullCheck, obj));
            if (arrayTarget == null)
                assignBlock.Instructions.Add(new Instruction(assignCall.Index, OpCode.IsInst, isInstResult, targetType!, obj));
            else
            {
                // The native target is this array's actual element class. A
                // covariant array can have a narrower runtime element type.
                arrayTarget.HeaderRead.OpCode = OpCode.GetType;
                arrayTarget.HeaderRead.SetOperands(arrayTarget.HeaderRead.Destination!, arrayTarget.Array);
                arrayTarget.ElementRead.OpCode = OpCode.GetElementType;
                arrayTarget.ElementRead.SetOperands(arrayTarget.ElementRead.Destination!, arrayTarget.HeaderRead.Destination!);
                foreach (var instruction in arrayTarget.Chain)
                    ((LocalVariable)instruction.Destination!).Type = method.AppContext.SystemTypes.SystemTypeType;
                assignBlock.Instructions.Add(new Instruction(assignCall.Index, OpCode.DynamicIsInst, isInstResult, arrayTarget.Element, obj));
            }

            if (isCaseA)
            {
                var isNullFlag = new LocalVariable("isinstNull",
                    new Register(null, "inlined_isinst_null_" + assignCall.Index),
                    method.AppContext.SystemTypes.SystemBooleanType);
                method.Locals.Add(isNullFlag);
                assignBlock.Instructions.Add(new Instruction(assignCall.Index, OpCode.CheckEqual, isNullFlag, isInstResult, new Immediate(0)));
                assignBlock.Instructions.Add(new Instruction(assignCall.Index, OpCode.ConditionalJump, failExit, isNullFlag));

                assignBlock.Successors.Clear();
                assignBlock.Successors.Add(matchExit);
                assignBlock.Successors.Add(failExit);
            }
            else
            {
                assignBlock.Instructions.Add(new Instruction(assignCall.Index, OpCode.Jump, matchExit));
                assignBlock.Successors.Clear();
                assignBlock.Successors.Add(matchExit);
            }

            CollapseExitPreds(matchExit, region, assignBlock, resultPhis, isInstResult);
            if (isCaseA)
                CollapseExitPreds(failExit, region, assignBlock, [], isInstResult);

            foreach (var removed in region)
            {
                foreach (var s in removed.Successors) s.Predecessors.Remove(removed);
                foreach (var p in removed.Predecessors) p.Successors.Remove(removed);
                removed.Successors.Clear();
                removed.Predecessors.Clear();
                cfg.Blocks.Remove(removed);
            }

            assignBlock.CalculateBlockType();
            matchExit.CalculateBlockType();
            if (isCaseA) failExit.CalculateBlockType();

            // Clean up now-dead `[obj+0]` header load so CastClassRecovery.TryMatchIsInstCast accepts the block!
            DeadCodeEliminator.Run(method);
            if (!cfg.Instructions.Any(i => !ReferenceEquals(i, objKlassLoad) && DeadCodeEliminator.UsedLocals(i).Contains(objKlassLocal)))
            {
                objKlassLoad.OpCode = OpCode.Nop;
                objKlassLoad.SetOperands();
            }
            return true;
        }
        return false;
    }

    private sealed record ArrayClassTarget(LocalVariable Array, LocalVariable Element, Instruction HeaderRead,
        Instruction ElementRead, List<Instruction> Chain);

    private static ArrayClassTarget? ArrayElementClass(MethodAnalysisContext method, Block block, Instruction call, IOperand target,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var app = method.AppContext;
        if (app.MetadataVersion is < 24 or > 31 || app.UnityVersion.Major is < 2019 or > 2022) return null;
        var chain = new List<Instruction>(); var seen = new HashSet<LocalVariable>();
        Instruction? Follow(IOperand operand, Instruction use)
        {
            var before = block.Instructions.IndexOf(use);
            while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition))
            {
                var index = block.Instructions.IndexOf(definition);
                if (index < 0 || index >= before) return null;
                before = index; chain.Add(definition);
                if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) operand = source;
                else return definition;
            }
            return null;
        }
        var element = Follow(target, call);
        if (element is not { OpCode: OpCode.Move, Operands: [LocalVariable elementLocal,
                MemoryOperand { Base: LocalVariable klass, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false } memory] }
            || memory.Addend != 8L * app.Binary.PointerSizeBytes) return null;
        var header = Follow(klass, element);
        if (header is not { OpCode: OpCode.Move, Operands: [LocalVariable,
                MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType.IsValueType: false } } array,
                    Index: null, Scale: 0, Addend: 0, WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false }] }
            || block.Instructions.IndexOf(header) >= block.Instructions.IndexOf(element)) return null;
        // Changing a native pointer local into Type cannot expose addressed or
        // externally observed pointer storage.
        if (method.ControlFlowGraph!.Instructions.SelectMany(instruction => instruction.Operands).OfType<AddressOf>()
            .Any(address => address.Target is LocalVariable local && seen.Contains(local))) return null;
        return new(array, elementLocal, header, element, chain);
    }

    private static bool ArrayClassUsesAreContained(ISILControlFlowGraph cfg, ArrayClassTarget target, Block assignBlock,
        Instruction call, Instruction objectHeader, HashSet<Block> region)
    {
        var chain = new HashSet<Instruction>(target.Chain);
        var pointers = new HashSet<LocalVariable>(target.Chain.Select(instruction => (LocalVariable)instruction.Destination!));
        foreach (var block in cfg.Blocks)
        foreach (var instruction in block.Instructions)
            if (!chain.Contains(instruction) && !ReferenceEquals(instruction, call) && !region.Contains(block)
                && DeadCodeEliminator.UsedLocals(instruction).Any(pointers.Contains)) return false;
        // Keep the original null-array/null-object fault order. A side effect
        // between the native header reads and the call would prevent moving
        // the object's null check to the replacement query.
        var from = System.Math.Min(assignBlock.Instructions.IndexOf(target.HeaderRead), assignBlock.Instructions.IndexOf(objectHeader));
        var until = assignBlock.Instructions.IndexOf(call);
        if (from < 0) return false;
        for (var index = from; index < until; index++)
        {
            var instruction = assignBlock.Instructions[index];
            if (chain.Contains(instruction) || ReferenceEquals(instruction, objectHeader) || instruction.OpCode == OpCode.Nop
                || instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or StringLiteral] }) continue;
            return false;
        }
        return true;
    }

    private static void CollapseExitPreds(Block exit, HashSet<Block> region, Block newPred,
        HashSet<Instruction> resultPhis, LocalVariable isInstResult)
    {
        var indicesToCollapse = new List<int>();
        for (var i = 0; i < exit.Predecessors.Count; i++)
            if (region.Contains(exit.Predecessors[i]) || exit.Predecessors[i] == newPred)
                indicesToCollapse.Add(i);

        if (indicesToCollapse.Count == 0)
        {
            exit.Predecessors.Add(newPred);
            return;
        }

        var keepSlot = indicesToCollapse[0];
        exit.Predecessors[keepSlot] = newPred;
        foreach (var phi in exit.Instructions.Where(i => i.OpCode == OpCode.Phi).ToList())
        {
            if (resultPhis.Contains(phi) && 1 + keepSlot < phi.Operands.Count)
                phi.SetOperand(1 + keepSlot, isInstResult);
            for (var k = indicesToCollapse.Count - 1; k >= 1; k--)
            {
                var rem = indicesToCollapse[k];
                if (1 + rem < phi.Operands.Count)
                    phi.RemoveOperandAt(1 + rem);
            }
            if (phi.Operands.Count == 2)
            {
                phi.OpCode = OpCode.Move;
                phi.SetOperands(phi.Operands[0], phi.Operands[1]);
            }
        }
        for (var k = indicesToCollapse.Count - 1; k >= 1; k--)
            exit.Predecessors.RemoveAt(indicesToCollapse[k]);
    }

    private static bool ValidateExitPhis(Block exit, HashSet<Block> region, Block assignBlock,
        LocalVariable obj, LocalVariable? cmoveVal, bool isCaseA,
        Block fastPred, Block comPred, Block objPred,
        Dictionary<LocalVariable, Instruction> definitions, HashSet<Instruction> resultPhis)
    {
        foreach (var phi in exit.Instructions.Where(i => i.OpCode == OpCode.Phi))
        {
            if (phi.Operands.Count != exit.Predecessors.Count + 1 || phi.Destination is not LocalVariable)
                return false;
            var regEdges = new List<(Block Pred, IOperand Val)>();
            for (var p = 0; p < exit.Predecessors.Count; p++)
            {
                var pred = exit.Predecessors[p];
                if (region.Contains(pred) || pred == assignBlock)
                    regEdges.Add((pred, phi.Operands[1 + p]));
            }
            if (regEdges.Count == 0) continue;

            // Check if all region edges supply the same invariant external value.
            var firstVal = regEdges[0].Val;
            if (regEdges.All(e => MetadataValueProof.SameValue(e.Val, firstVal, definitions)))
                continue;

            // Otherwise check if this is a result Phi selecting `obj` on match edges (and `0` on fail edges in Case B).
            var isRes = true;
            foreach (var (pred, val) in regEdges)
            {
                var isMatch = pred == fastPred || pred == comPred || pred == objPred;
                if (isMatch)
                {
                    if (!MetadataValueProof.SameValue(val, obj, definitions)
                        && !(cmoveVal != null && MetadataValueProof.SameValue(val, cmoveVal, definitions)))
                    { isRes = false; break; }
                }
                else
                {
                    if (isCaseA || !IsZeroOperand(val, definitions))
                    { isRes = false; break; }
                }
            }
            if (!isRes) return false;
            resultPhis.Add(phi);
        }
        return true;
    }

    private static bool ResolveConvergence(ISILControlFlowGraph cfg, Block fastBranch, Block comBranch, Block objBranch, Block? failBranch,
        out Block matchExit, out Block? fastPass, out Block? comPass, out Block? objPass, out Block? failPass)
    {
        matchExit = null!; fastPass = null; comPass = null; objPass = null; failPass = null;
        var candidates = new List<Block> { fastBranch, comBranch, objBranch };
        if (failBranch != null) candidates.Add(failBranch);

        var targets = new HashSet<Block>();
        foreach (var b in candidates)
        {
            targets.Add(b);
            if (b.Successors is [var s] && s != cfg.ExitBlock) targets.Add(s);
        }

        foreach (var m in targets)
        {
            if (m == cfg.EntryBlock || m == cfg.ExitBlock) continue;
            if (!StepTo(fastBranch, m, out var fp)) continue;
            if (!StepTo(comBranch, m, out var cp)) continue;
            if (!StepTo(objBranch, m, out var op)) continue;
            Block? failP = null;
            if (failBranch != null && !StepTo(failBranch, m, out failP)) continue;
            matchExit = m; fastPass = fp; comPass = cp; objPass = op; failPass = failP;
            return true;
        }
        return false;

        static bool StepTo(Block branch, Block merge, out Block? pass)
        {
            pass = null;
            if (branch == merge) return true;
            if (branch.Predecessors.Count == 1 && branch.Successors is [var s] && s == merge && IsPurePassThrough(branch))
            { pass = branch; return true; }
            return false;
        }
    }

    private static bool ResolveTwoWayJoin(ISILControlFlowGraph cfg, Block head, Block a, Block b,
        out Block join, out Block? aPass, out Block? bPass)
    {
        join = null!; aPass = null; bPass = null;
        if (a == b) return false;
        if (a.Successors is [var sa] && b.Successors is [var sb] && sa == sb
            && a.Predecessors is [var pa] && pa == head && IsPurePassThrough(a)
            && b.Predecessors is [var pb] && pb == head && IsPurePassThrough(b))
        { join = sa; aPass = a; bPass = b; return true; }
        if (a.Successors is [var sa2] && sa2 == b && a.Predecessors is [var pa2] && pa2 == head && IsPurePassThrough(a))
        { join = b; aPass = a; return true; }
        if (b.Successors is [var sb2] && sb2 == a && b.Predecessors is [var pb2] && pb2 == head && IsPurePassThrough(b))
        { join = a; bPass = b; return true; }
        return false;
    }

    private static bool MatchCmoveJoinCaseA(ISILControlFlowGraph cfg, Block cmoveJoin, Block truePred, Block falsePred,
        LocalVariable obj, Dictionary<LocalVariable, Instruction> definitions,
        out LocalVariable cmoveVal, out Block zeroTarget, out Block nonZeroTarget)
    {
        cmoveVal = null!; zeroTarget = null!; nonZeroTarget = null!;
        var trueIdx = cmoveJoin.Predecessors.IndexOf(truePred);
        var falseIdx = cmoveJoin.Predecessors.IndexOf(falsePred);
        if (trueIdx < 0 || falseIdx < 0) return false;

        LocalVariable? foundPhi = null;
        foreach (var ins in cmoveJoin.Instructions)
        {
            if (ins.OpCode == OpCode.Phi)
            {
                if (ins.Operands.Count != 3 || ins.Destination is not LocalVariable dst) return false;
                var tv = ins.Operands[1 + trueIdx];
                var fv = ins.Operands[1 + falseIdx];
                if (foundPhi == null && MetadataValueProof.SameValue(tv, obj, definitions) && IsZeroOperand(fv, definitions))
                    foundPhi = dst;
                else if (!MetadataValueProof.SameValue(tv, fv, definitions))
                    return false;
            }
            else if (ins.OpCode is not (OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual
                or OpCode.CheckNotEqual or OpCode.IntegerTestFlag or OpCode.IntegerCompareFlag)
                && ins is not { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or StringLiteral] })
                return false;
        }
        if (foundPhi == null) return false;
        if (!MatchZeroBranch(cfg, cmoveJoin, foundPhi, definitions, 64, out zeroTarget, out nonZeroTarget))
            return false;
        cmoveVal = foundPhi;
        return true;
    }

    private static bool MatchZeroBranch(ISILControlFlowGraph cfg, Block block, LocalVariable tested,
        Dictionary<LocalVariable, Instruction> definitions, int widthBits, out Block zeroBranch, out Block nonZeroBranch)
    {
        zeroBranch = null!; nonZeroBranch = null!;
        if (block.Successors.Count != 2 || block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump)
            return false;
        var target = JumpTarget(cfg, jump);
        if (target == null || !block.Successors.Contains(target)) return false;
        var other = block.Successors.Single(s => s != target);
        if (ZeroPredicate(jump.Operands[1], tested, definitions, widthBits, new HashSet<LocalVariable>()) is not { } isZero)
            return false;
        zeroBranch = isZero ? target : other;
        nonZeroBranch = isZero ? other : target;
        return true;
    }

    private static bool? ZeroPredicate(IOperand op, LocalVariable tested, Dictionary<LocalVariable, Instruction> defs, int widthBits, HashSet<LocalVariable> seen)
    {
        if (op is not LocalVariable l || !seen.Add(l) || !defs.TryGetValue(l, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ZeroPredicate(src, tested, defs, widthBits, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ZeroPredicate(inner, tested, defs, widthBits, seen) is { } inv) return !inv;
        if (def is { OpCode: OpCode.IntegerTestFlag, Operands: [_, var a, var b, Immediate w, Immediate { Value: (int)IntegerFlag.Zero }] }
            && w.Value == widthBits && MetadataValueProof.SameValue(a, tested, defs) && MetadataValueProof.SameValue(b, tested, defs))
            return true;
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var a2, var b2, Immediate w2, Immediate { Value: (int)IntegerFlag.Zero }] }
            && w2.Value == widthBits
            && (MetadataValueProof.SameValue(a2, tested, defs) && IsZeroOperand(b2, defs)
                || MetadataValueProof.SameValue(b2, tested, defs) && IsZeroOperand(a2, defs)))
            return true;
        if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a3, var b3] }
            && (MetadataValueProof.SameValue(a3, tested, defs) && IsZeroOperand(b3, defs)
                || MetadataValueProof.SameValue(b3, tested, defs) && IsZeroOperand(a3, defs)))
            return def.OpCode == OpCode.CheckEqual;
        return null;
    }

    private static bool MatchByteMaskBranch(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block, LocalVariable? baseLocal, TypeAnalysisContext? baseType,
        long offset, byte mask, Dictionary<LocalVariable, Instruction> defs, out Block zeroBranch, out Block nonZeroBranch)
    {
        zeroBranch = null!; nonZeroBranch = null!;
        if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump) return false;
        var target = JumpTarget(cfg, jump);
        if (target == null || !block.Successors.Contains(target)) return false;
        var other = block.Successors.Single(s => s != target);
        if (!BlockIsPureExceptLoadsFrom(method, block, baseLocal, baseType, offset, 8, defs)) return false;

        if (ByteMaskPredicate(method, jump.Operands[1], baseLocal, baseType, offset, mask, defs, new HashSet<LocalVariable>()) is not { } isZero)
            return false;
        zeroBranch = isZero ? target : other;
        nonZeroBranch = isZero ? other : target;
        return true;
    }

    private static bool? ByteMaskPredicate(MethodAnalysisContext method, IOperand op, LocalVariable? baseLocal, TypeAnalysisContext? baseType, long offset, byte mask,
        Dictionary<LocalVariable, Instruction> defs, HashSet<LocalVariable> seen)
    {
        if (op is not LocalVariable l || !seen.Add(l) || !defs.TryGetValue(l, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ByteMaskPredicate(method, src, baseLocal, baseType, offset, mask, defs, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ByteMaskPredicate(method, inner, baseLocal, baseType, offset, mask, defs, seen) is { } inv) return !inv;
        if (def is { OpCode: OpCode.IntegerTestFlag, Operands: [_, var a, var b, Immediate { Value: 8 }, Immediate { Value: (int)IntegerFlag.Zero }] })
        {
            if (IsMatchingLoad(method, a, baseLocal, baseType, offset, 8, defs) && b is Immediate mb && (mb.Value & 0xFF) == mask) return true;
            if (IsMatchingLoad(method, b, baseLocal, baseType, offset, 8, defs) && a is Immediate ma && (ma.Value & 0xFF) == mask) return true;
        }
        return null;
    }

    private static bool MatchByteEqBranch(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block, LocalVariable? baseLocal, TypeAnalysisContext? baseType, long offset, byte expected,
        Dictionary<LocalVariable, Instruction> defs, out LocalVariable loadedLocal, out Block eqBranch, out Block neqBranch)
    {
        loadedLocal = null!; eqBranch = null!; neqBranch = null!;
        if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump) return false;
        var target = JumpTarget(cfg, jump);
        if (target == null || !block.Successors.Contains(target)) return false;
        var other = block.Successors.Single(s => s != target);
        if (!BlockIsPureExceptLoadsFrom(method, block, baseLocal, baseType, offset, 8, defs)) return false;

        foreach (var ins in block.Instructions)
        {
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable dst, var src] } && IsMatchingLoad(method, src, baseLocal, baseType, offset, 8, defs))
            { loadedLocal = dst; break; }
            if (ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable dst2, _, var src2, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }
                && IsMatchingLoad(method, src2, baseLocal, baseType, offset, 8, defs))
            { loadedLocal = dst2; break; }
        }
        if (loadedLocal == null) return false;
        if (ByteEqPredicate(jump.Operands[1], loadedLocal, expected, defs, new HashSet<LocalVariable>()) is not { } isEq) return false;
        eqBranch = isEq ? target : other;
        neqBranch = isEq ? other : target;
        return true;
    }

    private static bool MatchLocalByteEqBranch(ISILControlFlowGraph cfg, Block block, LocalVariable tested, byte expected,
        Dictionary<LocalVariable, Instruction> defs, out Block eqBranch, out Block neqBranch)
    {
        eqBranch = null!; neqBranch = null!;
        if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump) return false;
        var target = JumpTarget(cfg, jump);
        if (target == null || !block.Successors.Contains(target)) return false;
        var other = block.Successors.Single(s => s != target);
        if (!RangeIsPure(block, 0, block.Instructions.Count - 1)) return false;
        if (ByteEqPredicate(jump.Operands[1], tested, expected, defs, new HashSet<LocalVariable>()) is not { } isEq) return false;
        eqBranch = isEq ? target : other;
        neqBranch = isEq ? other : target;
        return true;
    }

    private static bool? ByteEqPredicate(IOperand op, LocalVariable tested, byte expected, Dictionary<LocalVariable, Instruction> defs, HashSet<LocalVariable> seen)
    {
        if (op is not LocalVariable l || !seen.Add(l) || !defs.TryGetValue(l, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ByteEqPredicate(src, tested, expected, defs, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ByteEqPredicate(inner, tested, expected, defs, seen) is { } inv) return !inv;
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var a, var b, Immediate { Value: 8 }, Immediate { Value: (int)IntegerFlag.Zero }] })
        {
            if (SameLowByte(a, tested, defs) && b is Immediate ib && (ib.Value & 0xFF) == expected) return true;
            if (SameLowByte(b, tested, defs) && a is Immediate ia && (ia.Value & 0xFF) == expected) return true;
        }
        return null;
    }

    private static bool SameLowByte(IOperand op, LocalVariable tested, Dictionary<LocalVariable, Instruction> defs)
    {
        if (MetadataValueProof.SameValue(op, tested, defs)) return true;
        if (op is LocalVariable l && defs.TryGetValue(l, out var def))
        {
            if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, var src, Immediate { Value: 8 or 32 }, Immediate { Value: 0 }, _] })
                return SameLowByte(src, tested, defs);
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var src2, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                return SameLowByte(src2, tested, defs);
        }
        return false;
    }

    private static bool MatchQwordNullLoadBranch(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block, LocalVariable? baseLocal, TypeAnalysisContext? baseType,
        long offset, Dictionary<LocalVariable, Instruction> defs, out LocalVariable loadedLocal, out Block nullBranch, out Block nonNullBranch)
    {
        loadedLocal = null!; nullBranch = null!; nonNullBranch = null!;
        if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump) return false;
        if (!BlockIsPureExceptLoadsFrom(method, block, baseLocal, baseType, offset, 64, defs)) return false;
        foreach (var ins in block.Instructions)
        {
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable dst, var src] } && IsMatchingLoad(method, src, baseLocal, baseType, offset, 64, defs))
            { loadedLocal = dst; break; }
        }
        if (loadedLocal == null) return false;
        return MatchZeroBranch(cfg, block, loadedLocal, defs, 64, out nullBranch, out nonNullBranch);
    }

    private static bool MatchObjectClassEqBranch(MethodAnalysisContext method, ISILControlFlowGraph cfg, Block block, LocalVariable? targetLocal, TypeAnalysisContext? targetType, ulong objectClassSlotVa,
        Dictionary<LocalVariable, Instruction> defs, out Block eqBranch, out Block neqBranch)
    {
        eqBranch = null!; neqBranch = null!;
        if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump) return false;
        var target = JumpTarget(cfg, jump);
        if (target == null || !block.Successors.Contains(target)) return false;
        var other = block.Successors.Single(s => s != target);
        // Verify all instructions in block are pure or the [objectClassSlotVa] load.
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or StringLiteral or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] }) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } m] }
                && unchecked((ulong)m.Addend) == objectClassSlotVa) continue;
            return false;
        }
        if (ObjClassEqPred(method, jump.Operands[1], targetLocal, targetType, objectClassSlotVa, defs, new HashSet<LocalVariable>()) is not { } isEq)
            return false;
        eqBranch = isEq ? target : other;
        neqBranch = isEq ? other : target;
        return true;

        static bool? ObjClassEqPred(MethodAnalysisContext method, IOperand op, LocalVariable? local, TypeAnalysisContext? t, ulong slotVa, Dictionary<LocalVariable, Instruction> d, HashSet<LocalVariable> s)
        {
            if (op is not LocalVariable l || !s.Add(l) || !d.TryGetValue(l, out var def)) return null;
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ObjClassEqPred(method, src, local, t, slotVa, d, s);
            if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ObjClassEqPred(method, inner, local, t, slotVa, d, s) is { } inv) return !inv;
            if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var a, var b, Immediate { Value: 64 }, Immediate { Value: (int)IntegerFlag.Zero }] })
            {
                if (IsTargetClass(method, a, local, t, d) && IsSlotLoad(b, slotVa, d)) return true;
                if (IsTargetClass(method, b, local, t, d) && IsSlotLoad(a, slotVa, d)) return true;
            }
            if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a2, var b2] })
            {
                var eq = def.OpCode == OpCode.CheckEqual;
                if (IsTargetClass(method, a2, local, t, d) && IsSlotLoad(b2, slotVa, d)) return eq;
                if (IsTargetClass(method, b2, local, t, d) && IsSlotLoad(a2, slotVa, d)) return eq;
            }
            return null;
        }

        static bool IsTargetClass(MethodAnalysisContext method, IOperand op, LocalVariable? local, TypeAnalysisContext? t, Dictionary<LocalVariable, Instruction> d) =>
            local != null ? MetadataValueProof.SameValue(op, local, d)
                : t != null && MetadataValueProof.ExactType(op, d, method) is { } et && NativeMethodInfoDispatchRecovery.SameType(et, t);

        static bool IsSlotLoad(IOperand op, ulong slotVa, Dictionary<LocalVariable, Instruction> d)
        {
            var seen = new HashSet<LocalVariable>();
            while (op is LocalVariable l && seen.Add(l) && d.TryGetValue(l, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var src] })
                op = src;
            return op is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } m
                && unchecked((ulong)m.Addend) == slotVa;
        }
    }

    private static bool VerifyQiCallArgs(Instruction qiCall, LocalVariable obj, LocalVariable guid, Dictionary<LocalVariable, Instruction> defs)
    {
        IOperand arg0, arg1;
        if (qiCall.Operands[0] is MethodAnalysisContext)
        {
            arg0 = qiCall.Operands[2];
            arg1 = qiCall.Operands[3];
        }
        else if (qiCall.NativeArgumentRegisters is { } regs)
        {
            var rcxPos = regs.IndexOf("rcx");
            var rdxPos = regs.IndexOf("rdx");
            if (rcxPos < 0 || rdxPos < 0 || 2 + rcxPos >= qiCall.Operands.Count || 2 + rdxPos >= qiCall.Operands.Count)
                return false;
            arg0 = qiCall.Operands[2 + rcxPos];
            arg1 = qiCall.Operands[2 + rdxPos];
        }
        else return false;
        return MetadataValueProof.SameValue(arg0, obj, defs) && MetadataValueProof.SameValue(arg1, guid, defs);
    }

    private static bool IsMatchingLoad(MethodAnalysisContext method, IOperand op, LocalVariable? baseLocal, TypeAnalysisContext? baseType, long offset, int widthBits,
        Dictionary<LocalVariable, Instruction> defs)
    {
        var seen = new HashSet<LocalVariable>();
        while (op is LocalVariable l && seen.Add(l) && defs.TryGetValue(l, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { op = src; continue; }
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var src2, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }) { op = src2; continue; }
            break;
        }
        if (op is not MemoryOperand { Base: { } b, Index: null, Scale: 0, IsFloatingPoint: false, IsLocalStorage: false } m
            || m.Addend != offset || m.WidthBits != widthBits)
            return false;
        if (baseLocal != null) return MetadataValueProof.SameValue(b, baseLocal, defs);
        if (baseType != null) return MetadataValueProof.ExactType(b, defs, method) is { } et && NativeMethodInfoDispatchRecovery.SameType(et, baseType);
        return false;
    }

    private static bool BlockIsPureExceptLoadsFrom(MethodAnalysisContext method, Block block, LocalVariable? baseLocal, TypeAnalysisContext? baseType,
        long offset, int widthBits, Dictionary<LocalVariable, Instruction> defs)
    {
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.ConditionalJump or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or StringLiteral or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] }) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, var src] }
                && IsMatchingLoad(method, src, baseLocal, baseType, offset, widthBits, defs)) continue;
            if (ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable, _, var src2, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }
                && IsMatchingLoad(method, src2, baseLocal, baseType, offset, widthBits, defs)) continue;
            return false;
        }
        return true;
    }

    private static bool RangeIsPure(Block block, int startIdx, int endExclusive)
    {
        for (var i = startIdx; i < endExclusive; i++)
        {
            var ins = block.Instructions[i];
            if (ins.OpCode is OpCode.Nop or OpCode.Not or OpCode.CheckEqual or OpCode.CheckNotEqual
                or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or StringLiteral or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] }) continue;
            return false;
        }
        return true;
    }

    private static bool IsPurePassThrough(Block block) => block.Instructions.All(ins =>
        ins.OpCode is OpCode.Nop or OpCode.Jump
        || ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or StringLiteral] });

    private static bool IsZeroOperand(IOperand op, Dictionary<LocalVariable, Instruction> defs)
    {
        op = MetadataValueProof.Origin(op, defs);
        return op is Immediate { Value: 0 }
            || op is LocalVariable l && defs.TryGetValue(l, out var d)
                && d is { OpCode: OpCode.IntegerInsert, Operands: [_, _, Immediate { Value: 0 }, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] };
    }

    private static Block? JumpTarget(ISILControlFlowGraph cfg, Instruction jump) => jump.Operands[0] switch
    {
        Block b => b,
        Instruction ins => cfg.FindBlockByInstruction(ins),
        _ => null,
    };

    private static bool IsManagedReference(TypeAnalysisContext? type) => type is { IsValueType: false }
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);
}
