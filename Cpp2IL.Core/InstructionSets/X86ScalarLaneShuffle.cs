using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Recovers register-to-register scalar-lane shuffles (`shufps dst, src, imm8`,
// `movshdup dst, src`, `movhlps dst, src`) when every surviving consumer of
// `dst` only observes its low 32-bit float lane (lane 0).
internal static class X86ScalarLaneShuffle
{
    internal static Dictionary<int, List<ISIL.Instruction>> Find(
        IReadOnlyList<Instruction> body,
        MethodAnalysisContext context,
        ISet<int> packedSinglePairs,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches = null,
        ISet<int>? nonReturningCalls = null,
        IReadOnlyDictionary<int, MethodAnalysisContext>? icallSites = null)
    {
        var result = new Dictionary<int, List<ISIL.Instruction>>();
        if (body.Count == 0 || body.Count > 32768) return result;
        if (!body.Any(IsCandidate)) return result;

        var byIp = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++) byIp[body[i].IP] = i;
        var isWin64 = context.AppContext.Binary is PE { is32Bit: false };
        var pe = context.AppContext.Binary as PE;
        var regInputs = isWin64 ? X86RegisterInputs.ForApplication(context.AppContext) : null;
        var info = new InstructionInfoFactory();

        for (var index = 0; index < body.Count; index++)
        {
            var ins = body[index];
            if (!IsCandidate(ins)) continue;

            Register srcReg;
            int laneByteOffset;
            if (ins.Mnemonic == Mnemonic.Shufps)
            {
                // In `shufps dst, src, imm8`, lane 0 of the output is ALWAYS dst[imm8 & 3].
                srcReg = ins.Op0Register;
                laneByteOffset = (ins.Immediate8 & 3) * 4;
            }
            else if (ins.Mnemonic == Mnemonic.Movshdup)
            {
                srcReg = ins.Op1Register;
                laneByteOffset = 4;
            }
            else // Mnemonic.Movhlps
            {
                srcReg = ins.Op1Register;
                laneByteOffset = 8;
            }

            if (!OnlyObservesLane0(body, index, ins.Op0Register.GetFullRegister(), context, packedSinglePairs,
                    dispatches, nonReturningCalls, icallSites, byIp, isWin64, pe, regInputs, info))
                continue;

            var dstName = X86Utils.GetRegisterName(ins.Op0Register);
            var srcName = X86Utils.GetRegisterName(srcReg);
            result[index] =
            [
                new ISIL.Instruction(-1, ISIL.OpCode.FloatExtract,
                    new ISIL.Register(null, dstName),
                    new ISIL.Register(null, srcName),
                    new ISIL.Immediate(laneByteOffset)),
            ];
        }

        return result;
    }

    private static bool IsCandidate(Instruction ins) =>
        ins.Mnemonic is Mnemonic.Shufps or Mnemonic.Movshdup or Mnemonic.Movhlps
        && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
        && ins.Op0Register.GetSize() == 16 && ins.Op1Register.GetSize() == 16
        && ins.SegmentPrefix is not (Register.FS or Register.GS);

    private static bool OnlyObservesLane0(
        IReadOnlyList<Instruction> body,
        int producer,
        Register producerReg,
        MethodAnalysisContext context,
        ISet<int> packedSinglePairs,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches,
        ISet<int>? nonReturningCalls,
        IReadOnlyDictionary<int, MethodAnalysisContext>? icallSites,
        Dictionary<ulong, int> byIp,
        bool isWin64,
        PE? pe,
        X86RegisterInputs? regInputs,
        InstructionInfoFactory info)
    {
        var states = new Dictionary<int, HashSet<Register>>();
        var queue = new Queue<int>();
        var queued = new HashSet<int>();
        var visits = 0;

        if (producer + 1 >= body.Count) return false;
        Push(producer + 1, [producerReg]);

        while (queue.Count != 0)
        {
            if (++visits > body.Count * 32 + 8192) return false;
            var cur = queue.Dequeue();
            queued.Remove(cur);
            if (cur < 0 || cur >= body.Count) return false;
            var aliases = new HashSet<Register>(states[cur]);
            if (aliases.Count == 0) continue;

            var use = body[cur];
            if (use.IsInvalid || use.SegmentPrefix is Register.FS or Register.GS) return false;

            // Self-zero kills destination register completely.
            if (use.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && use.Op0Kind == OpKind.Register && use.Op1Kind == OpKind.Register
                && use.Op0Register == use.Op1Register)
            {
                aliases.Remove(use.Op0Register.GetFullRegister());
                if (aliases.Count != 0) PushNext(cur, use, aliases);
                continue;
            }

            if (use.FlowControl == FlowControl.Return)
            {
                if (aliases.Contains(Register.XMM0.GetFullRegister()))
                {
                    if (context.ReturnType.FullName == "System.Double") return false;
                    if (context.ReturnType.IsValueType && TypeSizes.UnboxedSize(context.ReturnType, context.AppContext.Binary.PointerSizeBytes) == 16)
                        return false;
                }
                continue;
            }

            if (use.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (!isWin64) return false;
                if (use.FlowControl == FlowControl.IndirectCall
                    && icallSites != null && icallSites.TryGetValue(cur, out var icallTarget))
                {
                    // Check every volatile alias against the resolved icall's managed signature.
                    // Keep alias live across the call (strictly sound even if the icall leaves upper lanes untouched).
                    foreach (var alias in aliases)
                    {
                        var xmm = ToVolatileXmm(alias);
                        if (xmm == Register.None) continue;
                        if (!IsUnusedOrSingleParamOf(context, icallTarget, xmm))
                            return false;
                    }
                    if (nonReturningCalls?.Contains(cur) == true) continue;
                    if (cur + 1 >= body.Count) return false;
                    Push(cur + 1, aliases);
                    continue;
                }
                var volatileToRemove = new List<Register>();
                foreach (var alias in aliases)
                {
                    var xmm = ToVolatileXmm(alias);
                    if (xmm == Register.None) continue; // Callee-saved XMM6..XMM15 survive intact
                    if (use.FlowControl == FlowControl.Call && use.Op0Kind == OpKind.NearBranch64
                        && (xmm is Register.XMM4 or Register.XMM5
                            || regInputs?.DoesNotRead(use.NearBranchTarget, xmm) == true
                            || X86RegisterInputs.SemanticCallDoesNotRead(context.AppContext, use.NearBranchTarget, xmm)
                            || IsUniqueSingleArg(context, use.NearBranchTarget, xmm)))
                    {
                        volatileToRemove.Add(alias);
                    }
                    else if (use.FlowControl == FlowControl.Call && use.Op0Kind == OpKind.NearBranch64
                        && AllMappedCalleesAcceptSingleOrIgnore(context, use.NearBranchTarget, xmm))
                    {
                        // Keep `alias` live across the call (the callee does not read high lanes,
                        // but we do not assume it clobbers them without proving overwrite).
                    }
                    else
                    {
                        return false;
                    }
                }
                foreach (var r in volatileToRemove) aliases.Remove(r);
                if (nonReturningCalls?.Contains(cur) == true) continue;
                if (aliases.Count != 0)
                {
                    if (cur + 1 >= body.Count) return false;
                    Push(cur + 1, aliases);
                }
                continue;
            }

            // External tail jump
            if (use.FlowControl == FlowControl.UnconditionalBranch
                && use.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64
                && !byIp.ContainsKey(use.NearBranchTarget))
            {
                if (!isWin64) return false;
                foreach (var alias in aliases)
                {
                    var xmm = ToVolatileXmm(alias);
                    if (xmm == Register.None) return false; // Callee-saved XMM should have been restored before tail call
                    if (xmm is not (Register.XMM4 or Register.XMM5)
                        && regInputs?.DoesNotRead(use.NearBranchTarget, xmm) != true
                        && !IsUniqueSingleArg(context, use.NearBranchTarget, xmm))
                        return false;
                }
                continue;
            }

            var destFull = use.Op0Kind == OpKind.Register ? use.Op0Register.GetFullRegister() : Register.None;
            var reads = false;
            var replaces = false;
            foreach (var used in info.GetInfo(use).GetUsedRegisters())
            {
                if (!aliases.Contains(used.Register.GetFullRegister())) continue;
                reads |= used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
                // Reg-to-reg `movss`/`movsd` preserves upper lanes of destination; mem-to-reg zeroes them.
                var preservesUpper = use.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd && use.Op1Kind == OpKind.Register;
                if (!preservesUpper && used.Access == OpAccess.Write && used.Register.GetSize() >= 16 && used.Register.GetFullRegister() == destFull)
                    replaces = true;
            }

            if (reads)
            {
                if (packedSinglePairs.Contains(cur) && use.Mnemonic == Mnemonic.Unpcklps)
                {
                    // X86PackedSinglePairs has already proven the packed output's high 64 bits are unobserved.
                    aliases.Remove(destFull);
                }
                else if (use.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                    && use.Op0Kind == OpKind.Register && use.Op1Kind == OpKind.Register
                    && use.Op0Register.GetSize() == 16 && use.Op1Register.GetSize() == 16)
                {
                    aliases.Add(destFull);
                }
                else if (use.Mnemonic == Mnemonic.Movss)
                {
                    // `movss m32, reg` and `movss regDst, regSrc` only observe lane 0 of source.
                    // If regDst was already in aliases (and != regSrc), its upper lanes remain stale so keep it.
                    if (use.Op0Kind == OpKind.Memory && use.MemorySize.GetSize() != 4)
                        return false;
                }
                else if (use.Mnemonic is Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss
                    or Mnemonic.Minss or Mnemonic.Maxss or Mnemonic.Sqrtss
                    or Mnemonic.Comiss or Mnemonic.Ucomiss or Mnemonic.Cvttss2si or Mnemonic.Cvtss2si)
                {
                    // All read ONLY lane 0 (32-bit float). Upper lanes of destFull remain whatever they were.
                }
                else if (use.Mnemonic == Mnemonic.Cvtss2sd
                    && use.Op0Kind == OpKind.Register && use.Op1Kind == OpKind.Register
                    && !aliases.Contains(destFull))
                {
                    // Reads only lane 0 of Op1 into a fresh 64-bit double in destFull (not previously aliased).
                }
                else if (use.Mnemonic is Mnemonic.Xorps or Mnemonic.Andps or Mnemonic.Orps
                    && use.Op0Kind == OpKind.Register && use.Op0Register.GetSize() == 16
                    && (use.Op1Kind == OpKind.Register || IsReadOnlyPackedConstant(use, pe)))
                {
                    // Bitwise op on single-precision scalar: lane 0 is preserved, upper lanes stay tainted -> track destFull!
                    aliases.Add(destFull);
                }
                else
                {
                    return false;
                }
            }
            else if (replaces)
            {
                aliases.Remove(destFull);
            }

            if (aliases.Count != 0 && !PushNext(cur, use, aliases))
                return false;
        }

        return true;

        bool PushNext(int cur, Instruction use, HashSet<Register> nextAliases)
        {
            if (use.FlowControl == FlowControl.Next)
            {
                if (cur + 1 >= body.Count) return false;
                Push(cur + 1, nextAliases);
                return true;
            }
            if (use.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (use.Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64)
                    || !byIp.TryGetValue(use.NearBranchTarget, out var target))
                    return false;
                Push(target, nextAliases);
                return true;
            }
            if (use.FlowControl == FlowControl.ConditionalBranch)
            {
                if (use.Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64)
                    || !byIp.TryGetValue(use.NearBranchTarget, out var target)
                    || cur + 1 >= body.Count)
                    return false;
                Push(target, nextAliases);
                Push(cur + 1, nextAliases);
                return true;
            }
            if (use.FlowControl == FlowControl.IndirectBranch)
            {
                if (icallSites != null && icallSites.TryGetValue(cur, out var tailIcall))
                {
                    if (!isWin64) return false;
                    foreach (var alias in nextAliases)
                    {
                        var xmm = ToVolatileXmm(alias);
                        if (xmm == Register.None) return false;
                        if (!IsUnusedOrSingleParamOf(context, tailIcall, xmm))
                            return false;
                    }
                    return true;
                }
                if (dispatches != null)
                {
                    foreach (var dispatch in dispatches.Values)
                    {
                        if (dispatch.Lookup + 2 != cur) continue;
                        foreach (var targetIp in dispatch.Targets.Append(dispatch.DefaultTarget))
                        {
                            if (!byIp.TryGetValue(targetIp, out var target)) return false;
                            Push(target, nextAliases);
                        }
                        return true;
                    }
                }
                return false;
            }
            return false;
        }

        void Push(int target, HashSet<Register> nextAliases)
        {
            if (!states.TryGetValue(target, out var existing))
            {
                states[target] = new HashSet<Register>(nextAliases);
                if (queued.Add(target)) queue.Enqueue(target);
            }
            else
            {
                var before = existing.Count;
                existing.UnionWith(nextAliases);
                if (existing.Count != before && queued.Add(target)) queue.Enqueue(target);
            }
        }
    }

    private static bool IsUnusedOrSingleParamOf(MethodAnalysisContext context, MethodAnalysisContext target, Register xmm)
    {
        var paramOps = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(target);
        var regName = X86Utils.GetRegisterName(xmm);
        var startOffset = target.IsStatic ? 0 : 1;
        for (var i = 0; i < target.Parameters.Count; i++)
        {
            var slot = startOffset + i;
            if (slot < paramOps.Count && paramOps[slot] is ISIL.Register r && r.Name == regName)
                return target.Parameters[i].ParameterType.FullName == "System.Single";
        }
        return true;
    }

    private static bool AllMappedCalleesAcceptSingleOrIgnore(MethodAnalysisContext context, ulong targetVa, Register xmm)
    {
        if (!context.AppContext.MethodsByAddress.TryGetValue(targetVa, out var callees) || callees.Count == 0)
            return false;
        foreach (var callee in callees)
            if (!IsUnusedOrSingleParamOf(context, callee, xmm))
                return false;
        return true;
    }

    private static bool IsUniqueSingleArg(MethodAnalysisContext context, ulong targetVa, Register xmm)
    {
        if (!context.AppContext.MethodsByAddress.TryGetValue(targetVa, out var targets) || targets.Count != 1)
            return false;
        var target = targets[0];
        if (target is ConcreteGenericMethodAnalysisContext) return false;
        var paramOps = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(target);
        var regName = X86Utils.GetRegisterName(xmm);
        var startOffset = target.IsStatic ? 0 : 1;
        for (var i = 0; i < target.Parameters.Count; i++)
        {
            var slot = startOffset + i;
            if (slot < paramOps.Count && paramOps[slot] is ISIL.Register r && r.Name == regName)
                return target.Parameters[i].ParameterType.FullName == "System.Single";
        }
        return false;
    }

    private static bool IsReadOnlyPackedConstant(Instruction instruction, PE? pe)
    {
        if (pe == null || instruction.Op1Kind != OpKind.Memory || instruction.MemorySize.GetSize() != 16
            || !instruction.IsIPRelativeMemoryOperand && instruction is not { MemoryBase: Register.None, MemoryIndex: Register.None })
            return false;
        var address = instruction.IsIPRelativeMemoryOperand ? instruction.IPRelativeMemoryAddress : instruction.MemoryDisplacement64;
        return (address & 15) == 0 && pe.TryReadReadOnlyUnrelocatedBytes(address, 16, out _);
    }

    internal static Register ToVolatileXmm(Register fullReg)
    {
        if (fullReg == Register.XMM0.GetFullRegister()) return Register.XMM0;
        if (fullReg == Register.XMM1.GetFullRegister()) return Register.XMM1;
        if (fullReg == Register.XMM2.GetFullRegister()) return Register.XMM2;
        if (fullReg == Register.XMM3.GetFullRegister()) return Register.XMM3;
        if (fullReg == Register.XMM4.GetFullRegister()) return Register.XMM4;
        if (fullReg == Register.XMM5.GetFullRegister()) return Register.XMM5;
        return Register.None;
    }
}
