using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// Recovers `psrldq xmm, imm8` followed by narrow scalar extractions (`movd gpr32, xmm`,
// `movq gpr64, xmm`, `movd m32, xmm`, `movq/movsd m64, xmm`, `movss xmm/m32, xmm`) by
// capturing the pre-shift 128-bit value into a snapshot register and turning each consumer
// into an exact byte-offset extraction.
internal static class X86VectorByteShifts
{
    internal sealed record Replacement(List<ISIL.Instruction> Instructions);

    internal static Dictionary<int, List<ISIL.Instruction>> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context,
        System.Func<Instruction, int, ISIL.IOperand> convertOperand,
        IReadOnlyDictionary<int, MethodAnalysisContext>? icallSites = null)
    {
        var result = new Dictionary<int, List<ISIL.Instruction>>();
        if (!body.Any(ins => ins.Mnemonic == Mnemonic.Psrldq)) return result;

        var byIp = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++) byIp[body[i].IP] = i;
        var info = new InstructionInfoFactory();

        for (var index = 0; index < body.Count; index++)
        {
            var ins = body[index];
            if (ins.Mnemonic != Mnemonic.Psrldq || ins.Op0Kind != OpKind.Register
                || ins.Op0Register.GetSize() != 16 || !ins.Op1Kind.IsImmediate()
                || ins.SegmentPrefix is Register.FS or Register.GS)
                continue;

            var shiftBytes = (int)ins.GetImmediate(1);
            var reg = ins.Op0Register.GetFullRegister();
            var regName = X86Utils.GetRegisterName(ins.Op0Register);

            if (shiftBytes == 0)
            {
                result[index] = [new ISIL.Instruction(-1, ISIL.OpCode.Nop)];
                continue;
            }
            if (shiftBytes >= 16)
            {
                result[index] = [new ISIL.Instruction(-1, ISIL.OpCode.Move, new ISIL.Register(null, regName), new ISIL.VectorZeroLiteral())];
                continue;
            }

            // Trace all reachable consumers of `reg` after `index` until overwritten or dead.
            // Require every consumer to be a supported narrow extraction that does not read beyond byte 15,
            // and reject any call/return/indirect-branch/unhandled read while `reg` is still live.
            var consumers = new List<(int Index, Instruction Ins)>();
            var pending = new Queue<int>();
            var visited = new HashSet<int>();
            if (index + 1 < body.Count) pending.Enqueue(index + 1);
            var valid = true;

            while (pending.Count > 0 && valid)
            {
                var cur = pending.Dequeue();
                if (!visited.Add(cur)) continue;
                if (cur < 0 || cur >= body.Count) { valid = false; break; }
                var use = body[cur];
                if (use.IsInvalid || use.SegmentPrefix is Register.FS or Register.GS) { valid = false; break; }

                // Self-zeroing kills `reg`.
                if (use.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                    && use.Op0Kind == OpKind.Register && use.Op1Kind == OpKind.Register
                    && use.Op0Register == use.Op1Register && use.Op0Register.GetFullRegister() == reg)
                    continue;

                if (use.FlowControl == FlowControl.Return)
                {
                    // Return only observes XMM0 when the method returns a floating-point scalar (Single/Double).
                    if (reg == Register.XMM0.GetFullRegister()
                        && context.ReturnType.FullName is "System.Single" or "System.Double")
                    { valid = false; break; }
                    continue;
                }
                if (use.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                {
                    // On Windows x64, XMM0..XMM5 are volatile across calls. If a callee provably
                    // does not read `reg`, the call kills `reg` cleanly without observing shifted lanes.
                    var xmmReg = ToXmmRegister(reg);
                    if (xmmReg is Register.XMM0 or Register.XMM1 or Register.XMM2 or Register.XMM3 or Register.XMM4 or Register.XMM5)
                    {
                        if (use.FlowControl == FlowControl.Call && use.Op0Kind == OpKind.NearBranch64
                            && (xmmReg is Register.XMM4 or Register.XMM5
                                || X86RegisterInputs.ForApplication(context.AppContext)?.DoesNotRead(use.NearBranchTarget, xmmReg) == true
                                || X86RegisterInputs.SemanticCallDoesNotRead(context.AppContext, use.NearBranchTarget, xmmReg)))
                            continue;
                        if (use.FlowControl == FlowControl.IndirectCall && context.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false })
                        {
                            if (xmmReg is Register.XMM4 or Register.XMM5)
                                continue;
                            if (icallSites != null && icallSites.TryGetValue(cur, out var icallTarget))
                            {
                                var icallXmmName = X86Utils.GetRegisterName(xmmReg);
                                var icallParams = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(icallTarget);
                                if (!icallParams.Any(op => op is ISIL.Register r && r.Name == icallXmmName))
                                    continue;
                            }
                            else if (xmmReg == Register.XMM0 && IsProvenInstanceIndirectCallSlot0Gp(body, cur))
                            {
                                // On Win64 non-variadic ABI, slot 0 is mutually exclusive between rcx and xmm0.
                                // A proven IL2CPP virtual/interface/MethodInfo instance dispatch loading a non-float
                                // GP value into rcx never reads xmm0.
                                continue;
                            }
                        }
                    }
                    valid = false;
                    break;
                }

                var usedRegs = info.GetInfo(use).GetUsedRegisters().Where(u => u.Register.GetFullRegister() == reg).ToArray();
                var reads = usedRegs.Any(u => u.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite);
                var writesFull = usedRegs.Any(u => u.Access == OpAccess.Write && u.Register.GetSize() >= 16
                    && use.Op0Kind == OpKind.Register && use.Op0Register.GetFullRegister() == reg);

                if (reads)
                {
                    if (!IsSupportedShiftedConsumer(use, reg, shiftBytes))
                    { valid = false; break; }
                    consumers.Add((cur, use));
                    if (writesFull) continue;
                }
                else if (writesFull)
                {
                    continue;
                }

                if (use.FlowControl == FlowControl.Next)
                    pending.Enqueue(cur + 1);
                else if (use.FlowControl == FlowControl.UnconditionalBranch)
                {
                    if (use.Op0Kind != OpKind.NearBranch64 || !byIp.TryGetValue(use.NearBranchTarget, out var t))
                    { valid = false; break; }
                    pending.Enqueue(t);
                }
                else if (use.FlowControl == FlowControl.ConditionalBranch)
                {
                    if (use.Op0Kind != OpKind.NearBranch64 || !byIp.TryGetValue(use.NearBranchTarget, out var t))
                    { valid = false; break; }
                    pending.Enqueue(t);
                    pending.Enqueue(cur + 1);
                }
                else
                {
                    valid = false;
                    break;
                }
            }

            if (!valid || consumers.Count == 0 || consumers.Any(c => result.ContainsKey(c.Index)))
                continue;

            var snapshot = new ISIL.Register(null, "TEMP_PSRLDQ_SRC_" + index);
            result[index] = [new ISIL.Instruction(-1, ISIL.OpCode.Move, snapshot, new ISIL.Register(null, regName))];

            foreach (var (cIdx, cIns) in consumers)
            {
                var bitOffset = shiftBytes * 8;
                if (cIns.Mnemonic == Mnemonic.Movd && cIns.Op0Kind == OpKind.Register && cIns.Op0Register.IsGPR32())
                {
                    var dest = convertOperand(cIns, 0);
                    result[cIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.IntegerExtract, dest, snapshot,
                        new ISIL.Immediate(32), new ISIL.Immediate(bitOffset), new ISIL.Immediate(0))];
                }
                else if (cIns.Mnemonic == Mnemonic.Movq && cIns.Op0Kind == OpKind.Register && cIns.Op0Register.IsGPR64())
                {
                    var dest = convertOperand(cIns, 0);
                    result[cIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.IntegerExtract, dest, snapshot,
                        new ISIL.Immediate(64), new ISIL.Immediate(bitOffset), new ISIL.Immediate(0))];
                }
                else if (cIns.Mnemonic == Mnemonic.Movd && cIns.Op0Kind == OpKind.Memory && cIns.MemorySize.GetSize() == 4)
                {
                    var destMem = convertOperand(cIns, 0);
                    var tmp = new ISIL.Register(null, "TEMP_PSRLDQ_STORE_" + cIdx);
                    result[cIdx] =
                    [
                        new ISIL.Instruction(-1, ISIL.OpCode.IntegerExtract, tmp, snapshot,
                            new ISIL.Immediate(32), new ISIL.Immediate(bitOffset), new ISIL.Immediate(0)),
                        new ISIL.Instruction(-1, ISIL.OpCode.Move, destMem, tmp),
                    ];
                }
                else if (cIns.Mnemonic is Mnemonic.Movq or Mnemonic.Movsd && cIns.Op0Kind == OpKind.Memory && cIns.MemorySize.GetSize() == 8)
                {
                    var destMem = convertOperand(cIns, 0);
                    var tmp = new ISIL.Register(null, "TEMP_PSRLDQ_STORE_" + cIdx);
                    result[cIdx] =
                    [
                        new ISIL.Instruction(-1, ISIL.OpCode.IntegerExtract, tmp, snapshot,
                            new ISIL.Immediate(64), new ISIL.Immediate(bitOffset), new ISIL.Immediate(0)),
                        new ISIL.Instruction(-1, ISIL.OpCode.Move, destMem, tmp),
                    ];
                }
                else if (cIns.Mnemonic == Mnemonic.Movss && cIns.Op0Kind == OpKind.Register && cIns.Op0Register.GetSize() == 16)
                {
                    var dest = convertOperand(cIns, 0);
                    result[cIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.FloatExtract, dest, snapshot, new ISIL.Immediate(shiftBytes))];
                }
            }
        }

        return result;
    }

    private static bool IsProvenInstanceIndirectCallSlot0Gp(IReadOnlyList<Instruction> body, int callIdx)
    {
        var call = body[callIdx];
        if (call.FlowControl != FlowControl.IndirectCall) return false;

        // Verify the call target was loaded from a pointer dereference (`call [reg+off]` or `mov r, [reg+off]; ...; call r`)
        // matching IL2CPP virtual/interface/MethodInfo dispatch, AND `rcx` (Win64 slot 0) was loaded as a non-float GP
        // value within the same straight-line run preceding the call.
        var sawRcxGp = false;
        var sawMemTargetLoad = call.Op0Kind == OpKind.Memory && call.MemoryBase != Register.None && !call.IsIPRelativeMemoryOperand;
        var targetFull = call.Op0Kind == OpKind.Register ? call.Op0Register.GetFullRegister() : Register.None;

        for (var k = callIdx - 1; k >= 0 && k >= callIdx - 24; k--)
        {
            var pre = body[k];
            if (pre.FlowControl != FlowControl.Next) break;
            if (!sawRcxGp && pre.Op0Kind == OpKind.Register && pre.Op0Register.GetFullRegister() == Register.RCX)
            {
                if (pre.Mnemonic is Mnemonic.Mov or Mnemonic.Lea && pre.Op0Register == Register.RCX)
                    sawRcxGp = true;
                else
                    break;
            }
            if (!sawMemTargetLoad && targetFull != Register.None
                && pre.Op0Kind == OpKind.Register && pre.Op0Register.GetFullRegister() == targetFull)
            {
                if (pre.Mnemonic == Mnemonic.Mov && pre.Op1Kind == OpKind.Memory && pre.MemorySize.GetSize() == 8
                    && pre.MemoryBase != Register.None && !pre.IsIPRelativeMemoryOperand)
                    sawMemTargetLoad = true;
                else
                    break;
            }
            if (sawRcxGp && sawMemTargetLoad) return true;
        }
        return sawRcxGp && sawMemTargetLoad;
    }

    private static Register ToXmmRegister(Register fullReg)
    {
        if (fullReg == Register.XMM0.GetFullRegister()) return Register.XMM0;
        if (fullReg == Register.XMM1.GetFullRegister()) return Register.XMM1;
        if (fullReg == Register.XMM2.GetFullRegister()) return Register.XMM2;
        if (fullReg == Register.XMM3.GetFullRegister()) return Register.XMM3;
        if (fullReg == Register.XMM4.GetFullRegister()) return Register.XMM4;
        if (fullReg == Register.XMM5.GetFullRegister()) return Register.XMM5;
        return Register.None;
    }

    private static bool IsSupportedShiftedConsumer(Instruction ins, Register reg, int shiftBytes)
    {
        if (ins.Op1Kind != OpKind.Register || ins.Op1Register.GetFullRegister() != reg) return false;
        if (ins.Mnemonic == Mnemonic.Movd && shiftBytes + 4 <= 16)
            return ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR32()
                || ins.Op0Kind == OpKind.Memory && ins.MemorySize.GetSize() == 4;
        if (ins.Mnemonic == Mnemonic.Movq && shiftBytes + 8 <= 16)
            return ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR64()
                || ins.Op0Kind == OpKind.Memory && ins.MemorySize.GetSize() == 8;
        if (ins.Mnemonic == Mnemonic.Movsd && shiftBytes + 8 <= 16)
            return ins.Op0Kind == OpKind.Memory && ins.MemorySize.GetSize() == 8;
        if (ins.Mnemonic == Mnemonic.Movss && shiftBytes % 4 == 0 && shiftBytes + 4 <= 16)
            return ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 16;
        return false;
    }
}
