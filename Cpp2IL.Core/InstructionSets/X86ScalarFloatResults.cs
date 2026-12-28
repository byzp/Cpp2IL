using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// Scalar conversions leave or merge upper XMM bits. Only lower the result to
// a managed scalar when every reachable consumer observes its defined lane.
internal static class X86ScalarFloatResults
{
    internal static int? OutputPrecision(Mnemonic mnemonic) => mnemonic switch
    {
        Mnemonic.Cvtsi2ss or Mnemonic.Vcvtsi2ss or Mnemonic.Cvtsd2ss or Mnemonic.Vcvtsd2ss
            or Mnemonic.Cvtpd2ps or Mnemonic.Vcvtpd2ps
            or Mnemonic.Sqrtss or Mnemonic.Vsqrtss
            or Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss
            or Mnemonic.Vaddss or Mnemonic.Vsubss or Mnemonic.Vmulss or Mnemonic.Vdivss => 32,
        Mnemonic.Cvtsi2sd or Mnemonic.Vcvtsi2sd or Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd
            or Mnemonic.Cvtps2pd or Mnemonic.Vcvtps2pd
            or Mnemonic.Sqrtsd or Mnemonic.Vsqrtsd or Mnemonic.Sqrtpd => 64,
        Mnemonic.Addsd or Mnemonic.Subsd or Mnemonic.Mulsd or Mnemonic.Divsd
            or Mnemonic.Vaddsd or Mnemonic.Vsubsd or Mnemonic.Vmulsd or Mnemonic.Vdivsd => 64,
        _ => null
    };

    internal static bool CanRepresent(IReadOnlyList<Instruction> body, int conversion, MethodAnalysisContext context, int precision,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches = null,
        ISet<int>? nonReturning = null,
        ISet<int>? lane0OnlyReads = null,
        ISet<int>? packedSinglePairs = null,
        IReadOnlyDictionary<int, MethodAnalysisContext>? icallSites = null,
        bool preserveSinglePair = false)
    {
        var startRegister = body[conversion].Op0Register.GetFullRegister();
        var addresses = body.Select((instruction, index) => (instruction.IP, index)).GroupBy(pair => pair.IP)
            .ToDictionary(group => group.Key, group => group.First().index);
        var branchTargets = new HashSet<int>();
        for (var bi = 0; bi < body.Count; bi++)
        {
            var bins = body[bi];
            if (bins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && bins.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                && addresses.TryGetValue(bins.NearBranchTarget, out var bt))
                branchTargets.Add(bt);
        }
        if (dispatches != null)
            foreach (var d in dispatches.Values)
                foreach (var tip in d.Targets.Append(d.DefaultTarget))
                    if (addresses.TryGetValue(tip, out var bt)) branchTargets.Add(bt);
        var dispatchTargets = dispatches?.Values.ToDictionary(d => d.Lookup + 2, d => d.Targets);
        var registerInputs = X86RegisterInputs.ForApplication(context.AppContext);
        var pending = new Queue<(int Index, Register Reg, int Precision)>();
        var seen = new HashSet<(int, Register, int)>();
        var info = new InstructionInfoFactory();
        pending.Enqueue((conversion + 1, startRegister, precision));
        while (pending.Count > 0)
        {
            var state = pending.Dequeue();
            var (index, register, width) = state;
            if (index >= body.Count)
            {
                if (!ValidReturn(register, width)) return false;
                continue;
            }
            if (!seen.Add(state)) continue;
            var instruction = body[index];
            if (instruction.IsInvalid) return false;
            // A packed result and a scalar result have different managed
            // storage types. Do not introduce that representation across a
            // merge or a call without a separate proof of the entire web.
            if (preserveSinglePair && instruction.FlowControl is not (FlowControl.Next or FlowControl.Return)) return false;
            if (instruction.Mnemonic is Mnemonic.Fxsave or Mnemonic.Fxsave64 or Mnemonic.Xsave or Mnemonic.Xsave64
                or Mnemonic.Xsavec or Mnemonic.Xsavec64 or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64 or Mnemonic.Xsaves or Mnemonic.Xsaves64
                or Mnemonic.Stmxcsr or Mnemonic.Ldmxcsr)
                return false;
            if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == instruction.Op1Register && instruction.Op0Register.GetFullRegister() == register)
                continue;
            if (instruction.FlowControl == FlowControl.Return)
            {
                if (!ValidReturn(register, width)) return false;
                continue;
            }
            if (instruction.FlowControl == FlowControl.IndirectBranch)
            {
                if (dispatchTargets != null && dispatchTargets.TryGetValue(index, out var jtTargets))
                {
                    foreach (var t in jtTargets)
                    {
                        if (!addresses.TryGetValue(t, out var dest)) return false;
                        pending.Enqueue((dest, register, width));
                    }
                    continue;
                }
                if (icallSites != null && icallSites.TryGetValue(index, out var tailIcall))
                {
                    var regName = XmmRegName(register);
                    var icallArgs = new X64CallingConventionResolver().ResolveForManaged(tailIcall);
                    for (var p = 0; p < tailIcall.Parameters.Count; p++)
                    {
                        var slot = p + (tailIcall.IsStatic ? 0 : 1);
                        if (slot < icallArgs.Length && icallArgs[slot] is ISIL.Register arg && arg.Name == regName
                            && FloatingWidth(tailIcall.Parameters[p].ParameterType.FullName) != width)
                            return false;
                    }
                    continue;
                }
                return false;
            }
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall
                || instruction.FlowControl == FlowControl.UnconditionalBranch && !addresses.ContainsKey(instruction.NearBranchTarget))
            {
                if (instruction.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64))
                {
                    if (instruction.FlowControl == FlowControl.IndirectCall
                        && icallSites != null && icallSites.TryGetValue(index, out var icallTarget))
                    {
                        var regName = XmmRegName(register);
                        var icallArgs = new X64CallingConventionResolver().ResolveForManaged(icallTarget);
                        for (var p = 0; p < icallTarget.Parameters.Count; p++)
                        {
                            var slot = p + (icallTarget.IsStatic ? 0 : 1);
                            if (slot < icallArgs.Length && icallArgs[slot] is ISIL.Register arg && arg.Name == regName
                                && FloatingWidth(icallTarget.Parameters[p].ParameterType.FullName) != width)
                                return false;
                        }
                        if (register == Register.XMM0.GetFullRegister() && FloatingWidth(icallTarget.ReturnType.FullName) is { } retW)
                            width = System.Math.Min(width, retW);
                        pending.Enqueue((index + 1, register, width));
                        continue;
                    }
                    // On Win64, callee-saved XMM6..XMM15 are not ABI argument registers and are preserved across indirect calls.
                    if (instruction.FlowControl == FlowControl.IndirectCall
                        && context.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                        && X86ScalarLaneShuffle.ToVolatileXmm(register) == Register.None)
                    {
                        pending.Enqueue((index + 1, register, width));
                        continue;
                    }
                    // On Win64, a proven IL2CPP vtable virtual call is always an instance method, so slot 0
                    // (RCX) is always `this` or `returnBuffer*` and XMM0 is NEVER read as an argument.
                    // Keep XMM0 live at `width` after the call to verify all downstream uses.
                    if (instruction.FlowControl == FlowControl.IndirectCall
                        && context.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                        && register == Register.XMM0.GetFullRegister()
                        && IsWin64Il2CppVtableVirtualCall(body, index, branchTargets))
                    {
                        pending.Enqueue((index + 1, register, width));
                        continue;
                    }
                    return false;
                }
                if (context.AppContext.MethodsByAddress.TryGetValue(instruction.NearBranchTarget, out var callees))
                {
                    var regName = XmmRegName(register);
                    foreach (var callee in callees)
                    {
                        var arguments = new X64CallingConventionResolver().ResolveForManaged(callee);
                        for (var parameter = 0; parameter < callee.Parameters.Count; parameter++)
                        {
                            var slot = parameter + (callee.IsStatic ? 0 : 1);
                            if (slot < arguments.Length && arguments[slot] is ISIL.Register argument
                                && argument.Name == regName
                                && FloatingWidth(callee.Parameters[parameter].ParameterType.FullName) != width) return false;
                        }
                    }
                    // The ABI permits a volatile register to be overwritten, but
                    // does not prove that the actual callee overwrote its upper
                    // bits. Keep checking uses after the call, including saves.
                    if (register == Register.XMM0.GetFullRegister())
                        width = callees.Select(callee => FloatingWidth(callee.ReturnType.FullName) ?? width).Min();
                    if (instruction.FlowControl == FlowControl.UnconditionalBranch || nonReturning?.Contains(index) == true) continue;
                    pending.Enqueue((index + 1, register, width));
                    continue;
                }
                // Proven math helpers and call-site exact LTCG duplicates have the same
                // scalar argument contract as their corresponding managed method.
                var provenCallee = context.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                    ? Analysis.NativeOutlinedHelperRecovery.GetMathHelper(context.AppContext, instruction.NearBranchTarget)
                        ?? (TryResolveCallSiteExactLtcgDuplicate(body, index, branchTargets, context.AppContext, out var duplicate) ? duplicate : null)
                    : null;
                if (provenCallee != null)
                {
                    var regName = XmmRegName(register);
                    var arguments = new X64CallingConventionResolver().ResolveForManaged(provenCallee);
                    for (var parameter = 0; parameter < provenCallee.Parameters.Count; parameter++)
                    {
                        var slot = parameter + (provenCallee.IsStatic ? 0 : 1);
                        if (slot < arguments.Length && arguments[slot] is ISIL.Register argument
                            && argument.Name == regName
                            && FloatingWidth(provenCallee.Parameters[parameter].ParameterType.FullName) != width) return false;
                    }
                    if (register == Register.XMM0.GetFullRegister() && FloatingWidth(provenCallee.ReturnType.FullName) is { } retW)
                        width = System.Math.Min(width, retW);
                    if (instruction.FlowControl == FlowControl.UnconditionalBranch || nonReturning?.Contains(index) == true) continue;
                    pending.Enqueue((index + 1, register, width));
                    continue;
                }
                // Non-MethodsByAddress direct call: prove via X86RegisterInputs that the callee never reads `register`.
                if (registerInputs != null && registerInputs.DoesNotReadBodyInput(instruction.NearBranchTarget, register, out var overwritesAll))
                {
                    if (overwritesAll || instruction.FlowControl == FlowControl.UnconditionalBranch || nonReturning?.Contains(index) == true)
                        continue;
                    pending.Enqueue((index + 1, register, width));
                    continue;
                }
                if (X86RegisterInputs.SemanticCallDoesNotRead(context.AppContext, instruction.NearBranchTarget, register))
                {
                    if (instruction.FlowControl == FlowControl.UnconditionalBranch || nonReturning?.Contains(index) == true)
                        continue;
                    pending.Enqueue((index + 1, register, width));
                    continue;
                }
                return false;
            }
            // Bitwise packed operations do not move any upper bits into the low
            // lane. Track both operands' surviving bits through the result, then
            // keep checking every later use (including packed stores and shuffles).
            if (X86ScalarFloatingBitwise.IsBitwise(instruction.Mnemonic)
                && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16)
            {
                var bitwiseDestination = instruction.Op0Register.GetFullRegister();
                var source = instruction.Op1Kind == OpKind.Register ? instruction.Op1Register.GetFullRegister() : Register.None;
                if (bitwiseDestination == register || source == register)
                {
                    pending.Enqueue((index + 1, bitwiseDestination, width));
                    if (bitwiseDestination != register) pending.Enqueue((index + 1, register, width));
                    continue;
                }
            }
            // Track register-to-register scalar float copies (`movaps/movups/movapd/movupd dst, src`).
            if (instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movapd or Mnemonic.Movupd
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register)
            {
                var dstReg = instruction.Op0Register.GetFullRegister();
                var srcReg = instruction.Op1Register.GetFullRegister();
                if (srcReg == register)
                {
                    pending.Enqueue((index + 1, dstReg, width));
                    if (dstReg != register) pending.Enqueue((index + 1, register, width));
                    continue;
                }
                if (dstReg == register)
                    continue; // full 128-bit overwrite of `register`
            }
            // Track packed single<->double register conversions (`cvtps2pd`/`cvtpd2ps`) when every
            // reachable consumer of the converted destination only observes its scalar lane 0.
            if (instruction.Mnemonic is Mnemonic.Cvtps2pd or Mnemonic.Vcvtps2pd or Mnemonic.Cvtpd2ps or Mnemonic.Vcvtpd2ps
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register.GetSize() == 16 && instruction.Op1Register.GetSize() == 16)
            {
                var dstReg = instruction.Op0Register.GetFullRegister();
                var srcReg = instruction.Op1Register.GetFullRegister();
                var toDouble = instruction.Mnemonic is Mnemonic.Cvtps2pd or Mnemonic.Vcvtps2pd;
                if (srcReg == register)
                {
                    if (width != (toDouble ? 32 : 64)) return false;
                    pending.Enqueue((index + 1, dstReg, toDouble ? 64 : 32));
                    if (dstReg != register) pending.Enqueue((index + 1, register, width));
                    continue;
                }
                if (dstReg == register)
                    continue; // full 128-bit overwrite of `register`
            }
            var used = info.GetInfo(instruction).GetUsedRegisters().Where(used => used.Register.GetFullRegister() == register).ToArray();
            var reads = used.Any(used => used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite);
            if (preserveSinglePair && reads && lane0OnlyReads?.Contains(index) == true
                && instruction.Mnemonic is Mnemonic.Shufps or Mnemonic.Movshdup)
            {
                var source = instruction.Mnemonic == Mnemonic.Shufps ? instruction.Op0Register.GetFullRegister()
                    : instruction.Op1Register.GetFullRegister();
                var offset = instruction.Mnemonic == Mnemonic.Shufps ? (instruction.Immediate8 & 3) * 4 : 4;
                if (source == register)
                {
                    if (offset + 4 > width / 8) return false;
                    var destinationRegister = instruction.Op0Register.GetFullRegister();
                    pending.Enqueue((index + 1, destinationRegister, 32));
                    if (destinationRegister != register) pending.Enqueue((index + 1, register, width));
                }
                else pending.Enqueue((index + 1, register, width));
                continue;
            }
            // Proven local 4-float pack starting with a lane-0-only scalar capture: only lane 0 is observed
            // and the pack register is proven dead after the pack stores.
            if (reads && width == 32 && lane0OnlyReads?.Contains(index) == true
                && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register)
                continue;
            // Proven packed single pair (`unpcklps op0, op1`): only lane 0 of both operands is observed;
            // op0's high 64 bits are proven dead by X86PackedSinglePairs, while op1 continues unchanged.
            if (reads && (width == 32 || preserveSinglePair) && packedSinglePairs?.Contains(index) == true && instruction.Mnemonic == Mnemonic.Unpcklps)
            {
                if (instruction.Op0Register.GetFullRegister() == register) continue;
                if (instruction.Op1Register.GetFullRegister() == register)
                {
                    pending.Enqueue((index + 1, register, width));
                    continue;
                }
            }
            // Pure full-128-bit overwrite with no read of old bits (e.g., `movss xmm0, [mem]`, `movsd xmm0, [mem]`,
            // `movd xmm0, r32/m32`, `movq xmm0, r64/m64`, `movups xmm0, [mem]`) kills liveness immediately.
            if (!reads && used.Any(u => u.Access == OpAccess.Write && u.Register.GetSize() >= 16))
                continue;
            var explicitRead = false;
            for (var operand = 0; operand < instruction.OpCount; operand++)
            {
                if (instruction.GetOpKind(operand) != OpKind.Register || instruction.GetOpRegister(operand).GetFullRegister() != register) continue;
                var access = info.GetInfo(instruction).GetOpAccess(operand);
                if (access is not (OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)) continue;
                explicitRead = true;
                // Legacy destination reads and AVX merge operands only retain
                // unknown upper bits. They do not numerically consume them.
                if (instruction.Mnemonic is Mnemonic.Cvtsi2ss or Mnemonic.Vcvtsi2ss or Mnemonic.Cvtsi2sd or Mnemonic.Vcvtsi2sd
                        or Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd or Mnemonic.Cvtsd2ss or Mnemonic.Vcvtsd2ss
                    && operand < instruction.OpCount - 1
                    || instruction.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd && operand == 0) continue;
                var readWidth = ReadWidth(instruction.Mnemonic);
                if (readWidth == null || readWidth > width) return false;
                if (readWidth < width && !(preserveSinglePair && IsLegacySingleArithmetic(instruction.Mnemonic))
                    && instruction.Mnemonic is not (Mnemonic.Movd or Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd)
                    && !(instruction.Mnemonic == Mnemonic.Movss && instruction.Op0Kind == OpKind.Memory)) return false;
            }
            if (reads && !explicitRead) return false;
            var destination = instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register;
            if (destination)
            {
                if (OutputPrecision(instruction.Mnemonic) is { } resultWidth)
                    width = preserveSinglePair && width == 64 && IsLegacySingleArithmetic(instruction.Mnemonic) ? 64 : resultWidth;
                else if (ReadWidth(instruction.Mnemonic) is { } scalarWidth
                    && instruction.Mnemonic is not (Mnemonic.Comiss or Mnemonic.Ucomiss or Mnemonic.Comisd or Mnemonic.Ucomisd
                        or Mnemonic.Cvttss2si or Mnemonic.Cvttsd2si or Mnemonic.Vcvttss2si or Mnemonic.Vcvttsd2si)) width = scalarWidth;
                else if (used.Any(used => used.Access == OpAccess.Write && used.Register.GetSize() >= 16)) continue;
            }
            if (instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
            {
                if (!addresses.TryGetValue(instruction.NearBranchTarget, out var target)) return false;
                pending.Enqueue((target, register, width));
                if (instruction.FlowControl == FlowControl.UnconditionalBranch) continue;
            }
            else if (instruction.FlowControl != FlowControl.Next) return false;
            pending.Enqueue((index + 1, register, width));
        }
        return true;

        bool ValidReturn(Register reg, int width) => reg != Register.XMM0.GetFullRegister()
            || FloatingWidth(context.ReturnType.FullName) is not { } returned || returned <= width;
    }

    private static string XmmRegName(Register fullReg) =>
        fullReg is >= Register.ZMM0 and <= Register.ZMM15
            ? X86Utils.GetRegisterName((Register)((int)Register.XMM0 + (int)fullReg - (int)Register.ZMM0))
            : X86Utils.GetRegisterName(fullReg);

    internal static bool IsLegacySingleArithmetic(Mnemonic mnemonic) =>
        mnemonic is Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss;

    private static int? FloatingWidth(string type) => type switch { "System.Single" => 32, "System.Double" => 64, _ => null };

    private static int? ReadWidth(Mnemonic mnemonic) => mnemonic switch
    {
        Mnemonic.Movss or Mnemonic.Movd or Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss
            or Mnemonic.Vaddss or Mnemonic.Vsubss or Mnemonic.Vmulss or Mnemonic.Vdivss
            or Mnemonic.Minss or Mnemonic.Maxss or Mnemonic.Sqrtss or Mnemonic.Vsqrtss
            or Mnemonic.Comiss or Mnemonic.Ucomiss
            or Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd or Mnemonic.Cvttss2si or Mnemonic.Vcvttss2si => 32,
        Mnemonic.Movsd or Mnemonic.Movq or Mnemonic.Addsd or Mnemonic.Subsd or Mnemonic.Mulsd or Mnemonic.Divsd
            or Mnemonic.Vaddsd or Mnemonic.Vsubsd or Mnemonic.Vmulsd or Mnemonic.Vdivsd
            or Mnemonic.Minsd or Mnemonic.Maxsd or Mnemonic.Sqrtsd or Mnemonic.Vsqrtsd or Mnemonic.Sqrtpd
            or Mnemonic.Comisd or Mnemonic.Ucomisd
            or Mnemonic.Cvtsd2ss or Mnemonic.Vcvtsd2ss or Mnemonic.Cvttsd2si or Mnemonic.Vcvttsd2si => 64,
        _ => null
    };

    // Proves `body[callIndex]` is a canonical 64-bit IL2CPP vtable virtual call:
    //   mov klassReg, [objReg]
    //   mov fnReg, [klassReg + off]        (off >= 0x138, (off - 0x138) % 16 == 0)
    //   mov miReg, [klassReg + off + 8]    (paired VirtualInvokeData.method load)
    //   call fnReg
    internal static bool IsWin64Il2CppVtableVirtualCall(IReadOnlyList<Instruction> body, int callIndex, HashSet<int> branchTargets)
    {
        const ulong vtableOffset64 = 0x138;
        var call = body[callIndex];
        if (call.FlowControl != FlowControl.IndirectCall || call.Op0Kind != OpKind.Register)
            return false;
        var fnReg = call.Op0Register.GetFullRegister();
        if (fnReg == Register.None) return false;

        Register klassReg = Register.None;
        ulong vtableSlotOff = 0;
        var foundFnLoad = false;
        var foundMiLoad = false;
        var fnLoadIdx = -1;

        var start = System.Math.Max(0, callIndex - 20);
        for (var i = callIndex - 1; i >= start; i--)
        {
            if (branchTargets.Contains(i + 1)) break;
            var ins = body[i];
            if (ins.FlowControl != FlowControl.Next || ins.IsInvalid || ins.SegmentPrefix is Register.FS or Register.GS)
                break;

            if (!foundFnLoad)
            {
                if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                    && ins.Op0Register.GetFullRegister() == fnReg)
                {
                    if (ins.Op1Kind == OpKind.Memory && ins.MemorySize.GetSize() == 8
                        && ins.MemoryBase is not (Register.None or Register.RSP or Register.RIP)
                        && ins.MemoryIndex == Register.None
                        && ins.MemoryDisplacement64 >= vtableOffset64
                        && (ins.MemoryDisplacement64 - vtableOffset64) % 16 == 0)
                    {
                        klassReg = ins.MemoryBase.GetFullRegister();
                        vtableSlotOff = ins.MemoryDisplacement64;
                        foundFnLoad = true;
                        fnLoadIdx = i;
                        continue;
                    }
                    return false;
                }
            }
            else
            {
                if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                    && ins.Op0Register.GetFullRegister() == klassReg)
                {
                    if (ins.Op1Kind == OpKind.Memory && ins.MemorySize.GetSize() == 8
                        && ins.MemoryBase is not (Register.None or Register.RSP or Register.RIP)
                        && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0)
                    {
                        // Verify paired MethodInfo* load `[klassReg + vtableSlotOff + 8]` between here and `callIndex`.
                        for (var k = i + 1; k < callIndex; k++)
                        {
                            var cand = body[k];
                            if (cand.Mnemonic == Mnemonic.Mov && cand.Op0Kind == OpKind.Register
                                && cand.Op1Kind == OpKind.Memory && cand.MemorySize.GetSize() == 8
                                && cand.MemoryBase.GetFullRegister() == klassReg
                                && cand.MemoryIndex == Register.None
                                && cand.MemoryDisplacement64 == vtableSlotOff + 8)
                            {
                                foundMiLoad = true;
                                break;
                            }
                            if (cand.Op0Kind == OpKind.Register && cand.Op0Register.GetFullRegister() == klassReg
                                && k != fnLoadIdx && !(k > fnLoadIdx && cand.Op0Register.GetFullRegister() == klassReg && cand.MemoryBase.GetFullRegister() == klassReg))
                                break;
                        }
                        return foundMiLoad;
                    }
                    return false;
                }
            }
        }
        return false;
    }

    // Resolves an unmapped Win64 direct call that passes a closed MethodInfo* global in its exact
    // hidden MethodInfo* register slot and whose body is a proven exact CFG duplicate of that method.
    internal static bool TryResolveCallSiteExactLtcgDuplicate(IReadOnlyList<Instruction> body, int callIndex,
        HashSet<int> branchTargets, ApplicationAnalysisContext app, out MethodAnalysisContext resolved)
    {
        resolved = null!;
        var call = body[callIndex];
        if (call.Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64))
            return false;
        var targetVa = call.NearBranchTarget;
        if (targetVa == 0) return false;

        var overwritten = new HashSet<Register>();
        var start = System.Math.Max(0, callIndex - 20);
        for (var i = callIndex - 1; i >= start; i--)
        {
            if (branchTargets.Contains(i + 1)) break;
            var ins = body[i];
            if (ins.FlowControl != FlowControl.Next || ins.IsInvalid || ins.SegmentPrefix is Register.FS or Register.GS)
                break;

            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                && ins.Op1Kind == OpKind.Memory && ins.MemorySize.GetSize() == 8
                && ins.IsIPRelativeMemoryOperand)
            {
                var dstFull = ins.Op0Register.GetFullRegister();
                if (!overwritten.Contains(dstFull)
                    && dstFull is Register.RCX or Register.RDX or Register.R8 or Register.R9)
                {
                    var globalVa = ins.IPRelativeMemoryAddress;
                    var usage = app.LibCpp2IlContext.GetMethodGlobalByAddress(globalVa);
                    if (usage is { IsValid: true } && app.ResolveContextForMethod(usage) is { } mi)
                    {
                        var conv = new X64CallingConventionResolver();
                        var args = conv.ResolveForManaged(mi);
                        var miSlot = (mi.IsStatic ? 0 : 1) + mi.Parameters.Count;
                        if (miSlot < args.Length && args[miSlot] is ISIL.Register expectedReg
                            && expectedReg.Name == X86Utils.GetRegisterName(dstFull))
                        {
                            var origVa = mi.UnderlyingPointer;
                            if (origVa == 0 && mi is ConcreteGenericMethodAnalysisContext cgm)
                                origVa = Analysis.RuntimeGenericMethodResolution.Resolve(cgm.BaseMethodContext,
                                    cgm.TypeGenericParameters.ToArray(), cgm.MethodGenericParameters.ToArray())?.UnderlyingPointer ?? 0;
                            if (origVa != 0 && (origVa == targetVa
                                || Analysis.NativeOutlinedHelperRecovery.AreExactCfgDuplicatesCached(app, targetVa, origVa)))
                            {
                                resolved = mi;
                                return true;
                            }
                        }
                    }
                }
            }

            if (ins.Op0Kind == OpKind.Register)
                overwritten.Add(ins.Op0Register.GetFullRegister());
        }
        return false;
    }
}
