using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Verifies x64 Windows IL2CPP interface invoker thunks (0..4 managed args,
// dynamic or LTCG constant-folded slot/interface/argument, shared or duplicated
// tail-jump epilogue) anchored to the exported il2cpp_object_get_virtual_method API.
internal sealed class X86InterfaceInvoker
{
    internal enum ArgSourceKind { IncomingR9, IncomingXmm3, IncomingStack, Constant }

    internal sealed record ForwardedArg(
        ArgSourceKind SourceKind,
        int StackOffset,       // caller-relative offset >= 0x20 (for IncomingStack; thunk entryRsp + StackOffset + 8)
        int WidthBits,         // 8, 16, 32, or 64
        bool IsFloatingPoint,
        bool SignedExtend,
        long ConstantValue);

    internal sealed record Descriptor(
        ushort? ConstantSlot,          // null => dynamic 16-bit slot from incoming CX
        ulong ConstantInterfaceGlobal, // 0 => dynamic Il2CppClass* from incoming RDX
        IReadOnlyList<ForwardedArg> Arguments);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, X86InterfaceInvoker> Cache = new();
    private readonly Func<ulong, int, IReadOnlyList<Instruction>?> read;
    private readonly Func<ulong, IReadOnlyList<Instruction>?>? readExact;
    private readonly ulong slowLookup;
    private readonly ConcurrentDictionary<ulong, Descriptor?> descriptions = new();

    internal X86InterfaceInvoker(Func<ulong, int, IReadOnlyList<Instruction>?> read, ulong virtualMethodExport,
        Func<ulong, IReadOnlyList<Instruction>?>? readExact = null)
    {
        this.read = read;
        this.readExact = readExact;
        // The exported virtual-method API independently names this runtime
        // lookup, including variance, COM initialization and failure handling.
        // A similarly shaped arbitrary application call supplies no identity.
        if (read(virtualMethodExport, 5) is not [{ Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 } jump]
            || read(jump.NearBranchTarget, 241) is not { } api || Normalize(api) != X86InterfaceInvokerTemplates.VirtualMethodApi)
            return;
        var calls = api.Where(instruction => instruction.Mnemonic == Mnemonic.Call).ToArray();
        if (calls is not [{ Op0Kind: OpKind.NearBranch64 } lookup]
            || read(lookup.NearBranchTarget, 137) is not { } body || Normalize(body) != X86InterfaceInvokerTemplates.SlowLookup)
            return;
        slowLookup = lookup.NearBranchTarget;
    }

    internal static X86InterfaceInvoker ForApplication(ApplicationAnalysisContext app) => Cache.GetValue(app, context =>
    {
        if (context.Binary is not PE { is32Bit: false } pe || context.InstructionSet is not X86InstructionSet
            || context.MetadataVersion is < 27 or > 31.1f)
            return new((_, _) => null, 0);

        IReadOnlyList<Instruction>? Read(ulong address, int length)
        {
            if (address == 0 || length <= 0 || !pe.IsExceptionHandlerFree(address)
                || !pe.TryReadReadOnlyExecutableBytes(address, length, out _)
                || !pe.TryReadReadOnlyUnrelocatedBytes(address, length, out var bytes)) return null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
            var body = new List<Instruction>();
            while (decoder.IP < address + (ulong)length)
            {
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || instruction.NextIP > address + (ulong)length
                    || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix || instruction.HasLockPrefix
                    || instruction.SegmentPrefix is Register.FS or Register.GS) return null;
                body.Add(instruction);
            }
            return body;
        }

        IReadOnlyList<Instruction>? ReadExact(ulong address)
        {
            if (address == 0 || pe.GetRuntimeFunctionRange(address) is not var (start, end) || start != address) return null;
            var length = end > start ? (long)(end - start) : 0L;
            if (length is < 80 or > 256) return null;
            var body = Read(address, (int)length);
            return body is { Count: <= 72 } ? body : null;
        }

        return new(Read, pe.GetVirtualAddressOfExportedFunctionByName("il2cpp_object_get_virtual_method"), ReadExact);
    });

    internal bool IsInvoker(ulong address) =>
        Describe(address) is { ConstantSlot: null, ConstantInterfaceGlobal: 0, Arguments.Count: 0 };

    internal Descriptor? Describe(ulong address)
    {
        if (slowLookup == 0 || address == 0) return null;
        return descriptions.GetOrAdd(address, target =>
        {
            var body = readExact != null ? readExact(target) : read(target, 142);
            return body == null ? null : VerifyNormalTailCallInvoker(body, slowLookup);
        });
    }

    internal static Descriptor? VerifyNormalTailCallInvoker(IReadOnlyList<Instruction> body, ulong expectedSlowLookup)
    {
        if (expectedSlowLookup == 0 || body.Count is < 25 or > 72) return null;

        var indexByIp = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.IsInvalid || ins.HasLockPrefix || ins.HasXacquirePrefix || ins.HasXreleasePrefix
                || ins.SegmentPrefix is Register.FS or Register.GS) return null;
            indexByIp[ins.IP] = i;
        }

        // Step 1: Exact control-flow skeleton: 1 direct call == slowLookup, 3 conditional branches (jae, je, jb).
        var callIdx = -1;
        var condBranches = new List<int>(4);
        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            switch (ins.FlowControl)
            {
                case FlowControl.Call:
                    if (callIdx >= 0 || ins.Op0Kind != OpKind.NearBranch64 || ins.NearBranchTarget != expectedSlowLookup) return null;
                    callIdx = i;
                    break;
                case FlowControl.ConditionalBranch:
                    if (ins.Op0Kind != OpKind.NearBranch64) return null;
                    condBranches.Add(i);
                    break;
                case FlowControl.IndirectCall:
                case FlowControl.Return:
                case FlowControl.Interrupt:
                case FlowControl.Exception:
                    return null;
            }
        }

        if (callIdx < 0 || condBranches.Count != 3) return null;
        var jaeIdx = condBranches[0];
        var jeIdx = condBranches[1];
        var jbIdx = condBranches[2];
        if (!(jaeIdx > 0 && jaeIdx < jeIdx && jeIdx < jbIdx && jbIdx < callIdx)) return null;
        if (body[jaeIdx].Mnemonic != Mnemonic.Jae || body[jeIdx].Mnemonic != Mnemonic.Je || body[jbIdx].Mnemonic != Mnemonic.Jb) return null;

        if (!indexByIp.TryGetValue(body[jaeIdx].NearBranchTarget, out var slowStartIdx) || slowStartIdx != jbIdx + 1) return null;
        if (!indexByIp.TryGetValue(body[jbIdx].NearBranchTarget, out var loopHeadIdx) || !(loopHeadIdx > jaeIdx && loopHeadIdx < jeIdx)) return null;
        if (!indexByIp.TryGetValue(body[jeIdx].NearBranchTarget, out var fastIdx) || fastIdx <= callIdx) return null;

        // No unconditional jumps or indirect branches before callIdx.
        for (var i = 0; i < callIdx; i++)
            if (body[i].FlowControl is FlowControl.UnconditionalBranch or FlowControl.IndirectBranch) return null;

        // Step 2: Fast-path interface scan loop verification.
        if (!IsCmp16RegReg(body[jaeIdx - 1], out var idxReg, out var cntReg)) return null;
        if (!IsCmp16RegReg(body[jbIdx - 1], out var idxReg2, out var cntReg2) || idxReg2 != idxReg || cntReg2 != cntReg) return null;
        if (jbIdx - 2 != jeIdx + 1) return null;
        var incIns = body[jeIdx + 1];
        if (incIns.Mnemonic != Mnemonic.Inc || incIns.Op0Kind != OpKind.Register || incIns.Op0Register.GetSize() != 2
            || incIns.Op0Register.GetFullRegister() != idxReg) return null;

        // Pre-loop load between jaeIdx+1 and loopHeadIdx-1 (ignoring nops): exactly one `mov pairs64, [klass64 + 0xB0]`.
        Register pairsReg = Register.None, klassLoopReg = Register.None;
        for (var i = jaeIdx + 1; i < loopHeadIdx; i++)
        {
            if (body[i].Mnemonic == Mnemonic.Nop) continue;
            if (pairsReg != Register.None || !IsLoad64BaseDisp(body[i], 0xB0, out pairsReg, out klassLoopReg)) return null;
        }
        if (pairsReg == Register.None) return null;

        // Loop body loopHeadIdx..jeIdx-1: exactly 3 instructions: movzx tmp32, idx16; add tmp64, tmp64; cmp qword [pairs+tmp*8], iface64.
        if (jeIdx - loopHeadIdx != 3) return null;
        var l0 = body[loopHeadIdx];
        var l1 = body[loopHeadIdx + 1];
        var l2 = body[loopHeadIdx + 2];
        if (l0.Mnemonic != Mnemonic.Movzx || l0.Op0Kind != OpKind.Register || l0.Op0Register.GetSize() != 4
            || l0.Op1Kind != OpKind.Register || l0.Op1Register.GetSize() != 2 || l0.Op1Register.GetFullRegister() != idxReg)
            return null;
        var tmpReg = l0.Op0Register.GetFullRegister();
        if (l1.Mnemonic != Mnemonic.Add || l1.Op0Kind != OpKind.Register || l1.Op1Kind != OpKind.Register
            || l1.Op0Register != tmpReg || l1.Op1Register != tmpReg || l1.Op0Register.GetSize() != 8)
            return null;
        if (l2.Mnemonic != Mnemonic.Cmp || l2.Op0Kind != OpKind.Memory || l2.Op1Kind != OpKind.Register
            || l2.Op1Register.GetSize() != 8 || l2.MemorySize.GetSize() != 8
            || l2.MemoryBase != pairsReg || l2.MemoryIndex != tmpReg || l2.MemoryIndexScale != 8 || l2.MemoryDisplacement64 != 0)
            return null;
        var ifaceLoopReg = l2.Op1Register;

        // Pairwise distinctness of all 6 loop registers.
        var loopRegs = new HashSet<Register> { idxReg, cntReg, pairsReg, tmpReg, ifaceLoopReg, klassLoopReg };
        if (loopRegs.Count != 6 || loopRegs.Contains(Register.RSP)) return null;

        // Step 3: Symbolic execution of prologue (0 .. jaeIdx - 2).
        var env = Env.CreateInitial();
        for (var i = 0; i <= jaeIdx - 2; i++)
            if (!StepPrologueOrSlow(body[i], env)) return null;

        // Assert prologue post-conditions (strictly Normal mode: receiver == In(R8)).
        if (env.Get(idxReg) is not SymConst { Value: 0 }) return null;
        var receiverSym = new SymInReg(Register.R8, 64);
        var klassSym = new SymMem(receiverSym, 0, 64);
        if (!Equals(env.Get(klassLoopReg), klassSym)) return null;
        if (!Equals(env.Get(cntReg), new SymMem(klassSym, 0x12A, 16))) return null;

        var ifaceSym = env.Get(ifaceLoopReg);
        ulong constIfaceGlobal = 0;
        if (ifaceSym is SymInReg { Reg: Register.RDX, WidthBits: 64 })
        {
            constIfaceGlobal = 0;
        }
        else if (ifaceSym is SymRipGlobal { Address: var va } && va != 0)
        {
            constIfaceGlobal = va;
        }
        else return null;

        // Snapshot state before slow-path setup for fast-path verification.
        var preSlowEnv = env.Clone();

        // Step 4: Symbolic execution of slow-path setup (slowStartIdx .. callIdx - 1).
        // Invalidate loop-clobbered registers first.
        env.Set(idxReg, SymUnknown.Instance);
        env.Set(pairsReg, SymUnknown.Instance);
        env.Set(tmpReg, SymUnknown.Instance);
        for (var i = slowStartIdx; i < callIdx; i++)
            if (!StepPrologueOrSlow(body[i], env)) return null;

        // Verify Win64 stack alignment and 32B shadow space at slowLookup call.
        if (env.RspDelta > -0x20 || ((-env.RspDelta - 8) % 16) != 0) return null;
        if (!Equals(env.Get(Register.RCX), receiverSym)) return null;
        if (!Equals(env.Get(Register.RDX), ifaceSym)) return null;

        ushort? constSlot = null;
        var slowSlotSym = env.Get(Register.R8);
        if (slowSlotSym is SymZext16 { Inner: SymInReg { Reg: Register.RCX } })
        {
            constSlot = null;
        }
        else if (slowSlotSym is SymConst { Value: >= 0 and <= 0xFFFF } cSlot)
        {
            constSlot = (ushort)cSlot.Value;
        }
        else return null;

        // Step 5: Verify slow-path epilogue (callIdx + 1 .. fastIdx - 1).
        var slowEpiEnv = env.Clone();
        slowEpiEnv.ClobberVolatileAfterCall();
        slowEpiEnv.Set(Register.RAX, SymInvokeData.Instance);
        if (!VerifyTailJumpEpilogue(body, callIdx + 1, fastIdx - 1, slowEpiEnv, receiverSym, out var slowArgs))
            return null;

        // Step 6: Verify fast-path vtable address calculation (fastIdx .. body.Count - 1).
        // Start from preSlowEnv with idxReg and tmpReg explicitly invalidated!
        var fastEnv = preSlowEnv.Clone();
        fastEnv.Set(idxReg, SymUnknown.Instance);
        fastEnv.Set(tmpReg, SymUnknown.Instance);
        fastEnv.Set(pairsReg, SymPairs.Instance);

        if (fastIdx + 2 >= body.Count) return null;
        var f0 = body[fastIdx];
        var f1 = body[fastIdx + 1];
        if (f0.Mnemonic != Mnemonic.Movzx || f0.Op0Kind != OpKind.Register || f0.Op0Register.GetSize() != 4
            || f0.Op1Kind != OpKind.Register || f0.Op1Register.GetSize() != 2 || f0.Op1Register.GetFullRegister() != idxReg)
            return null;
        var fidxReg = f0.Op0Register.GetFullRegister();
        if (f1.Mnemonic != Mnemonic.Add || f1.Op0Kind != OpKind.Register || f1.Op1Kind != OpKind.Register
            || f1.Op0Register != fidxReg || f1.Op1Register != fidxReg || f1.Op0Register.GetSize() != 8)
            return null;
        fastEnv.Set(fidxReg, SymPairIdx2.Instance);

        var cur = fastIdx + 2;
        var reachedVtable = false;
        var sharedEpilogue = false;
        while (cur < body.Count)
        {
            var ins = body[cur];
            if (ins.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (ins.Op0Kind != OpKind.NearBranch64 || !indexByIp.TryGetValue(ins.NearBranchTarget, out var jmpTarget)
                    || jmpTarget != callIdx + 1 || cur != body.Count - 1)
                    return null;
                sharedEpilogue = true;
                break;
            }
            if (Equals(fastEnv.Get(Register.RAX), SymVtableEntry.Instance) && !IsFastCalcInstruction(ins, fastEnv, pairsReg, fidxReg, klassSym, constSlot))
            {
                reachedVtable = true;
                break;
            }
            if (!StepFastCalc(ins, fastEnv, pairsReg, fidxReg, klassSym, constSlot)) return null;
            cur++;
        }

        if (sharedEpilogue)
        {
            if (!Equals(fastEnv.Get(Register.RAX), SymVtableEntry.Instance)) return null;
            // Verify shared epilogue from the post-fast-path state too!
            fastEnv.Set(Register.RAX, SymInvokeData.Instance);
            if (!VerifyTailJumpEpilogue(body, callIdx + 1, fastIdx - 1, fastEnv, receiverSym, out var fastSharedArgs))
                return null;
            if (!SameForwardedArgs(slowArgs, fastSharedArgs)) return null;
        }
        else
        {
            if (!reachedVtable || !Equals(fastEnv.Get(Register.RAX), SymVtableEntry.Instance)) return null;
            fastEnv.Set(Register.RAX, SymInvokeData.Instance);
            if (!VerifyTailJumpEpilogue(body, cur, body.Count - 1, fastEnv, receiverSym, out var fastDupArgs))
                return null;
            if (!SameForwardedArgs(slowArgs, fastDupArgs)) return null;
        }

        return new Descriptor(constSlot, constIfaceGlobal, slowArgs);
    }

    private static bool StepPrologueOrSlow(Instruction ins, Env env)
    {
        if (ins.FlowControl != FlowControl.Next) return false;
        switch (ins.Mnemonic)
        {
            case Mnemonic.Nop:
                return true;
            case Mnemonic.Push:
                if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetSize() != 8 || ins.Op0Register == Register.RSP) return false;
                env.RspDelta -= 8;
                env.SetStack(env.RspDelta, env.Get(ins.Op0Register));
                return true;
            case Mnemonic.Sub:
                if (ins.Op0Kind != OpKind.Register || ins.Op0Register != Register.RSP || !ins.Op1Kind.IsImmediate()) return false;
                var subAmt = (long)ins.GetImmediate(1);
                if (subAmt is <= 0 or > 0x200) return false;
                env.RspDelta -= subAmt;
                return true;
            case Mnemonic.Xor:
                if (ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                    && ins.Op0Register == ins.Op1Register && ins.Op0Register.GetSize() is 4 or 8 && ins.Op0Register != Register.RSP)
                {
                    env.Set(ins.Op0Register.GetFullRegister(), new SymConst(0));
                    return true;
                }
                return false;
            case Mnemonic.Mov:
                return StepMovPrologueOrSlow(ins, env);
            case Mnemonic.Movzx:
                return StepMovzx(ins, env);
            case Mnemonic.Movss:
            case Mnemonic.Movsd:
            case Mnemonic.Movaps:
            case Mnemonic.Movups:
                return StepXmmMove(ins, env, allowCallerStack: false);
            default:
                return false;
        }
    }

    private static bool StepMovPrologueOrSlow(Instruction ins, Env env)
    {
        // Spill to home space [rsp+disp] (where entryRspOffset >= 8 and <= 0x20) or local frame (< 0).
        if (ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register && ins.Op1Register != Register.RSP)
        {
            if (ins.MemoryBase != Register.RSP || ins.MemoryIndex != Register.None) return false;
            var width = ins.MemorySize.GetSize() * 8;
            var entryOff = env.RspDelta + unchecked((long)ins.MemoryDisplacement64);
            // Never overwrite return address at entryOff == 0, and never write to caller stack args (> 0x20) in prologue.
            if (entryOff == 0 || entryOff > 0x20 || entryOff < env.RspDelta) return false;
            var val = NarrowIfNeeded(env.Get(ins.Op1Register.GetFullRegister()), width);
            env.SetStack(entryOff, val);
            return true;
        }
        if (ins.Op0Kind != OpKind.Register || ins.Op0Register == Register.RSP) return false;
        var dst = ins.Op0Register.GetFullRegister();
        var dstWidth = ins.Op0Register.GetSize() * 8;
        if (ins.Op1Kind == OpKind.Register)
        {
            if (ins.Op1Register == Register.RSP) return false;
            var src = env.Get(ins.Op1Register.GetFullRegister());
            env.Set(dst, NarrowIfNeeded(src, dstWidth));
            return true;
        }
        if (ins.Op1Kind.IsImmediate() && dstWidth is 32 or 64)
        {
            env.Set(dst, new SymConst(unchecked((long)ins.GetImmediate(1))));
            return true;
        }
        if (ins.Op1Kind == OpKind.Memory)
        {
            // RIP-relative 64-bit TypeInfo global load
            if (ins.IsIPRelativeMemoryOperand && dstWidth == 64 && ins.MemorySize.GetSize() == 8)
            {
                env.Set(dst, new SymRipGlobal(ins.IPRelativeMemoryAddress));
                return true;
            }
            // Receiver klass header load: mov r64, [receiver + 0]
            if (dstWidth == 64 && ins.MemorySize.GetSize() == 8 && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0
                && ins.MemoryBase != Register.None && ins.MemoryBase != Register.RSP)
            {
                var baseVal = env.Get(ins.MemoryBase);
                if (baseVal is SymInReg { Reg: Register.R8, WidthBits: 64 })
                {
                    env.Set(dst, new SymMem(baseVal, 0, 64));
                    return true;
                }
            }
            // Reload from own stack / caller stack
            if (ins.MemoryBase == Register.RSP && ins.MemoryIndex == Register.None)
            {
                var entryOff = env.RspDelta + unchecked((long)ins.MemoryDisplacement64);
                var memWidth = ins.MemorySize.GetSize() * 8;
                if (entryOff >= 0x28 && entryOff % 8 == 0)
                {
                    env.Set(dst, new SymInStack((int)(entryOff - 8), memWidth, false, false));
                    return true;
                }
                if (env.TryGetStack(entryOff, out var stored))
                {
                    env.Set(dst, NarrowIfNeeded(stored, memWidth));
                    return true;
                }
            }
        }
        return false;
    }

    private static bool StepMovzx(Instruction ins, Env env)
    {
        if (ins.Op0Kind != OpKind.Register || ins.Op0Register == Register.RSP) return false;
        var dst = ins.Op0Register.GetFullRegister();
        if (ins.Op1Kind == OpKind.Register)
        {
            var srcSize = ins.Op1Register.GetSize();
            var srcVal = env.Get(ins.Op1Register.GetFullRegister());
            if (srcSize == 2)
            {
                env.Set(dst, srcVal is SymZext16 or SymZext8 ? srcVal : new SymZext16(srcVal));
                return true;
            }
            if (srcSize == 1)
            {
                env.Set(dst, srcVal is SymZext8 ? srcVal : new SymZext8(srcVal));
                return true;
            }
            return false;
        }
        if (ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None)
        {
            // movzx r32, word ptr [klass + 0x12A]
            if (ins.MemorySize.GetSize() == 2 && ins.MemoryDisplacement64 == 0x12A && ins.MemoryBase != Register.None && ins.MemoryBase != Register.RSP)
            {
                var baseVal = env.Get(ins.MemoryBase);
                if (baseVal is SymMem { Offset: 0, WidthBits: 64 })
                {
                    env.Set(dst, new SymMem(baseVal, 0x12A, 16));
                    return true;
                }
            }
            // movzx r32, byte/word ptr [rsp + disp] from caller stack arg or saved home
            if (ins.MemoryBase == Register.RSP && ins.MemorySize.GetSize() is 1 or 2)
            {
                var entryOff = env.RspDelta + unchecked((long)ins.MemoryDisplacement64);
                var memWidth = ins.MemorySize.GetSize() * 8;
                if (entryOff >= 0x28 && entryOff % 8 == 0)
                {
                    env.Set(dst, new SymInStack((int)(entryOff - 8), memWidth, false, false));
                    return true;
                }
                if (env.TryGetStack(entryOff, out var stored))
                {
                    env.Set(dst, memWidth == 8 ? new SymZext8(stored) : new SymZext16(stored));
                    return true;
                }
            }
        }
        return false;
    }

    private static bool StepXmmMove(Instruction ins, Env env, bool allowCallerStack)
    {
        if (ins.Op0Kind == OpKind.Register && ins.Op0Register.IsXMM())
        {
            var dst = ins.Op0Register;
            if (ins.Op1Kind == OpKind.Register && ins.Op1Register.IsXMM())
            {
                env.SetXmm(dst, env.GetXmm(ins.Op1Register));
                return true;
            }
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryBase == Register.RSP && ins.MemoryIndex == Register.None)
            {
                var entryOff = env.RspDelta + unchecked((long)ins.MemoryDisplacement64);
                if (allowCallerStack && entryOff >= 0x28 && entryOff % 8 == 0 && ins.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd)
                {
                    env.SetXmm(dst, new SymInStack((int)(entryOff - 8), ins.Mnemonic == Mnemonic.Movss ? 32 : 64, true, false));
                    return true;
                }
                if (env.TryGetStack(entryOff, out var stored))
                {
                    env.SetXmm(dst, stored);
                    return true;
                }
            }
            return false;
        }
        if (ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register && ins.Op1Register.IsXMM()
            && ins.MemoryBase == Register.RSP && ins.MemoryIndex == Register.None)
        {
            var entryOff = env.RspDelta + unchecked((long)ins.MemoryDisplacement64);
            if (entryOff == 0 || entryOff < env.RspDelta) return false;
            if (!allowCallerStack && entryOff > 0x20) return false;
            env.SetStack(entryOff, env.GetXmm(ins.Op1Register));
            return true;
        }
        return false;
    }

    private static bool IsFastCalcInstruction(Instruction ins, Env env, Register pairsReg, Register fidxReg, SymVal klassSym, ushort? constSlot)
    {
        var probe = env.Clone();
        return StepFastCalc(ins, probe, pairsReg, fidxReg, klassSym, constSlot);
    }

    private static bool StepFastCalc(Instruction ins, Env env, Register pairsReg, Register fidxReg, SymVal klassSym, ushort? constSlot)
    {
        if (ins.FlowControl != FlowControl.Next) return false;
        switch (ins.Mnemonic)
        {
            case Mnemonic.Nop:
                return true;
            case Mnemonic.Mov:
                // mov r32, dword ptr [pairs + fidx*8 + 8] -> SymEntryOff
                if (ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 4 && ins.Op1Kind == OpKind.Memory
                    && ins.MemorySize.GetSize() == 4 && ins.MemoryBase == pairsReg && ins.MemoryIndex == fidxReg
                    && ins.MemoryIndexScale == 8 && ins.MemoryDisplacement64 == 8)
                {
                    env.Set(ins.Op0Register.GetFullRegister(), SymEntryOff.Instance);
                    return true;
                }
                // Interleaved pure register copy (e.g. mov rcx, rbx in 0x180002AB0 / 0x18002ED00)
                if (ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                    && ins.Op0Register != Register.RSP && ins.Op1Register != Register.RSP)
                {
                    env.Set(ins.Op0Register.GetFullRegister(), NarrowIfNeeded(env.Get(ins.Op1Register.GetFullRegister()), ins.Op0Register.GetSize() * 8));
                    return true;
                }
                return false;
            case Mnemonic.Movsxd:
                if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetSize() != 8) return false;
                if (ins.Op1Kind == OpKind.Memory && constSlot == 0
                    && ins.MemorySize.GetSize() == 4 && ins.MemoryBase == pairsReg && ins.MemoryIndex == fidxReg
                    && ins.MemoryIndexScale == 8 && ins.MemoryDisplacement64 == 8)
                {
                    env.Set(ins.Op0Register, SymSextSlotIdx.Instance);
                    return true;
                }
                if (ins.Op1Kind == OpKind.Register && ins.Op1Register.GetSize() == 4)
                {
                    var v = env.Get(ins.Op1Register.GetFullRegister());
                    if (v is SymEntryOffPlusSlot || (constSlot == 0 && v is SymEntryOff))
                    {
                        env.Set(ins.Op0Register, SymSextSlotIdx.Instance);
                        return true;
                    }
                }
                return false;
            case Mnemonic.Movzx:
                return StepMovzx(ins, env);
            case Mnemonic.Inc:
                if (constSlot == 1 && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 4
                    && env.Get(ins.Op0Register.GetFullRegister()) is SymEntryOff)
                {
                    env.Set(ins.Op0Register.GetFullRegister(), SymEntryOffPlusSlot.Instance);
                    return true;
                }
                return false;
            case Mnemonic.Cdqe:
                if (env.Get(Register.RAX) is SymEntryOffPlusSlot || (constSlot == 0 && env.Get(Register.RAX) is SymEntryOff))
                {
                    env.Set(Register.RAX, SymSextSlotIdx.Instance);
                    return true;
                }
                return false;
            case Mnemonic.Shl:
                if (ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 8 && ins.Op1Kind.IsImmediate()
                    && ins.GetImmediate(1) == 4 && env.Get(ins.Op0Register) is SymSextSlotIdx)
                {
                    env.Set(ins.Op0Register, SymByteOff.Instance);
                    return true;
                }
                return false;
            case Mnemonic.Lea:
                if (ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 8 && ins.Op1Kind == OpKind.Memory
                    && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0x138
                    && ins.MemoryBase != Register.None && Equals(env.Get(ins.MemoryBase), klassSym))
                {
                    env.Set(ins.Op0Register, SymVtableBase.Instance);
                    return true;
                }
                return false;
            case Mnemonic.Add:
                if (ins.Op0Kind != OpKind.Register || ins.Op0Register == Register.RSP) return false;
                var dstReg = ins.Op0Register.GetFullRegister();
                var dstVal = env.Get(dstReg);
                // 32-bit slot addition: EntryOff + slotSpec -> EntryOffPlusSlot
                if (ins.Op0Register.GetSize() == 4)
                {
                    if (ins.Op1Kind.IsImmediate() && constSlot != null)
                    {
                        var imm = ins.GetImmediate(1);
                        if (imm == constSlot.Value && dstVal is SymEntryOff)
                        {
                            env.Set(dstReg, SymEntryOffPlusSlot.Instance);
                            return true;
                        }
                    }
                    else if (ins.Op1Kind == OpKind.Register && ins.Op1Register.GetSize() == 4)
                    {
                        var rhsVal = env.Get(ins.Op1Register.GetFullRegister());
                        if (constSlot == null)
                        {
                            var isDynSlotL = dstVal is SymZext16 { Inner: SymInReg { Reg: Register.RCX } };
                            var isDynSlotR = rhsVal is SymZext16 { Inner: SymInReg { Reg: Register.RCX } };
                            if ((dstVal is SymEntryOff && isDynSlotR) || (rhsVal is SymEntryOff && isDynSlotL))
                            {
                                env.Set(dstReg, SymEntryOffPlusSlot.Instance);
                                return true;
                            }
                        }
                        else if ((dstVal is SymEntryOff && rhsVal is SymConst c1 && c1.Value == constSlot.Value)
                            || (rhsVal is SymEntryOff && dstVal is SymConst c2 && c2.Value == constSlot.Value))
                        {
                            env.Set(dstReg, SymEntryOffPlusSlot.Instance);
                            return true;
                        }
                    }
                    return false;
                }
                // 64-bit address additions: ByteOff + 0x138 -> ByteOffPlus138; ByteOffPlus138 + klass -> VtableEntry; VtableBase + ByteOff -> VtableEntry
                if (ins.Op0Register.GetSize() == 8)
                {
                    if (ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x138 && dstVal is SymByteOff)
                    {
                        env.Set(dstReg, SymByteOffPlus138.Instance);
                        return true;
                    }
                    if (ins.Op1Kind == OpKind.Register && ins.Op1Register.GetSize() == 8)
                    {
                        var rhsVal = env.Get(ins.Op1Register);
                        if ((dstVal is SymByteOffPlus138 && Equals(rhsVal, klassSym))
                            || (Equals(dstVal, klassSym) && rhsVal is SymByteOffPlus138)
                            || (dstVal is SymVtableBase && rhsVal is SymByteOff)
                            || (dstVal is SymByteOff && rhsVal is SymVtableBase))
                        {
                            env.Set(dstReg, SymVtableEntry.Instance);
                            return true;
                        }
                    }
                }
                return false;
            default:
                return false;
        }
    }

    private static bool VerifyTailJumpEpilogue(IReadOnlyList<Instruction> body, int start, int end, Env env,
        SymVal receiverSym, out List<ForwardedArg> forwarded)
    {
        forwarded = [];
        if (start > end) return false;
        var invokeData = SymInvokeData.Instance;
        var methodPtrSym = new SymMem(invokeData, 0, 64);
        var methodInfoSym = new SymMem(invokeData, 8, 64);

        for (var i = start; i < end; i++)
        {
            var ins = body[i];
            if (ins.FlowControl != FlowControl.Next) return false;
            switch (ins.Mnemonic)
            {
                case Mnemonic.Nop:
                    break;
                case Mnemonic.Add:
                    if (ins.Op0Kind != OpKind.Register || ins.Op0Register != Register.RSP || !ins.Op1Kind.IsImmediate()) return false;
                    var amt = (long)ins.GetImmediate(1);
                    if (amt is <= 0 or > 0x200) return false;
                    env.RspDelta += amt;
                    break;
                case Mnemonic.Pop:
                    if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetSize() != 8 || ins.Op0Register == Register.RSP) return false;
                    if (!env.TryGetStack(env.RspDelta, out var popped)) return false;
                    env.Set(ins.Op0Register, popped);
                    env.RspDelta += 8;
                    break;
                case Mnemonic.Xor:
                    if (ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                        && ins.Op0Register == ins.Op1Register && ins.Op0Register.GetSize() is 4 or 8 && ins.Op0Register != Register.RSP)
                    {
                        env.Set(ins.Op0Register.GetFullRegister(), new SymConst(0));
                        break;
                    }
                    return false;
                case Mnemonic.Movzx:
                    if (!StepMovzx(ins, env)) return false;
                    break;
                case Mnemonic.Movss:
                case Mnemonic.Movsd:
                case Mnemonic.Movaps:
                case Mnemonic.Movups:
                    if (!StepXmmMove(ins, env, allowCallerStack: true)) return false;
                    break;
                case Mnemonic.Mov:
                    if (!StepMovEpilogue(ins, env, invokeData, methodPtrSym, methodInfoSym)) return false;
                    break;
                default:
                    return false;
            }
        }

        // Terminal instruction must be indirect tail jump to Mem(InvokeData, 0).
        var term = body[end];
        if (term.Mnemonic != Mnemonic.Jmp || term.FlowControl != FlowControl.IndirectBranch) return false;
        SymVal jumpTarget;
        if (term.Op0Kind == OpKind.Register && term.Op0Register.GetSize() == 8)
            jumpTarget = env.Get(term.Op0Register);
        else if (term.Op0Kind == OpKind.Memory && term.MemoryIndex == Register.None && term.MemoryDisplacement64 == 0
            && term.MemorySize.GetSize() == 8 && term.MemoryBase != Register.None
            && Equals(env.Get(term.MemoryBase), invokeData))
            jumpTarget = methodPtrSym;
        else return false;

        if (!Equals(jumpTarget, methodPtrSym)) return false;

        // Stack balance and all callee-saved registers restored.
        if (env.RspDelta != 0) return false;
        foreach (var saved in NonVolatileGprs)
            if (!Equals(env.Get(saved), new SymInReg(saved, 64))) return false;
        foreach (var savedXmm in NonVolatileXmms)
            if (!Equals(env.GetXmm(savedXmm), new SymInReg(savedXmm, 128))) return false;

        // Outgoing RCX must be receiver.
        if (!Equals(env.Get(Register.RCX), receiverSym)) return false;

        // Find where MethodInfo* (Mem(InvokeData, 8)) was placed: slot N in {0=RDX, 1=R8, 2=R9, 3=stack+0x28, 4=stack+0x30}.
        int managedArgCount = -1;
        if (Equals(env.Get(Register.RDX), methodInfoSym)) managedArgCount = 0;
        else if (Equals(env.Get(Register.R8), methodInfoSym)) managedArgCount = 1;
        else if (Equals(env.Get(Register.R9), methodInfoSym)) managedArgCount = 2;
        else if (env.TryGetStack(0x28, out var s28) && Equals(s28, methodInfoSym)) managedArgCount = 3;
        else if (env.TryGetStack(0x30, out var s30) && Equals(s30, methodInfoSym)) managedArgCount = 4;
        if (managedArgCount < 0) return false;

        // Extract and verify each forwarded managed parameter 0 .. managedArgCount - 1.
        for (var p = 0; p < managedArgCount; p++)
        {
            if (!TryExtractOutgoingArg(env, p, out var arg)) return false;
            forwarded.Add(arg);
        }
        return true;
    }

    private static bool StepMovEpilogue(Instruction ins, Env env, SymVal invokeData, SymVal methodPtrSym, SymVal methodInfoSym)
    {
        if (ins.Op0Kind == OpKind.Memory && ins.MemoryBase == Register.RSP && ins.MemoryIndex == Register.None)
        {
            var entryOff = env.RspDelta + unchecked((long)ins.MemoryDisplacement64);
            // Allow writing to caller stack arg area (>= 0x28, 8-byte aligned) ONLY. Never [entryRsp+0].
            if (entryOff < 0x28 || entryOff % 8 != 0) return false;
            var width = ins.MemorySize.GetSize() * 8;
            if (ins.Op1Kind == OpKind.Register && ins.Op1Register != Register.RSP)
            {
                env.SetStack(entryOff, NarrowIfNeeded(env.Get(ins.Op1Register.GetFullRegister()), width));
                return true;
            }
            if (ins.Op1Kind.IsImmediate() && width is 32 or 64)
            {
                env.SetStack(entryOff, new SymStackConst(unchecked((long)ins.GetImmediate(1)), width));
                return true;
            }
            return false;
        }
        if (ins.Op0Kind != OpKind.Register || ins.Op0Register == Register.RSP) return false;
        var dst = ins.Op0Register.GetFullRegister();
        var dstWidth = ins.Op0Register.GetSize() * 8;

        if (ins.Op1Kind == OpKind.Register && ins.Op1Register != Register.RSP)
        {
            env.Set(dst, NarrowIfNeeded(env.Get(ins.Op1Register.GetFullRegister()), dstWidth));
            return true;
        }
        if (ins.Op1Kind.IsImmediate() && dstWidth is 32 or 64)
        {
            env.Set(dst, new SymConst(unchecked((long)ins.GetImmediate(1))));
            return true;
        }
        if (ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None)
        {
            // [rax + 0] or [rax + 8] where rax == InvokeData
            if (dstWidth == 64 && ins.MemorySize.GetSize() == 8 && ins.MemoryBase != Register.None
                && Equals(env.Get(ins.MemoryBase), invokeData) && ins.MemoryDisplacement64 is 0 or 8)
            {
                env.Set(dst, ins.MemoryDisplacement64 == 0 ? methodPtrSym : methodInfoSym);
                return true;
            }
            // Stack reload: own saved register or caller stack argument
            if (ins.MemoryBase == Register.RSP)
            {
                var entryOff = env.RspDelta + unchecked((long)ins.MemoryDisplacement64);
                var memWidth = ins.MemorySize.GetSize() * 8;
                if (env.TryGetStack(entryOff, out var stored))
                {
                    env.Set(dst, NarrowIfNeeded(stored, memWidth));
                    return true;
                }
                if (entryOff >= 0x28 && entryOff % 8 == 0 && memWidth is 8 or 16 or 32 or 64)
                {
                    env.Set(dst, new SymInStack((int)(entryOff - 8), memWidth, false, false));
                    return true;
                }
            }
        }
        return false;
    }

    private static bool TryExtractOutgoingArg(Env env, int paramIndex, out ForwardedArg arg)
    {
        arg = null!;
        // Outgoing managed parameter index p occupies ABI slot (p + 1) because slot 0 is `this` (RCX).
        // Slot 1: RDX / XMM1, Slot 2: R8 / XMM2, Slot 3: R9 / XMM3, Slot 4: Stack(+0x28).
        if (paramIndex < 3)
        {
            var gpr = paramIndex switch { 0 => Register.RDX, 1 => Register.R8, _ => Register.R9 };
            var xmm = paramIndex switch { 0 => Register.XMM1, 1 => Register.XMM2, _ => Register.XMM3 };
            var xmmVal = env.GetXmm(xmm);
            if (xmmVal is SymInStack { IsFloatingPoint: true } fStack)
            {
                arg = new ForwardedArg(ArgSourceKind.IncomingStack, fStack.CallerStackOffset, fStack.WidthBits, true, false, 0);
                return true;
            }
            // Incoming XMM3 is arg0 and can only reach outgoing param0 (XMM1) or param1 (XMM2) via an
            // explicit move; untouched XMM3 on the fast path must not misclassify outgoing param2 (R9).
            if (xmm != Register.XMM3 && xmmVal is SymInReg { Reg: Register.XMM3 })
            {
                arg = new ForwardedArg(ArgSourceKind.IncomingXmm3, 0, 64, true, false, 0);
                return true;
            }
            return TryInterpretScalarSym(env.Get(gpr), out arg);
        }
        if (paramIndex == 3)
        {
            if (env.TryGetStack(0x28, out var stackVal))
                return TryInterpretScalarSym(stackVal, out arg);
            return false;
        }
        return false;
    }

    private static bool TryInterpretScalarSym(SymVal val, out ForwardedArg arg)
    {
        arg = null!;
        switch (val)
        {
            case SymInReg { Reg: Register.R9, WidthBits: var w }:
                arg = new ForwardedArg(ArgSourceKind.IncomingR9, 0, w, false, false, 0);
                return true;
            case SymZext8 { Inner: SymInReg { Reg: Register.R9 } }:
                arg = new ForwardedArg(ArgSourceKind.IncomingR9, 0, 8, false, false, 0);
                return true;
            case SymZext16 { Inner: SymInReg { Reg: Register.R9 } }:
                arg = new ForwardedArg(ArgSourceKind.IncomingR9, 0, 16, false, false, 0);
                return true;
            case SymInStack s:
                arg = new ForwardedArg(ArgSourceKind.IncomingStack, s.CallerStackOffset, s.WidthBits, s.IsFloatingPoint, s.SignExtend, 0);
                return true;
            case SymZext8 { Inner: SymInStack s }:
                arg = new ForwardedArg(ArgSourceKind.IncomingStack, s.CallerStackOffset, 8, false, false, 0);
                return true;
            case SymZext16 { Inner: SymInStack s }:
                arg = new ForwardedArg(ArgSourceKind.IncomingStack, s.CallerStackOffset, 16, false, false, 0);
                return true;
            case SymConst c:
                arg = new ForwardedArg(ArgSourceKind.Constant, 0, 64, false, false, c.Value);
                return true;
            case SymStackConst sc:
                arg = new ForwardedArg(ArgSourceKind.Constant, 0, sc.WidthBits, false, false, sc.Value);
                return true;
            default:
                return false;
        }
    }

    private static bool SameForwardedArgs(IReadOnlyList<ForwardedArg> a, IReadOnlyList<ForwardedArg> b) =>
        a.Count == b.Count && a.Zip(b, (x, y) => x == y).All(eq => eq);

    private static SymVal NarrowIfNeeded(SymVal val, int widthBits) => (val, widthBits) switch
    {
        (SymInReg r, < 64) => new SymInReg(r.Reg, Math.Min(r.WidthBits, widthBits)),
        (SymInStack s, < 64) => s with { WidthBits = Math.Min(s.WidthBits, widthBits) },
        _ => val,
    };

    private static bool IsCmp16RegReg(Instruction ins, out Register left, out Register right)
    {
        left = Register.None; right = Register.None;
        if (ins.Mnemonic != Mnemonic.Cmp || ins.Op0Kind != OpKind.Register || ins.Op1Kind != OpKind.Register
            || ins.Op0Register.GetSize() != 2 || ins.Op1Register.GetSize() != 2) return false;
        left = ins.Op0Register.GetFullRegister();
        right = ins.Op1Register.GetFullRegister();
        return left != right;
    }

    private static bool IsLoad64BaseDisp(Instruction ins, ulong disp, out Register dst, out Register baseReg)
    {
        dst = Register.None; baseReg = Register.None;
        if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Register || ins.Op0Register.GetSize() != 8
            || ins.Op1Kind != OpKind.Memory || ins.MemorySize.GetSize() != 8 || ins.MemoryIndex != Register.None
            || ins.MemoryDisplacement64 != disp || ins.MemoryBase is Register.None or Register.RSP) return false;
        dst = ins.Op0Register;
        baseReg = ins.MemoryBase;
        return true;
    }

    private static readonly Register[] NonVolatileGprs = [Register.RBX, Register.RBP, Register.RSI, Register.RDI, Register.R12, Register.R13, Register.R14, Register.R15];
    private static readonly Register[] VolatileGprs = [Register.RAX, Register.RCX, Register.RDX, Register.R8, Register.R9, Register.R10, Register.R11];
    private static readonly Register[] NonVolatileXmms = [Register.XMM6, Register.XMM7, Register.XMM8, Register.XMM9, Register.XMM10, Register.XMM11, Register.XMM12, Register.XMM13, Register.XMM14, Register.XMM15];
    private static readonly Register[] VolatileXmms = [Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3, Register.XMM4, Register.XMM5];

    private abstract record SymVal;
    private sealed record SymUnknown : SymVal { internal static readonly SymUnknown Instance = new(); }
    private sealed record SymInReg(Register Reg, int WidthBits) : SymVal;
    private sealed record SymInStack(int CallerStackOffset, int WidthBits, bool IsFloatingPoint, bool SignExtend) : SymVal;
    private sealed record SymConst(long Value) : SymVal;
    private sealed record SymStackConst(long Value, int WidthBits) : SymVal;
    private sealed record SymRipGlobal(ulong Address) : SymVal;
    private sealed record SymMem(SymVal Base, long Offset, int WidthBits) : SymVal;
    private sealed record SymZext8(SymVal Inner) : SymVal;
    private sealed record SymZext16(SymVal Inner) : SymVal;
    private sealed record SymPairs : SymVal { internal static readonly SymPairs Instance = new(); }
    private sealed record SymPairIdx2 : SymVal { internal static readonly SymPairIdx2 Instance = new(); }
    private sealed record SymEntryOff : SymVal { internal static readonly SymEntryOff Instance = new(); }
    private sealed record SymEntryOffPlusSlot : SymVal { internal static readonly SymEntryOffPlusSlot Instance = new(); }
    private sealed record SymSextSlotIdx : SymVal { internal static readonly SymSextSlotIdx Instance = new(); }
    private sealed record SymByteOff : SymVal { internal static readonly SymByteOff Instance = new(); }
    private sealed record SymByteOffPlus138 : SymVal { internal static readonly SymByteOffPlus138 Instance = new(); }
    private sealed record SymVtableBase : SymVal { internal static readonly SymVtableBase Instance = new(); }
    private sealed record SymVtableEntry : SymVal { internal static readonly SymVtableEntry Instance = new(); }
    private sealed record SymInvokeData : SymVal { internal static readonly SymInvokeData Instance = new(); }

    private sealed class Env
    {
        internal long RspDelta;
        private readonly Dictionary<Register, SymVal> gprs;
        private readonly Dictionary<Register, SymVal> xmms;
        private readonly Dictionary<long, SymVal> stack;

        private Env(long rspDelta, Dictionary<Register, SymVal> gprs, Dictionary<Register, SymVal> xmms, Dictionary<long, SymVal> stack)
        {
            RspDelta = rspDelta;
            this.gprs = gprs;
            this.xmms = xmms;
            this.stack = stack;
        }

        internal static Env CreateInitial()
        {
            var g = new Dictionary<Register, SymVal>();
            foreach (var r in VolatileGprs.Concat(NonVolatileGprs))
                g[r] = new SymInReg(r, 64);
            var x = new Dictionary<Register, SymVal>();
            foreach (var r in VolatileXmms.Concat(NonVolatileXmms))
                x[r] = new SymInReg(r, 128);
            return new Env(0, g, x, new Dictionary<long, SymVal>());
        }

        internal Env Clone() => new(RspDelta, new Dictionary<Register, SymVal>(gprs), new Dictionary<Register, SymVal>(xmms), new Dictionary<long, SymVal>(stack));
        internal SymVal Get(Register r) => gprs.TryGetValue(r, out var v) ? v : SymUnknown.Instance;
        internal void Set(Register r, SymVal v) => gprs[r] = v;
        internal SymVal GetXmm(Register r) => xmms.TryGetValue(r, out var v) ? v : SymUnknown.Instance;
        internal void SetXmm(Register r, SymVal v) => xmms[r] = v;
        internal bool TryGetStack(long entryOff, out SymVal v) => stack.TryGetValue(entryOff, out v!);
        internal void SetStack(long entryOff, SymVal v) => stack[entryOff] = v;

        internal void ClobberVolatileAfterCall()
        {
            foreach (var r in VolatileGprs) gprs[r] = SymUnknown.Instance;
            foreach (var r in VolatileXmms) xmms[r] = SymUnknown.Instance;
        }
    }

    internal static string Normalize(IReadOnlyList<Instruction> body)
    {
        if (body.Count == 0) return "";
        return string.Join("\n", body.Select(instruction =>
        {
            if (instruction.IsIPRelativeMemoryOperand) instruction.MemoryDisplacement64 = 0;
            if (instruction.Mnemonic == Mnemonic.Call && instruction.Op0Kind == OpKind.NearBranch64) instruction.NearBranch64 = 0;
            else if (instruction.Op0Kind == OpKind.NearBranch64) instruction.NearBranch64 -= body[0].IP;
            return X86InstructionSet.FormatInstruction(instruction);
        }));
    }
}
