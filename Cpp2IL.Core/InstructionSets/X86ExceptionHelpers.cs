using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86ExceptionHelpers
{
    internal sealed record Functions(ulong CorlibSlot, ISet<ulong> ClassFromName, ISet<ulong> ObjectNew,
        ISet<ulong> InitializeObject, ISet<ulong> Raise,
        ISet<ulong>? FromNameMsg = null, ISet<ulong>? ArgumentNullFactory = null,
        (ulong WrapperCtor, ulong ThrowInfo, ulong CxxThrow)? RethrowTriple = null);

    internal enum MessageFactoryKind { ExceptionMessage, ArgumentNullParamName, ArgumentParamAndMessage }
    internal sealed record MessageFactory(string FullTypeName, MessageFactoryKind Kind, long ParamNameOffset = 0);
    internal sealed record FixedMessageFactory(string FullTypeName, string Message, long MessageFieldOffset);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Functions> Cache = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, string?>> DefaultFactories = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MessageFactory?>> MessageFactories = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, FixedMessageFactory?>> FixedMessageFactories = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, bool>> InvalidCastRaisers = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, bool>> NonNullAllocations = new();

    internal static string? GetThrownType(ApplicationAnalysisContext app, ulong address)
    {
        if (!Supported(app)) return null;
        return FindThrownType(address, Cache.GetValue(app, FindFunctions), target => ReadBody(app, target), target => ReadString(app, target));
    }

    internal static bool IsPureRaiser(ApplicationAnalysisContext app, ulong address)
    {
        if (!Supported(app)) return false;
        var funcs = Cache.GetValue(app, FindFunctions);
        return ProvePureRaiser(address, funcs.Raise, target => ReadBody(app, target), funcs.RethrowTriple);
    }

    internal sealed record StackReset(long TraceOffset, long StringOffset);

    internal static StackReset? GetStackResetRaiser(ApplicationAnalysisContext app, ulong address) => Supported(app)
        ? FindStackResetRaiser(address, Cache.GetValue(app, FindFunctions).Raise, target => ReadBody(app, target)) : null;

    internal static StackReset? FindStackResetRaiser(ulong address, ISet<ulong> raisers,
        Func<ulong, IReadOnlyList<Instruction>?> readBody)
    {
        var visited = new HashSet<ulong>();
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) { address = body[0].NearBranchTarget; continue; }
            if (body is { Count: 3 } && Stack(body[0], Mnemonic.Sub, 0x28)
                && Direct(body[1], Mnemonic.Call) && body[2].Code == Code.Int3)
            { address = body[1].NearBranchTarget; continue; }
            if (body is not { Count: 9 } || !Stack(body[0], Mnemonic.Sub, 0x28)
                || !Move(body[1], Register.RAX, Register.RCX)
                || body[2].Code != Code.Add_rm64_imm8 || body[2].Op0Kind != OpKind.Register
                || body[2].Op0Register != Register.RCX || body[2].Immediate8to64 <= 0
                || !Direct(body[3], Mnemonic.Call) || !ZeroStore(readBody(body[3].NearBranchTarget))
                || body[4].Code != Code.Lea_r64_m || body[4].Op0Register != Register.RCX
                || body[4].MemoryDisplacement64 is 0 or > int.MaxValue
                || !PlainMemory(body[4], Register.RAX, (long)body[4].MemoryDisplacement64)
                || !Direct(body[5], Mnemonic.Call) || !ZeroStore(readBody(body[5].NearBranchTarget))
                || !Move(body[6], Register.RCX, Register.RAX) || !Direct(body[7], Mnemonic.Call)
                || !ProvePureRaiser(body[7].NearBranchTarget, raisers, readBody) || body[8].Code != Code.Int3) return null;
            return new StackReset(body[2].Immediate8to64, (long)body[4].MemoryDisplacement64);
        }
        return null;

        static bool ZeroStore(IReadOnlyList<Instruction>? body) => body is { Count: 2 }
            && body[0].Code == Code.Mov_rm64_imm32 && body[0].Op0Kind == OpKind.Memory
            && PlainMemory(body[0], Register.RCX, 0) && body[0].Immediate32to64 == 0 && body[1].Code == Code.Retnq;
    }

    internal static string? GetDefaultFactoryType(ApplicationAnalysisContext app, ulong address) => Supported(app)
        ? DefaultFactories.GetValue(app, _ => new()).GetOrAdd(address, target =>
            FindDefaultFactoryType(target, Cache.GetValue(app, FindFunctions), entry => ReadBody(app, entry), entry => ReadString(app, entry))) : null;

    internal static MessageFactory? GetMessageFactory(ApplicationAnalysisContext app, ulong address) => Supported(app)
        ? MessageFactories.GetValue(app, _ => new()).GetOrAdd(address, target =>
            FindMessageFactory(target, Cache.GetValue(app, FindFunctions), entry => ReadBody(app, entry), entry => ReadString(app, entry))) : null;

    internal static FixedMessageFactory? GetFixedMessageFactory(ApplicationAnalysisContext app, ulong address) => Supported(app)
        ? FixedMessageFactories.GetValue(app, _ => new()).GetOrAdd(address, target =>
            FindFixedMessageFactory(app, target, Cache.GetValue(app, FindFunctions))) : null;

    // Structurally proves a zero-argument fixed-message exception factory (e.g. il2cpp_codegen_get_overflow_exception):
    //   mov rbx, [corlibSlot]; ... lea r8d, [rdi+len]; lea rdx, [msgAscii]; call utf8ToUtf16;
    //   ... lea r8, [typeName]; lea rdx, [ns]; mov rcx, rbx; call ClassFromName;
    //   mov rcx, rax; call ObjectNew; mov rdi, rax; xor edx, edx; mov rcx, rax; call InitializeObject;
    //   ... lea r8, [rdi+msgOff]; mov [r8], rbx; ... ret
    private static FixedMessageFactory? FindFixedMessageFactory(ApplicationAnalysisContext app, ulong address, Functions functions)
    {
        if (functions.CorlibSlot == 0 || functions.ClassFromName.Count == 0 || functions.ObjectNew.Count == 0 || functions.InitializeObject.Count == 0)
            return null;
        if (app.Binary is not PE { is32Bit: false } pe)
            return null;
        // Follow up to 4 leading direct jmp thunks without ever walking past Int3/Ret/Jmp into an adjacent function!
        var seenThunks = new HashSet<ulong>();
        while (address != 0 && seenThunks.Count < 4 && seenThunks.Add(address))
        {
            var head = ReadBody(app, address);
            if (head is { Count: 1 } && Direct(head[0], Mnemonic.Jmp))
            {
                address = head[0].NearBranchTarget;
                continue;
            }
            break;
        }
        if (!pe.TryReadReadOnlyExecutableBytes(address, 512, out var bytes) || bytes.Length < 160)
            return null;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var endIp = address + (ulong)bytes.Length;

        var sawCorlib = false;
        ulong msgVa = 0;
        long msgLen = -1;
        ulong nsVa = 0;
        ulong nameVa = 0;
        var sawClassFromName = false;
        var sawObjectNew = false;
        var sawInitObj = false;
        long msgFieldOff = -1;

        for (var i = 0; i < 120 && decoder.IP < endIp; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid || ins.Mnemonic is Mnemonic.Int3 or Mnemonic.Ud2) return null;
            if (ins.FlowControl == FlowControl.UnconditionalBranch
                && (ins.Op0Kind != OpKind.NearBranch64 || ins.NearBranchTarget < address || ins.NearBranchTarget >= endIp))
                return null;
            if (ins.FlowControl == FlowControl.IndirectBranch) return null;

            if (RipLoad(ins, Register.RBX) && ins.IPRelativeMemoryAddress == functions.CorlibSlot)
                sawCorlib = true;

            if (!sawClassFromName && ins.Code == Code.Lea_r32_m && ins.Op0Register == Register.R8D
                && ins.MemoryBase == Register.RDI && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 is > 0 and < 512)
                msgLen = (long)ins.MemoryDisplacement64;

            if (!sawClassFromName && RipLea(ins, Register.RDX))
            {
                if (msgVa == 0 && msgLen > 0) msgVa = ins.IPRelativeMemoryAddress;
                else nsVa = ins.IPRelativeMemoryAddress;
            }
            if (!sawClassFromName && RipLea(ins, Register.R8))
                nameVa = ins.IPRelativeMemoryAddress;

            if (Call(ins, functions.ClassFromName)) sawClassFromName = true;
            else if (sawClassFromName && Call(ins, functions.ObjectNew)) sawObjectNew = true;
            else if (sawObjectNew && Call(ins, functions.InitializeObject)) sawInitObj = true;

            if (sawInitObj && ins.Code == Code.Lea_r64_m && ins.Op0Register == Register.R8
                && ins.MemoryBase == Register.RDI && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 is >= 8 and <= 64)
                msgFieldOff = (long)ins.MemoryDisplacement64;

            if (ins.Mnemonic == Mnemonic.Ret)
                break;
        }

        if (!sawCorlib || !sawClassFromName || !sawObjectNew || !sawInitObj || msgVa == 0 || nsVa == 0 || nameVa == 0 || msgFieldOff <= 0)
            return null;

        var ns = ReadString(app, nsVa);
        var name = ReadString(app, nameVa);
        if (ns != "System" || name?.EndsWith("Exception", StringComparison.Ordinal) != true)
            return null;
        var msg = ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(app, msgVa, 512);
        if (msg == null || msg.Length != msgLen)
            return null;
        return new FixedMessageFactory(ns + "." + name, msg, msgFieldOff);
    }

    internal static MessageFactory? FindMessageFactory(ulong address, Functions functions,
        Func<ulong, IReadOnlyList<Instruction>?> readBody, Func<ulong, string?> readString)
    {
        var visited = new HashSet<ulong>();
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            if (functions.ArgumentNullFactory?.Contains(address) == true)
                return new MessageFactory("System.ArgumentNullException", MessageFactoryKind.ArgumentNullParamName);
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) { address = body[0].NearBranchTarget; continue; }
            if (body is { Count: 5 } && functions.CorlibSlot != 0 && functions.FromNameMsg is { Count: > 0 }
                && Move(body[0], Register.R9, Register.RCX)
                && RipLea(body[1], Register.R8)
                && RipLoad(body[2], Register.RCX) && body[2].IPRelativeMemoryAddress == functions.CorlibSlot
                && RipLea(body[3], Register.RDX)
                && Direct(body[4], Mnemonic.Jmp) && functions.FromNameMsg.Contains(body[4].NearBranchTarget)
                && ExceptionName(body[1], body[3], readString) is { } name)
                return new MessageFactory(name, MessageFactoryKind.ExceptionMessage);
            if (MatchArgumentParamAndMessageFactory(body, functions, readBody, readString) is { } argFactory)
                return argFactory;
            return null;
        }
        return null;
    }

    private static MessageFactory? MatchArgumentParamAndMessageFactory(IReadOnlyList<Instruction>? body, Functions functions,
        Func<ulong, IReadOnlyList<Instruction>?> readBody, Func<ulong, string?> readString)
    {
        // il2cpp::vm::Exception::GetArgumentException(const char* arg [rcx], const char* msg [rdx]):
        //   mov [rsp+10h], rsi; push rdi; sub rsp, 20h;
        //   mov rdi, rcx; lea r8, ["ArgumentException"]; mov rcx, [corlibSlot]; mov r9, rdx; lea rdx, ["System"];
        //   call il2cpp_exception_from_name_msg; mov rsi, rax; test rdi, rdi; je epilogue
        if (body == null || body.Count < 10 || body.Count > 16
            || functions.CorlibSlot == 0 || functions.FromNameMsg is not { Count: > 0 })
            return null;

        var last = body[^1];
        if (!Direct(last, Mnemonic.Je)) return null;
        var testIns = body[^2];
        if (testIns.Mnemonic != Mnemonic.Test || testIns.Op0Kind != OpKind.Register || testIns.Op1Kind != OpKind.Register
            || testIns.Op0Register != testIns.Op1Register)
            return null;
        var paramReg = testIns.Op0Register;

        var callIdx = -1;
        for (var i = 0; i < body.Count - 2; i++)
        {
            if (Direct(body[i], Mnemonic.Call) && functions.FromNameMsg.Contains(body[i].NearBranchTarget))
            {
                if (callIdx >= 0) return null;
                callIdx = i;
            }
        }
        if (callIdx < 4 || callIdx + 1 >= body.Count - 2) return null;

        var exReg = Register.None;
        if (body[callIdx + 1].Mnemonic == Mnemonic.Mov && body[callIdx + 1].Op0Kind == OpKind.Register
            && body[callIdx + 1].Op1Kind == OpKind.Register && body[callIdx + 1].Op1Register == Register.RAX)
            exReg = body[callIdx + 1].Op0Register;
        if (exReg == Register.None) return null;

        var savedParam = false;
        var passedMsg = false;
        var loadedCorlib = false;
        Instruction? r8Lea = null;
        Instruction? rdxLea = null;
        for (var i = 0; i < callIdx; i++)
        {
            var ins = body[i];
            if (Move(ins, paramReg, Register.RCX)) savedParam = true;
            else if (Move(ins, Register.R9, Register.RDX)) passedMsg = true;
            else if (RipLoad(ins, Register.RCX) && ins.IPRelativeMemoryAddress == functions.CorlibSlot) loadedCorlib = true;
            else if (RipLea(ins, Register.R8)) r8Lea = ins;
            else if (RipLea(ins, Register.RDX)) rdxLea = ins;
        }
        if (!savedParam || !passedMsg || !loadedCorlib || r8Lea == null || rdxLea == null) return null;
        if (ExceptionName(r8Lea.Value, rdxLea.Value, readString) != "System.ArgumentException") return null;

        // Verify null-paramName epilogue returns exReg (which is already in rax right after call FromNameMsg).
        var epilogue = readBody(last.NearBranchTarget);
        if (epilogue == null || epilogue.Count is < 2 or > 8 || epilogue[^1].Code != Code.Retnq) return null;

        // Verify non-null paramName path computes `&ex->m_paramName` via `lea fieldReg, [rax + disp]`,
        // calls string constructor on `paramReg`, stores `[fieldReg] = rax`, and returns `exReg`.
        var nonNull = readBody(last.NextIP);
        if (nonNull == null || nonNull.Count < 5) return null;
        long paramNameOffset = 0;
        var fieldReg = Register.None;
        foreach (var ins in nonNull)
        {
            if (ins.Code == Code.Lea_r64_m && ins.MemoryBase == Register.RAX && ins.MemoryIndex == Register.None
                && ins.MemoryDisplacement64 is > 0 and <= 0x200)
            {
                paramNameOffset = (long)ins.MemoryDisplacement64;
                fieldReg = ins.Op0Register;
                break;
            }
        }
        if (paramNameOffset == 0 || fieldReg == Register.None) return null;

        // Walk past the short strlen loop to verify `mov rcx, paramReg; call strNewLen; ... mov [fieldReg], rax`.
        var afterLoop = nonNull[^1].FlowControl == FlowControl.ConditionalBranch ? readBody(nonNull[^1].NextIP) : nonNull;
        if (afterLoop == null || afterLoop.Count < 3) return null;
        var passedParamToStr = false;
        var calledStr = false;
        var storedField = false;
        foreach (var ins in afterLoop)
        {
            if (Move(ins, Register.RCX, paramReg)) passedParamToStr = true;
            else if (passedParamToStr && Direct(ins, Mnemonic.Call)) calledStr = true;
            else if (calledStr && ins.Code == Code.Mov_rm64_r64 && ins.Op0Kind == OpKind.Memory
                && PlainMemory(ins, fieldReg, 0) && ins.Op1Register == Register.RAX)
                storedField = true;
        }
        if (!storedField) return null;
        return new MessageFactory("System.ArgumentException", MessageFactoryKind.ArgumentParamAndMessage, paramNameOffset);
    }

    internal static bool IsInvalidCastRaiser(ApplicationAnalysisContext app, ulong address) => Supported(app) && address != 0
        && InvalidCastRaisers.GetValue(app, _ => new()).GetOrAdd(address, target =>
            FindInvalidCastRaiser(target, Cache.GetValue(app, FindFunctions), entry => ReadBody(app, entry), entry => ReadString(app, entry)));

    internal static bool FindInvalidCastRaiser(ulong address, Functions functions,
        Func<ulong, IReadOnlyList<Instruction>?> readBody, Func<ulong, string?> readString)
    {
        var visited = new HashSet<ulong>();
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) { address = body[0].NearBranchTarget; continue; }
            if (body is { Count: 3 } && Stack(body[0], Mnemonic.Sub, 0x28)
                && Direct(body[1], Mnemonic.Call) && body[2].Code == Code.Int3)
            { address = body[1].NearBranchTarget; continue; }
            // sub rsp, 48h; mov r8, rdx; mov rdx, [rcx]; mov rdx, [rdx+40h]; lea rcx, [rsp+20h];
            // call FormatInvalidCast; nop; lea rcx, [rsp+20h]; call c_str; mov rcx, rax;
            // call GetInvalidCastException; xor edx, edx; mov rcx, rax; call Raise/StackReset; int3
            if (body is not { Count: 15 } || !Stack(body[0], Mnemonic.Sub, 0x48)
                || !Move(body[1], Register.R8, Register.RDX)
                || body[2].Code != Code.Mov_r64_rm64 || body[2].Op0Register != Register.RDX || !PlainMemory(body[2], Register.RCX, 0)
                || body[3].Code != Code.Mov_r64_rm64 || body[3].Op0Register != Register.RDX || !PlainMemory(body[3], Register.RDX, 0x40)
                || body[4].Code != Code.Lea_r64_m || body[4].Op0Register != Register.RCX || !PlainMemory(body[4], Register.RSP, 0x20)
                || !Direct(body[5], Mnemonic.Call)
                || body[6].Mnemonic != Mnemonic.Nop
                || body[7].Code != Code.Lea_r64_m || body[7].Op0Register != Register.RCX || !PlainMemory(body[7], Register.RSP, 0x20)
                || !Direct(body[8], Mnemonic.Call) || !IsStdStringCStr(readBody(body[8].NearBranchTarget))
                || !Move(body[9], Register.RCX, Register.RAX)
                || !Direct(body[10], Mnemonic.Call)
                || FindMessageFactory(body[10].NearBranchTarget, functions, readBody, readString) is not
                    { FullTypeName: "System.InvalidCastException", Kind: MessageFactoryKind.ExceptionMessage }
                || !ZeroEdx(body[11])
                || !Move(body[12], Register.RCX, Register.RAX)
                || !Direct(body[13], Mnemonic.Call)
                || !(ProvePureRaiser(body[13].NearBranchTarget, functions.Raise, readBody)
                    || FindStackResetRaiser(body[13].NearBranchTarget, functions.Raise, readBody) != null)
                || body[14].Code != Code.Int3)
                return false;
            return true;
        }
        return false;

        static bool IsStdStringCStr(IReadOnlyList<Instruction>? body)
        {
            if (body is not { Count: 2 } || body[0].Code != Code.Cmp_rm64_imm8 || body[0].Op0Kind != OpKind.Memory
                || !PlainMemory(body[0], Register.RCX, 0x18) || body[0].Immediate8to64 != 0x10
                || !Direct(body[1], Mnemonic.Jb)) return false;
            return true;
        }
    }

    internal static bool ReturnsNonNullAllocation(ApplicationAnalysisContext app, ulong address) => Supported(app) && address != 0
        && NonNullAllocations.GetValue(app, _ => new()).GetOrAdd(address, target => ProveReturnsNonNullAllocation(app, target));

    private static bool ProveReturnsNonNullAllocation(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe || !pe.IsExceptionHandlerFree(address)) return false;
        var functions = Cache.GetValue(app, FindFunctions);
        if (functions.ObjectNew.Count == 0) return false;
        var infoFactory = new InstructionInfoFactory();
        var decoded = new Dictionary<ulong, Instruction?>();
        Instruction? Decode(ulong ip)
        {
            if (decoded.TryGetValue(ip, out var cached)) return cached;
            if (!pe.TryReadReadOnlyBytes(ip, 15, out var bytes)) return decoded[ip] = null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = ip;
            var ins = decoder.Decode();
            return decoded[ip] = ins.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(ip, ins.Length, out _) ? null : ins;
        }

        // Abstract register state: 0 = unknown, >0 = fresh allocation ID, <0 = proven non-null fresh allocation (-id).
        // Tracks the 16 64-bit GPRs plus optional zero-flag test of a fresh allocation ID.
        var initial = new AllocState(0, 0, 0, 0);
        var pending = new Stack<(ulong Ip, AllocState State, int TailDepth)>();
        pending.Push((address, initial, 0));
        var seen = new HashSet<(ulong, AllocState)>();
        var returned = false;
        var steps = 0;
        const int MaxSteps = 1024;

        while (pending.Count > 0)
        {
            var (ip, state, tailDepth) = pending.Pop();
            if (!seen.Add((ip, state))) continue;
            if (++steps > MaxSteps) return false;
            if (Decode(ip) is not { } ins || ins.NextIP <= ip || !pe.IsExceptionHandlerFree(ip)) return false;

            switch (ins.FlowControl)
            {
                case FlowControl.Return:
                    if (state.Get(Register.RAX) != AllocTag.NonNullFresh) return false;
                    returned = true;
                    continue;
                case FlowControl.Interrupt:
                case FlowControl.Exception:
                    continue;
                case FlowControl.IndirectBranch:
                    return false;
                case FlowControl.UnconditionalBranch:
                    if (ins.Op0Kind != OpKind.NearBranch64) return false;
                    var nextDepth = tailDepth;
                    if (ins.NearBranchTarget < address - 0x4000 || ins.NearBranchTarget > address + 0x4000)
                    {
                        if (++nextDepth > 4) return false;
                    }
                    pending.Push((ins.NearBranchTarget, state.ClearTest(), nextDepth));
                    continue;
                case FlowControl.ConditionalBranch:
                {
                    if (ins.Op0Kind != OpKind.NearBranch64) return false;
                    var taken = state.ClearTest();
                    var fallthrough = state.ClearTest();
                    if (state.TestedReg != 0 && state.GetByIndex(state.TestedReg - 1) == AllocTag.Fresh)
                    {
                        if (ins.Mnemonic == Mnemonic.Je)
                            fallthrough = fallthrough.PromoteFreshToNonNull();
                        else if (ins.Mnemonic == Mnemonic.Jne)
                            taken = taken.PromoteFreshToNonNull();
                    }
                    pending.Push((ins.NearBranchTarget, taken, tailDepth));
                    pending.Push((ins.NextIP, fallthrough, tailDepth));
                    continue;
                }
                case FlowControl.Call:
                {
                    if (ins.Op0Kind != OpKind.NearBranch64) return false;
                    var target = ins.NearBranchTarget;
                    if (ThrowHelperRecovery.GetThrownException(app, target) != null
                        || IsPureRaiser(app, target)
                        || GetStackResetRaiser(app, target) != null
                        || X86NativeNonReturningCalls.ForApplication(app, target))
                        continue;
                    var next = state.ClearVolatile();
                    if (functions.ObjectNew.Contains(target))
                        next = next.ClearUntestedFresh().Set(Register.RAX, AllocTag.Fresh);
                    pending.Push((ins.NextIP, next, tailDepth));
                    continue;
                }
                case FlowControl.IndirectCall:
                    // Indirect calls preserve Win64 non-volatile registers and clobber volatile registers.
                    pending.Push((ins.NextIP, state.ClearVolatile(), tailDepth));
                    continue;
                case FlowControl.Next:
                {
                    var next = StepNonControl(ins, state, infoFactory);
                    pending.Push((ins.NextIP, next, tailDepth));
                    continue;
                }
                default:
                    return false;
            }
        }
        return returned;

        static AllocState StepNonControl(Instruction ins, AllocState state, InstructionInfoFactory infoFactory)
        {
            if (ins.Code is Code.Mov_r64_rm64 or Code.Mov_rm64_r64 && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                return state.Set(ins.Op0Register, state.Get(ins.Op1Register));
            if (ins.Code is Code.Test_rm64_r64 && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register && GprIndex(ins.Op0Register) is { } testIdx)
                return state.WithTest(testIdx + 1);
            if (ins.Code == Code.Cmp_rm64_imm8 && ins.Op0Kind == OpKind.Register
                && ins.Immediate8to64 == 0 && GprIndex(ins.Op0Register) is { } cmpIdx)
                return state.WithTest(cmpIdx + 1);
            if (ins.Code == Code.Cmp_rm64_imm32 && ins.Op0Kind == OpKind.Register
                && ins.Immediate32to64 == 0 && GprIndex(ins.Op0Register) is { } cmpIdx32)
                return state.WithTest(cmpIdx32 + 1);
            var next = ins.RflagsModified != RflagsBits.None ? state.ClearTest() : state;
            foreach (var used in infoFactory.GetInfo(ins).GetUsedRegisters())
            {
                if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                {
                    var full = used.Register.GetFullRegister();
                    if (GprIndex(full) != null)
                        next = next.Set(full, AllocTag.Unknown);
                }
            }
            return next;
        }
    }

    private enum AllocTag : byte { Unknown = 0, Fresh = 1, NonNullFresh = 2 }

    private readonly record struct AllocState(uint Tags, byte TestedReg, byte Unused1, byte Unused2)
    {
        public AllocTag Get(Register r) => GprIndex(r) is { } idx ? GetByIndex(idx) : AllocTag.Unknown;
        public AllocTag GetByIndex(int idx) => (AllocTag)((Tags >> (idx * 2)) & 3u);
        public AllocState Set(Register r, AllocTag tag) => GprIndex(r) is { } idx
            ? this with { Tags = (Tags & ~(3u << (idx * 2))) | ((uint)tag << (idx * 2)) }
            : this;
        public AllocState WithTest(int testedOneBased) => this with { TestedReg = (byte)testedOneBased };
        public AllocState ClearTest() => this with { TestedReg = 0 };
        public AllocState ClearVolatile()
        {
            // Clear RAX(0), RCX(1), RDX(2), R8(8), R9(9), R10(10), R11(11)
            const uint volatileMask = (3u << 0) | (3u << 2) | (3u << 4) | (3u << 16) | (3u << 18) | (3u << 20) | (3u << 22);
            return this with { Tags = Tags & ~volatileMask, TestedReg = 0 };
        }
        public AllocState ClearUntestedFresh()
        {
            var t = Tags;
            for (var i = 0; i < 16; i++)
            {
                if (((t >> (i * 2)) & 3u) == (uint)AllocTag.Fresh)
                    t &= ~(3u << (i * 2));
            }
            return this with { Tags = t, TestedReg = 0 };
        }
        public AllocState PromoteFreshToNonNull()
        {
            var t = Tags;
            for (var i = 0; i < 16; i++)
            {
                if (((t >> (i * 2)) & 3u) == (uint)AllocTag.Fresh)
                    t = (t & ~(3u << (i * 2))) | ((uint)AllocTag.NonNullFresh << (i * 2));
            }
            return this with { Tags = t, TestedReg = 0 };
        }
    }

    private static int? GprIndex(Register r) => r switch
    {
        Register.RAX => 0, Register.RCX => 1, Register.RDX => 2, Register.RBX => 3,
        Register.RSP => 4, Register.RBP => 5, Register.RSI => 6, Register.RDI => 7,
        Register.R8 => 8, Register.R9 => 9, Register.R10 => 10, Register.R11 => 11,
        Register.R12 => 12, Register.R13 => 13, Register.R14 => 14, Register.R15 => 15,
        _ => null,
    };

    private static string? ReadString(ApplicationAnalysisContext app, ulong target)
    {
        // These names are baked into the helper, not writable runtime data.
        var text = ThrowHelperRecovery.ReadCStringAtVirtualAddress(app, target);
        return text != null && ((PE)app.Binary).TryReadReadOnlyBytes(target, text.Length + 1, out _) ? text : null;
    }

    private static bool Supported(ApplicationAnalysisContext app) => app.Binary is PE { is32Bit: false }
        && app.InstructionSet is X86InstructionSet;

    private static Functions FindFunctions(ApplicationAnalysisContext app)
    {
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var corlib = ExportTargets("il2cpp_get_corlib").Select(a => ReadBody(app, a))
            .FirstOrDefault(body => body is { Count: 2 } && RipLoad(body[0], Register.RAX) && body[1].Code == Code.Retnq);
        var raiseSet = new HashSet<ulong>(new[] { keys.il2cpp_raise_exception, keys.il2cpp_vm_exception_raise }.Where(a => a != 0));
        (ulong WrapperCtor, ulong ThrowInfo, ulong CxxThrow)? rethrowTriple = null;
        foreach (var rva in raiseSet)
        {
            if (ExtractRethrowTriple(ReadBody(app, rva)) is { } triple)
            {
                rethrowTriple = triple;
                break;
            }
        }
        return new Functions(corlib?[0].IPRelativeMemoryAddress ?? 0, ExportTargets("il2cpp_class_from_name"),
            new HashSet<ulong>(new[] { keys.il2cpp_object_new, keys.il2cpp_vm_object_new, keys.il2cpp_codegen_object_new }.Where(a => a != 0)),
            ExportTargets("il2cpp_runtime_object_init_exception"),
            raiseSet,
            ExportTargets("il2cpp_exception_from_name_msg"),
            ExportTargets("il2cpp_get_exception_argument_null"),
            rethrowTriple);

        static (ulong WrapperCtor, ulong ThrowInfo, ulong CxxThrow)? ExtractRethrowTriple(IReadOnlyList<Instruction>? body)
        {
            // Match `... mov rdx, rbx/rcx; lea rcx, [rsp+N]; call wrapperCtor; lea rdx, [throwInfo]; lea rcx, [rsp+N]; call _CxxThrowException; int 3`
            if (body == null || body.Count < 7 || body[^1].Code != Code.Int3) return null;
            var n = body.Count;
            if (!Direct(body[n - 2], Mnemonic.Call)
                || body[n - 3].Code != Code.Lea_r64_m || body[n - 3].Op0Register != Register.RCX || body[n - 3].MemoryBase != Register.RSP
                || !RipLea(body[n - 4], Register.RDX)
                || !Direct(body[n - 5], Mnemonic.Call)
                || body[n - 6].Code != Code.Lea_r64_m || body[n - 6].Op0Register != Register.RCX
                || body[n - 6].MemoryBase != Register.RSP || body[n - 6].MemoryDisplacement64 != body[n - 3].MemoryDisplacement64)
                return null;
            return (body[n - 5].NearBranchTarget, body[n - 4].IPRelativeMemoryAddress, body[n - 2].NearBranchTarget);
        }

        HashSet<ulong> ExportTargets(string name)
        {
            var target = app.Binary.GetVirtualAddressOfExportedFunctionByName(name);
            var targets = new HashSet<ulong>();
            while (target != 0 && targets.Count < 6 && targets.Add(target))
            {
                var body = ReadBody(app, target);
                if (body is not { Count: 1 } || !Direct(body[0], Mnemonic.Jmp)) break;
                target = body[0].NearBranchTarget;
            }
            return targets;
        }
    }

    private static IReadOnlyList<Instruction>? ReadBody(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || !app.Binary.TryMapVirtualAddressToRaw(address, out var offset)) return null;
        var raw = app.Binary.GetRawBinaryContent();
        if (offset < 0 || offset >= raw.Length) return null;
        var bytes = raw.Slice((int)offset, Math.Min(128, raw.Length - (int)offset)).ToArray();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid) return null;
            body.Add(instruction);
            if (instruction.FlowControl is FlowControl.Return or FlowControl.Interrupt or FlowControl.Exception
                or FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch or FlowControl.IndirectBranch) return body;
        }
        return null; // bounded reads must include the terminal instruction
    }

    internal static bool ProvePureRaiser(ulong address, ISet<ulong> raisers, Func<ulong, IReadOnlyList<Instruction>?> readBody,
        (ulong WrapperCtor, ulong ThrowInfo, ulong CxxThrow)? rethrowTriple = null)
    {
        var visited = new HashSet<ulong>();
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            if (raisers.Contains(address)) return true;
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) address = body[0].NearBranchTarget;
            else if (body is { Count: 3 } && Stack(body[0], Mnemonic.Sub, 0x28)
                && Direct(body[1], Mnemonic.Call) && body[2].Code == Code.Int3) address = body[1].NearBranchTarget;
            else if (rethrowTriple is { } triple && body is { Count: 8 }
                && Stack(body[0], Mnemonic.Sub, 0x28)
                && Move(body[1], Register.RDX, Register.RCX)
                && body[2].Code == Code.Lea_r64_m && body[2].Op0Register == Register.RCX && body[2].MemoryBase == Register.RSP
                && Direct(body[3], Mnemonic.Call) && body[3].NearBranchTarget == triple.WrapperCtor
                && RipLea(body[4], Register.RDX) && body[4].IPRelativeMemoryAddress == triple.ThrowInfo
                && body[5].Code == Code.Lea_r64_m && body[5].Op0Register == Register.RCX && body[5].MemoryBase == Register.RSP
                && body[5].MemoryDisplacement64 == body[2].MemoryDisplacement64
                && Direct(body[6], Mnemonic.Call) && body[6].NearBranchTarget == triple.CxxThrow
                && body[7].Code == Code.Int3)
                return true;
            else return false;
        }
        return false;
    }

    internal static string? FindThrownType(ulong address, Functions functions, Func<ulong, IReadOnlyList<Instruction>?> readBody,
        Func<ulong, string?> readString)
    {
        var visited = new HashSet<ulong>();
        var emptyMessage = false;
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) address = body[0].NearBranchTarget;
            else if (body is { Count: 3 } && Stack(body[0], Mnemonic.Sub, 0x28)
                && Direct(body[1], Mnemonic.Call) && body[2].Code == Code.Int3) address = body[1].NearBranchTarget;
            else if (body is { Count: 6 } && Stack(body[0], Mnemonic.Sub, 0x28) && Direct(body[1], Mnemonic.Call)
                && Move(body[2], Register.RCX, Register.RAX) && ZeroEdx(body[3]) && Direct(body[4], Mnemonic.Call)
                && body[5].Code == Code.Int3 && ProvePureRaiser(body[4].NearBranchTarget, functions.Raise, readBody))
                return FindDefaultFactoryType(body[1].NearBranchTarget, functions, readBody, readString)
                    ?? (emptyMessage ? EmptyMessageFactoryType(body[1].NearBranchTarget, functions, readBody, readString) : null);
            else if (body is { Count: 6 } && Stack(body[0], Mnemonic.Sub, 0x38)
                && body[1].Code == Code.Lea_r64_m && body[1].Op0Register == Register.RCX
                && PlainMemory(body[1], Register.RSP, 0x20) && Direct(body[2], Mnemonic.Call)
                && Move(body[3], Register.RCX, Register.RAX) && Direct(body[4], Mnemonic.Call)
                && body[5].Code == Code.Int3
                && IsStackScratchInitializer(readBody(body[2].NearBranchTarget)))
            {
                // This initializer writes only the two qwords at rsp+20/28,
                // returns that address, and the proven factory/throw chain
                // ignores its incoming arguments.
                emptyMessage = true;
                address = body[4].NearBranchTarget;
            }
            else return null;
        }
        return null;
    }

    private static string? EmptyMessageFactoryType(ulong address, Functions functions,
        Func<ulong, IReadOnlyList<Instruction>?> readBody, Func<ulong, string?> readString)
    {
        var named = readBody(address);
        if (named is not { Count: 5 } || functions.CorlibSlot == 0 || !Move(named[0], Register.R9, Register.RCX)
            || !RipLea(named[1], Register.R8) || !RipLoad(named[2], Register.RCX)
            || named[2].IPRelativeMemoryAddress != functions.CorlibSlot || !RipLea(named[3], Register.RDX)
            || !Direct(named[4], Mnemonic.Jmp)) return null;
        var body = readBody(named[4].NearBranchTarget);
        if (body is not { Count: 13 } || !Store(body[0], Code.Mov_rm64_r64, Register.RSP, 0x18, Register.RBP)
            || body[1].Code != Code.Push_r64 || body[1].Op0Register != Register.RDI || !Stack(body[2], Mnemonic.Sub, 0x20)
            || !Move(body[3], Register.RDI, Register.R9) || !Call(body[4], functions.ClassFromName)
            || !Move(body[5], Register.RCX, Register.RAX) || !Call(body[6], functions.ObjectNew)
            || !ZeroEdx(body[7]) || !Move(body[8], Register.RCX, Register.RAX) || !Move(body[9], Register.RBP, Register.RAX)
            || !Call(body[10], functions.InitializeObject) || body[11].Code != Code.Cmp_rm64_imm8
            || body[11].Op0Kind != OpKind.Memory || !PlainMemory(body[11], Register.RDI, 8) || body[11].Immediate8to64 != 0
            || !Direct(body[12], Mnemonic.Jbe)) return null;
        // RDI still names the proven zeroed local span. It is never passed to
        // the runtime calls above, so length==0 skips the message override.
        var epilogue = readBody(body[12].NearBranchTarget);
        if (epilogue is not { Count: 5 } || !Move(epilogue[0], Register.RAX, Register.RBP)
            || epilogue[1].Code != Code.Mov_r64_rm64 || epilogue[1].Op0Register != Register.RBP
            || epilogue[1].Op1Kind != OpKind.Memory || !PlainMemory(epilogue[1], Register.RSP, 0x40)
            || !Stack(epilogue[2], Mnemonic.Add, 0x20) || epilogue[3].Code != Code.Pop_r64
            || epilogue[3].Op0Register != Register.RDI || epilogue[4].Code != Code.Retnq) return null;
        return ExceptionName(named[1], named[3], readString);
    }

    internal static string? FindDefaultFactoryType(ulong address, Functions functions, Func<ulong, IReadOnlyList<Instruction>?> readBody,
        Func<ulong, string?> readString)
    {
        var visited = new HashSet<ulong>();
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) address = body[0].NearBranchTarget;
            else return FactoryType(body, functions, readString) ?? LocalStringFactoryType(body, functions, readBody, readString);
        }
        return null;
    }

    private static string? LocalStringFactoryType(IReadOnlyList<Instruction>? body, Functions functions,
        Func<ulong, IReadOnlyList<Instruction>?> readBody, Func<ulong, string?> readString)
    {
        // The local native string is empty and its capacity is seven. None of
        // the three runtime calls receives its address, so the capacity cannot
        // change. The unsigned capacity<8 branch necessarily skips cleanup.
        // Prove that entire reachable path, including its actual target/return,
        // rather than discarding a destructor merely because it looks familiar.
        if (body is not { Count: 21 } || functions.CorlibSlot == 0
            || body[0].Code != Code.Push_r64 || body[0].Op0Register != Register.RBX || !Stack(body[1], Mnemonic.Sub, 0x40)
            || !ZeroEax(body[2])
            || !Store(body[3], Code.Mov_rm64_r64, Register.RSP, 0x20, Register.RAX)
            || !Store(body[4], Code.Mov_rm64_r64, Register.RSP, 0x30, Register.RAX)
            || body[5].Code != Code.Mov_rm64_imm32 || body[5].Op0Kind != OpKind.Memory
            || !PlainMemory(body[5], Register.RSP, 0x38) || body[5].Immediate32to64 != 7
            || !Store(body[6], Code.Mov_rm16_r16, Register.RSP, 0x20, Register.AX)
            || !RipLea(body[7], Register.R8) || !RipLea(body[8], Register.RDX)
            || !RipLoad(body[9], Register.RCX) || body[9].IPRelativeMemoryAddress != functions.CorlibSlot
            || !Call(body[10], functions.ClassFromName) || !Move(body[11], Register.RCX, Register.RAX)
            || !Call(body[12], functions.ObjectNew) || !Move(body[13], Register.RBX, Register.RAX)
            || !ZeroEdx(body[14]) || !Move(body[15], Register.RCX, Register.RAX) || !Call(body[16], functions.InitializeObject)
            || body[17].Mnemonic != Mnemonic.Nop || body[17].OpCount != 0
            || body[18].Code != Code.Mov_r64_rm64 || body[18].Op0Register != Register.RDX
            || body[18].Op1Kind != OpKind.Memory || !PlainMemory(body[18], Register.RSP, 0x38)
            || body[19].Code != Code.Cmp_rm64_imm8 || body[19].Op0Kind != OpKind.Register
            || body[19].Op0Register != Register.RDX || body[19].Immediate8to64 != 8
            || !Direct(body[20], Mnemonic.Jb)) return null;
        var epilogue = readBody(body[20].NearBranchTarget);
        if (epilogue is not { Count: 4 } || !Move(epilogue[0], Register.RAX, Register.RBX)
            || !Stack(epilogue[1], Mnemonic.Add, 0x40) || epilogue[2].Code != Code.Pop_r64
            || epilogue[2].Op0Register != Register.RBX || epilogue[3].Code != Code.Retnq) return null;
        return ExceptionName(body[7], body[8], readString);
    }

    private static bool Store(Instruction instruction, Code code, Register @base, long offset, Register value) => instruction.Code == code
        && instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register
        && instruction.Op1Register == value && PlainMemory(instruction, @base, offset);

    private static bool ZeroEax(Instruction instruction) => instruction.Code is Code.Xor_rm32_r32 or Code.Xor_r32_rm32
        && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
        && instruction.Op0Register == Register.EAX && instruction.Op1Register == Register.EAX;

    private static bool IsStackScratchInitializer(IReadOnlyList<Instruction>? body) => body is { Count: 5 }
        && body[0].Code is Code.Xor_rm32_r32 or Code.Xor_r32_rm32
        && body[0].Op0Kind == OpKind.Register && body[0].Op1Kind == OpKind.Register
        && body[0].Op0Register == Register.EAX && body[0].Op1Register == Register.EAX
        && body[1].Code == Code.Mov_rm64_r64 && body[1].Op1Register == Register.RAX && PlainMemory(body[1], Register.RCX, 0)
        && body[2].Code == Code.Mov_rm64_r64 && body[2].Op1Register == Register.RAX && PlainMemory(body[2], Register.RCX, 8)
        && Move(body[3], Register.RAX, Register.RCX) && body[4].Code == Code.Retnq;

    private static bool PlainMemory(Instruction instruction, Register @base, long offset) => instruction.MemoryBase == @base
        && instruction.MemoryIndex == Register.None && instruction.MemoryDisplacement64 == unchecked((ulong)offset)
        && instruction.SegmentPrefix == Register.None;

    private static string? FactoryType(IReadOnlyList<Instruction>? body, Functions functions, Func<ulong, string?> readString)
    {
        if (body is not { Count: 16 } || functions.CorlibSlot == 0
            || body[0].Code != Code.Push_r64 || body[0].Op0Register != Register.RBX || !Stack(body[1], Mnemonic.Sub, 0x20)
            || !RipLoad(body[2], Register.RCX) || body[2].IPRelativeMemoryAddress != functions.CorlibSlot
            || !RipLea(body[3], Register.R8) || !RipLea(body[4], Register.RDX)
            || !Call(body[5], functions.ClassFromName) || !Move(body[6], Register.RCX, Register.RAX)
            || !Call(body[7], functions.ObjectNew) || !ZeroEdx(body[8]) || !Move(body[9], Register.RCX, Register.RAX)
            || !Move(body[10], Register.RBX, Register.RAX) || !Call(body[11], functions.InitializeObject)
            || !Move(body[12], Register.RAX, Register.RBX) || !Stack(body[13], Mnemonic.Add, 0x20)
            || body[14].Code != Code.Pop_r64 || body[14].Op0Register != Register.RBX || body[15].Code != Code.Retnq) return null;
        return ExceptionName(body[3], body[4], readString);
    }

    private static string? ExceptionName(Instruction nameAddress, Instruction namespaceAddress, Func<ulong, string?> readString)
    {
        var name = readString(nameAddress.IPRelativeMemoryAddress);
        var ns = readString(namespaceAddress.IPRelativeMemoryAddress);
        return ns == "System" && name?.EndsWith("Exception", StringComparison.Ordinal) == true ? ns + "." + name : null;
    }

    private static bool Direct(Instruction instruction, Mnemonic mnemonic) => instruction.Mnemonic == mnemonic && instruction.Op0Kind == OpKind.NearBranch64;
    private static bool Call(Instruction instruction, ISet<ulong> targets) => Direct(instruction, Mnemonic.Call) && targets.Contains(instruction.NearBranchTarget);
    private static bool Move(Instruction instruction, Register to, Register from) => instruction.Code == Code.Mov_r64_rm64
        && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == to && instruction.Op1Register == from;
    private static bool RipLoad(Instruction instruction, Register to) => instruction.Code == Code.Mov_r64_rm64
        && instruction.Op0Register == to && instruction.IsIPRelativeMemoryOperand && instruction.SegmentPrefix == Register.None;
    private static bool RipLea(Instruction instruction, Register to) => instruction.Code == Code.Lea_r64_m
        && instruction.Op0Register == to && instruction.IsIPRelativeMemoryOperand && instruction.SegmentPrefix == Register.None;
    private static bool ZeroEdx(Instruction instruction) => instruction.Code is Code.Xor_rm32_r32 or Code.Xor_r32_rm32
        && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
        && instruction.Op0Register == Register.EDX && instruction.Op1Register == Register.EDX;
    private static bool Stack(Instruction instruction, Mnemonic mnemonic, ulong amount) => instruction.Mnemonic == mnemonic
        && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == Register.RSP
        && instruction.Op1Kind == OpKind.Immediate8to64 && instruction.Immediate8to64 == (long)amount;
}
