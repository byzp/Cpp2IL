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
        ISet<ulong> InitializeObject, ISet<ulong> Raise);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Functions> Cache = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, string?>> DefaultFactories = new();

    internal static string? GetThrownType(ApplicationAnalysisContext app, ulong address)
    {
        if (!Supported(app)) return null;
        return FindThrownType(address, Cache.GetValue(app, FindFunctions), target => ReadBody(app, target), target => ReadString(app, target));
    }

    internal static bool IsPureRaiser(ApplicationAnalysisContext app, ulong address) => Supported(app)
        && ProvePureRaiser(address, Cache.GetValue(app, FindFunctions).Raise, target => ReadBody(app, target));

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
        return new Functions(corlib?[0].IPRelativeMemoryAddress ?? 0, ExportTargets("il2cpp_class_from_name"),
            new HashSet<ulong>(new[] { keys.il2cpp_object_new, keys.il2cpp_vm_object_new, keys.il2cpp_codegen_object_new }.Where(a => a != 0)),
            ExportTargets("il2cpp_runtime_object_init_exception"),
            new HashSet<ulong>(new[] { keys.il2cpp_raise_exception, keys.il2cpp_vm_exception_raise }.Where(a => a != 0)));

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

    internal static bool ProvePureRaiser(ulong address, ISet<ulong> raisers, Func<ulong, IReadOnlyList<Instruction>?> readBody)
    {
        var visited = new HashSet<ulong>();
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            if (raisers.Contains(address)) return true;
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) address = body[0].NearBranchTarget;
            else if (body is { Count: 3 } && Stack(body[0], Mnemonic.Sub, 0x28)
                && Direct(body[1], Mnemonic.Call) && body[2].Code == Code.Int3) address = body[1].NearBranchTarget;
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
