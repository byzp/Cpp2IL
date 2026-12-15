using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// A guarded tail call is not found by the generic JMP-thunk finder. Prove
// that its predicate is the canonical initializer's own early-return test.
internal static class X86ClassInitHelpers
{
    internal sealed record Initializer(ulong Address, long CompletedOffset);
    private sealed class State
    {
        internal readonly Initializer? Initializer;
        internal readonly ConcurrentDictionary<ulong, bool> Helpers = new();
        internal State(Initializer? initializer) => Initializer = initializer;
    }
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, State> Cache = new();
    private static readonly Register[] SavedRegisters = [Register.RBP, Register.RBX, Register.RSI, Register.RDI, Register.R12, Register.R14, Register.R15];

    internal static Initializer? GetInitializer(ApplicationAnalysisContext app)
    {
        if (app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet) return null;
        return Cache.GetValue(app, context =>
        {
            var target = context.GetOrCreateKeyFunctionAddresses().il2cpp_runtime_class_init_actual;
            return new State(FindInitializer(target, entry => ReadBody(context, entry, true)));
        }).Initializer;
    }

    internal static bool IsClassInitializer(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet) return false;
        var initializer = GetInitializer(app);
        return initializer != null && Cache.GetValue(app, _ => new State(null)).Helpers.GetOrAdd(address,
            target => Prove(target, initializer, entry => ReadBody(app, entry)));
    }

    private static IReadOnlyList<Instruction>? ReadBody(ApplicationAnalysisContext app, ulong address, bool stopAtConditional = false)
    {
        if (address == 0 || !app.Binary.TryMapVirtualAddressToRaw(address, out var offset)) return null;
        var raw = app.Binary.GetRawBinaryContent();
        if (offset < 0 || offset >= raw.Length) return null;
        var bytes = raw.Slice((int)offset, Math.Min(128, raw.Length - (int)offset)).ToArray();
        return DecodeBody(bytes, address, stopAtConditional);
    }

    internal static IReadOnlyList<Instruction>? DecodeBody(byte[] bytes, ulong address, bool stopAtConditional = false)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid) return null;
            body.Add(instruction);
            if (instruction.FlowControl is not (FlowControl.Next or FlowControl.Call or FlowControl.ConditionalBranch)
                || stopAtConditional && instruction.FlowControl == FlowControl.ConditionalBranch) return body;
        }
        return null;
    }

    internal static Initializer? FindInitializer(ulong address, Func<ulong, IReadOnlyList<Instruction>?> readBody)
    {
        var body = readBody(address);
        // Match the whole prefix through the first branch. All writes before
        // the completion test are saved registers or the caller's shadow space.
        if (address == 0 || body is not { Count: 14 }) return null;
        for (var i = 0; i < SavedRegisters.Length; i++)
            if (body[i].Code != Code.Push_r64 || body[i].Op0Register != SavedRegisters[i]) return null;
        if (!Move(body[7], Register.RBP, Register.RSP) || !Stack(body[8], Mnemonic.Sub, out var allocation) || allocation <= 0
            || !Move(body[9], Register.RSI, Register.RCX) || !Zero(body[10], Register.R15D)
            || body[11].Code != Code.Mov_rm32_r32 || body[11].Op0Kind != OpKind.Memory || body[11].Op1Register != Register.R15D
            || !Memory(body[11], Register.RBP, 0x40)
            || body[12].Code != Code.Cmp_rm32_r32 || body[12].Op0Kind != OpKind.Memory || body[12].Op1Register != Register.R15D
            || !Memory(body[12], Register.RCX, (long)body[12].MemoryDisplacement64)
            || !Direct(body[13], Mnemonic.Jne)) return null;
        var completedOffset = (long)body[12].MemoryDisplacement64;
        if (completedOffset <= 0) return null;

        // The already-initialized branch must restore exactly this frame and
        // return without calling anything, testing another field or changing RAX.
        var exit = readBody(body[13].NearBranchTarget);
        if (exit is not { Count: 9 } || !Stack(exit[0], Mnemonic.Add, out var restoration) || restoration != allocation
            || exit[^1].Code != Code.Retnq) return null;
        for (var i = 0; i < SavedRegisters.Length; i++)
            if (exit[i + 1].Code != Code.Pop_r64 || exit[i + 1].Op0Register != SavedRegisters[SavedRegisters.Length - i - 1]) return null;
        return new Initializer(address, completedOffset);
    }

    internal static bool Prove(ulong address, Initializer initializer, Func<ulong, IReadOnlyList<Instruction>?> readBody)
    {
        var visited = new HashSet<ulong>();
        while (address != 0 && visited.Count < 6 && visited.Add(address))
        {
            if (address == initializer.Address) return true;
            var body = readBody(address);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp)) address = body[0].NearBranchTarget;
            else if (body is { Count: 3 } && body[0].Code == Code.Cmp_rm32_imm8 && body[0].Op0Kind == OpKind.Memory
                && body[0].Immediate8to32 == 0 && Memory(body[0], Register.RCX, initializer.CompletedOffset)
                && Direct(body[1], Mnemonic.Je) && body[2].Code == Code.Retnq) address = body[1].NearBranchTarget;
            else return false;
        }
        return false;
    }

    private static bool Memory(Instruction instruction, Register register, long offset) => instruction.MemoryBase == register
        && instruction.MemoryIndex == Register.None && instruction.SegmentPrefix == Register.None && (long)instruction.MemoryDisplacement64 == offset;
    private static bool Direct(Instruction instruction, Mnemonic mnemonic) => instruction.Mnemonic == mnemonic && instruction.Op0Kind == OpKind.NearBranch64;
    private static bool Move(Instruction instruction, Register to, Register from) => instruction.Code == Code.Mov_r64_rm64
        && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == to && instruction.Op1Register == from;
    private static bool Zero(Instruction instruction, Register register) => instruction.Code is Code.Xor_rm32_r32 or Code.Xor_r32_rm32
        && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == register && instruction.Op1Register == register;
    private static bool Stack(Instruction instruction, Mnemonic mnemonic, out long value)
    {
        value = instruction.Op1Kind switch { OpKind.Immediate8to64 => instruction.Immediate8to64, OpKind.Immediate32to64 => instruction.Immediate32to64, _ => 0 };
        return instruction.Mnemonic == mnemonic && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == Register.RSP && value > 0;
    }
}
