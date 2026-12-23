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
        internal readonly ulong ClassInitAddress;
        internal readonly ConcurrentDictionary<ulong, bool> Helpers = new();
        internal readonly ConcurrentDictionary<ulong, bool> MetadataInits = new();
        internal readonly ConcurrentDictionary<ulong, bool> MetadataInits2Arg = new();
        internal State(Initializer? initializer, ulong classInitAddress)
        {
            Initializer = initializer;
            ClassInitAddress = classInitAddress;
        }
    }
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, State> Cache = new();
    private static readonly Register[] SavedRegisters = [Register.RBP, Register.RBX, Register.RSI, Register.RDI, Register.R12, Register.R14, Register.R15];

    private static State GetState(ApplicationAnalysisContext app) => Cache.GetValue(app, context =>
    {
        var keys = context.GetOrCreateKeyFunctionAddresses();
        var init = FindInitializer(keys.il2cpp_runtime_class_init_actual, entry => ReadBody(context, entry, true));
        var classInit = FindClassInitAddress(context, keys);
        return new State(init, classInit);
    });

    internal static Initializer? GetInitializer(ApplicationAnalysisContext app)
    {
        if (app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet) return null;
        return GetState(app).Initializer;
    }

    internal static bool IsClassInitializer(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet) return false;
        var state = GetState(app);
        return state.Initializer != null && state.Helpers.GetOrAdd(address,
            target => Prove(target, state.Initializer, entry => ReadBody(app, entry)));
    }

    // Proves 1-arg ClassInlines::InitFromCodegenSlow(Il2CppClass* klass):
    // calls Class::Init(klass), raises initialization exception if [klass+disp] != 0, returns klass unchanged.
    internal static bool IsMetadataInitializer(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet) return false;
        var state = GetState(app);
        if (state.ClassInitAddress == 0) return false;
        return state.MetadataInits.GetOrAdd(address, target => ProveMetadataInitializer(app, target, state.ClassInitAddress));
    }

    // Proves 2-arg ClassInlines::InitFromCodegenSlow(Il2CppClass* klass, bool throwOnError).
    internal static bool IsMetadataInitializer2Arg(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet) return false;
        var state = GetState(app);
        if (state.ClassInitAddress == 0) return false;
        return state.MetadataInits2Arg.GetOrAdd(address, target => ProveMetadataInitializer2Arg(app, target, state.ClassInitAddress));
    }

    // Anchor il2cpp::vm::Class::Init(Il2CppClass*) structurally from exported array-new API.
    private static ulong FindClassInitAddress(ApplicationAnalysisContext app, Il2CppApiFunctions.BaseKeyFunctionAddresses keys)
    {
        foreach (var candidate in new[] { keys.il2cpp_vm_array_new_specific, keys.il2cpp_array_new_specific, keys.SzArrayNew })
        {
            var entry = candidate;
            if (entry == 0) continue;
            var body = ReadBody(app, entry, true);
            if (body is { Count: 1 } && Direct(body[0], Mnemonic.Jmp))
            {
                entry = body[0].NearBranchTarget;
                body = ReadBody(app, entry, true);
            }
            if (body == null) continue;
            // Verify rcx is untouched up to the first direct call in the prologue (saves + sub rsp + mov reg, rcx + call Class::Init).
            for (var i = 0; i < Math.Min(body.Count, 12); i++)
            {
                var ins = body[i];
                if (Direct(ins, Mnemonic.Call))
                    return ins.NearBranchTarget;
                if (ins.FlowControl != FlowControl.Next) break;
                if (ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == Register.RCX) break;
            }
        }
        return 0;
    }

    private static bool ProveMetadataInitializer(ApplicationAnalysisContext app, ulong address, ulong classInitAddress)
    {
        // Expected shape:
        //   push savedReg; sub rsp, N; mov savedReg, rcx; call Class::Init;
        //   mov ecx, [savedReg+disp]; test ecx, ecx; jne raise;
        //   mov rax, savedReg; add rsp, N; pop savedReg; ret
        //   raise: call GCHandle::GetTarget; mov rcx, rax; xor edx, edx; call raiseException; [int3]
        var prefix = ReadBody(app, address, true);
        if (prefix is not { Count: 7 }) return false;
        if (prefix[0].Code != Code.Push_r64) return false;
        var saved = prefix[0].Op0Register;
        if (saved is not (Register.RBX or Register.RSI or Register.RDI or Register.RBP or Register.R12 or Register.R13 or Register.R14 or Register.R15))
            return false;
        if (!Stack(prefix[1], Mnemonic.Sub, out var frame) || frame <= 0) return false;
        if (!Move(prefix[2], saved, Register.RCX)) return false;
        if (!Direct(prefix[3], Mnemonic.Call) || prefix[3].NearBranchTarget != classInitAddress) return false;
        if (prefix[4].Code != Code.Mov_r32_rm32 || prefix[4].Op0Register != Register.ECX || prefix[4].Op1Kind != OpKind.Memory
            || !Memory(prefix[4], saved, (long)prefix[4].MemoryDisplacement64) || (long)prefix[4].MemoryDisplacement64 <= 0)
            return false;
        if (prefix[5].Mnemonic != Mnemonic.Test || prefix[5].Op0Register != Register.ECX || prefix[5].Op1Register != Register.ECX)
            return false;
        if (!Direct(prefix[6], Mnemonic.Jne)) return false;

        var okAddr = prefix[6].NextIP;
        var raiseAddr = prefix[6].NearBranchTarget;

        var okBody = ReadBody(app, okAddr, false);
        if (okBody is not { Count: 4 }) return false;
        if (!Move(okBody[0], Register.RAX, saved)
            || !Stack(okBody[1], Mnemonic.Add, out var restore) || restore != frame
            || okBody[2].Code != Code.Pop_r64 || okBody[2].Op0Register != saved
            || okBody[3].Code != Code.Retnq)
            return false;

        var raiseBody = ReadBody(app, raiseAddr, false);
        if (raiseBody == null || raiseBody.Count < 4) return false;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        if (!Direct(raiseBody[0], Mnemonic.Call)) return false;
        if (!Move(raiseBody[1], Register.RCX, Register.RAX)) return false;
        if (!Zero(raiseBody[2], Register.EDX)) return false;
        if (!Direct(raiseBody[3], Mnemonic.Call)) return false;
        var raiseTarget = raiseBody[3].NearBranchTarget;
        return raiseTarget != 0 && (raiseTarget == keys.il2cpp_raise_exception
            || raiseTarget == keys.il2cpp_vm_exception_raise
            || raiseTarget == keys.il2cpp_codegen_raise_exception
            || X86ExceptionHelpers.GetStackResetRaiser(app, raiseTarget) != null);
    }

    private static bool ProveMetadataInitializer2Arg(ApplicationAnalysisContext app, ulong address, ulong classInitAddress)
    {
        // Expected shape:
        //   push savedReg; sub rsp, N; mov savedReg, rcx; test dl, dl; je noThrow;
        //   add rsp, N; pop savedReg; jmp InitFromCodegenSlow_1arg
        //   noThrow: call Class::Init; xor eax, eax; cmp [savedReg+disp], eax; cmovne savedReg, rax;
        //            mov rax, savedReg; add rsp, N; pop savedReg; ret
        var prefix = ReadBody(app, address, true);
        if (prefix is not { Count: 5 }) return false;
        if (prefix[0].Code != Code.Push_r64) return false;
        var saved = prefix[0].Op0Register;
        if (!Stack(prefix[1], Mnemonic.Sub, out var frame) || frame <= 0) return false;
        if (!Move(prefix[2], saved, Register.RCX)) return false;
        if (prefix[3].Mnemonic != Mnemonic.Test || prefix[3].Op0Register != Register.DL || prefix[3].Op1Register != Register.DL)
            return false;
        if (!Direct(prefix[4], Mnemonic.Je)) return false;

        var throwTail = ReadBody(app, prefix[4].NextIP, false);
        if (throwTail is not { Count: 3 }
            || !Stack(throwTail[0], Mnemonic.Add, out var restore1) || restore1 != frame
            || throwTail[1].Code != Code.Pop_r64 || throwTail[1].Op0Register != saved
            || !Direct(throwTail[2], Mnemonic.Jmp)
            || !IsMetadataInitializer(app, throwTail[2].NearBranchTarget))
            return false;

        var noThrow = ReadBody(app, prefix[4].NearBranchTarget, false);
        if (noThrow is not { Count: 8 }) return false;
        return Direct(noThrow[0], Mnemonic.Call) && noThrow[0].NearBranchTarget == classInitAddress
            && Zero(noThrow[1], Register.EAX)
            && noThrow[2].Mnemonic == Mnemonic.Cmp && noThrow[2].Op0Kind == OpKind.Memory && noThrow[2].Op1Register == Register.EAX
            && Memory(noThrow[2], saved, (long)noThrow[2].MemoryDisplacement64) && (long)noThrow[2].MemoryDisplacement64 > 0
            && noThrow[3].Mnemonic == Mnemonic.Cmovne && noThrow[3].Op0Register == saved && noThrow[3].Op1Register == Register.RAX
            && Move(noThrow[4], Register.RAX, saved)
            && Stack(noThrow[5], Mnemonic.Add, out var restore2) && restore2 == frame
            && noThrow[6].Code == Code.Pop_r64 && noThrow[6].Op0Register == saved
            && noThrow[7].Code == Code.Retnq;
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
