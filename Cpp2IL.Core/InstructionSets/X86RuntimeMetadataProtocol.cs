using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Proves the native runtime metadata initialization protocol (il2cpp_codegen_initialize_runtime_metadata,
// its inline jump thunk, and outlined call+fence wrappers) from unrelocated read-only PE code.
internal static class X86RuntimeMetadataProtocol
{
    internal sealed record Protocol(
        ulong Initializer,
        ulong InlineThunk,
        ISet<MetadataUsageType> ProvenKinds);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Protocol?> Cache = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, bool>> OutlinedWrappers = new();

    internal static Protocol? Get(ApplicationAnalysisContext app) => Cache.GetValue(app, Prove);

    internal static bool IsOutlinedFencedWrapper(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || Get(app) is not { Initializer: not 0 } protocol) return false;
        return OutlinedWrappers.GetValue(app, _ => new()).GetOrAdd(address, target =>
            ProveOutlinedFencedWrapper(app, target, protocol.Initializer));
    }

    private static Protocol? Prove(ApplicationAnalysisContext app)
    {
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || app.MetadataVersion is < 27 or > 31) return null;

        var keys = app.GetOrCreateKeyFunctionAddresses();
        var initializer = keys.il2cpp_codegen_initialize_runtime_metadata;
        if (initializer == 0) return null;

        IReadOnlyList<Instruction>? Read(ulong address, int? count = null)
        {
            if (address == 0 || !pe.TryMapVirtualAddressToRaw(address, out var offset)) return null;
            var raw = pe.GetRawBinaryContent();
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(raw.Slice((int)offset, Math.Min(1024, raw.Length - (int)offset)).ToArray()));
            decoder.IP = address;
            var body = new List<Instruction>();
            while (decoder.IP < address + 1024 && body.Count < (count ?? 256))
            {
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS) return null;
                body.Add(instruction);
                if (count == null && instruction.Mnemonic == Mnemonic.Ret) break;
            }
            var length = body.Count == 0 ? 0 : (int)(body[^1].NextIP - address);
            return length != 0 && (count == null ? body[^1].Mnemonic == Mnemonic.Ret : body.Count == count)
                && pe.TryReadReadOnlyUnrelocatedBytes(address, length, out _) ? body : null;
        }

        byte[]? Data(ulong address, int length) =>
            pe.TryReadReadOnlyUnrelocatedBytes(address, length, out var bytes) ? bytes : null;

        return Prove(initializer, keys.il2cpp_codegen_initialize_runtime_metadata_inline, Read, Data,
            () => X86EmptyStringMetadataProtocol.Prove(app));
    }

    internal static Protocol? Prove(ulong initializer, ulong candidateInline,
        Func<ulong, int?, IReadOnlyList<Instruction>?> read,
        Func<ulong, int, byte[]?> data,
        Func<bool> proveStringLiteral)
    {
        if (initializer == 0 || read(initializer, 28) is not { } prefix
            || !X86EmptyStringMetadataProtocol.Matches(prefix, X86EmptyStringTemplates.InitializerPrefix))
            return null;

        var image = prefix[22].IPRelativeMemoryAddress;
        var tableBase = image + prefix[25].MemoryDisplacement64;

        ulong ArmTarget(int arm)
        {
            var entry = data(tableBase + (ulong)(arm * 4), 4);
            return entry is { Length: 4 } ? image + BitConverter.ToUInt32(entry, 0) : 0;
        }

        // Locate and prove the common publication epilogue from arm 0's jump target (mov r9, rax -> test r9, r9 ... ret).
        var arm0Addr = ArmTarget(0);
        if (arm0Addr == 0 || read(arm0Addr, 2) is not { } arm0
            || arm0[0].Mnemonic != Mnemonic.Call || arm0[0].Op0Kind != OpKind.NearBranch64
            || arm0[1].Mnemonic != Mnemonic.Jmp || arm0[1].Op0Kind != OpKind.NearBranch64)
            return null;

        var publishMovR9Addr = arm0[1].NearBranchTarget;
        if (read(publishMovR9Addr, 10) is not { } publishFull
            || !IsMovR9Rax(publishFull[0])
            || !X86EmptyStringMetadataProtocol.Matches(publishFull.Skip(1).ToArray(), X86EmptyStringTemplates.Publication)
            || publishFull[2].NearBranchTarget != publishFull[5].IP
            || prefix[21].NearBranchTarget != publishFull[6].IP)
            return null;

        var publishTestR9Addr = publishFull[1].IP;
        var proven = new HashSet<MetadataUsageType> { MetadataUsageType.TypeInfo };

        // Arm 1: MetadataUsageType.Type — lock-free single array read into r9 -> jmp publishTestR9Addr
        var arm1Addr = ArmTarget(1);
        if (arm1Addr != 0 && read(arm1Addr, 5) is { } arm1
            && arm1[0].Code == Code.Mov_r64_rm64 && arm1[0].Op0Register == Register.RAX && arm1[0].IsIPRelativeMemoryOperand
            && arm1[1].Code is Code.Mov_r32_rm32 or Code.Mov_rm32_r32 && arm1[1].Op0Register == Register.EDX && arm1[1].Op1Register == Register.ECX
            && arm1[2].Code == Code.Mov_r64_rm64 && arm1[2].Op0Register == Register.RCX && arm1[2].MemoryBase == Register.RAX && arm1[2].MemoryIndex == Register.None
            && arm1[3].Code == Code.Mov_r64_rm64 && arm1[3].Op0Register == Register.R9 && arm1[3].MemoryBase == Register.RCX && arm1[3].MemoryIndex == Register.RDX && arm1[3].MemoryIndexScale == 8
            && arm1[4].Mnemonic == Mnemonic.Jmp && arm1[4].Op0Kind == OpKind.NearBranch64 && arm1[4].NearBranchTarget == publishTestR9Addr)
        {
            proven.Add(MetadataUsageType.Type);
        }

        // Arm 2 (MethodDef) & Arm 5 (MethodRef): mov ecx, r8d; call GetMethodInfoFromEncodedIndex; jmp publishMovR9Addr
        foreach (var (armIdx, kind) in new[] { (2, MetadataUsageType.MethodDef), (5, MetadataUsageType.MethodRef) })
        {
            var armAddr = ArmTarget(armIdx);
            if (armAddr != 0 && read(armAddr, 3) is { } arm
                && arm[0].Code is Code.Mov_r32_rm32 or Code.Mov_rm32_r32 && arm[0].Op0Register == Register.ECX && arm[0].Op1Register == Register.R8D
                && arm[1].Mnemonic == Mnemonic.Call && arm[1].Op0Kind == OpKind.NearBranch64
                && arm[2].Mnemonic == Mnemonic.Jmp && arm[2].Op0Kind == OpKind.NearBranch64 && arm[2].NearBranchTarget == publishMovR9Addr)
            {
                proven.Add(kind);
            }
        }

        // Arm 3 (FieldInfo): call GetFieldInfoFromIndex; jmp publishMovR9Addr
        var arm3Addr = ArmTarget(3);
        if (arm3Addr != 0 && read(arm3Addr, 2) is { } arm3
            && arm3[0].Mnemonic == Mnemonic.Call && arm3[0].Op0Kind == OpKind.NearBranch64
            && arm3[1].Mnemonic == Mnemonic.Jmp && arm3[1].Op0Kind == OpKind.NearBranch64 && arm3[1].NearBranchTarget == publishMovR9Addr)
        {
            proven.Add(MetadataUsageType.FieldInfo);
        }

        // Arm 4 (StringLiteral): delegate to existing full empty/UTF-8 string metadata protocol proof
        if (proveStringLiteral())
            proven.Add(MetadataUsageType.StringLiteral);

        // Inline thunk: exact 1-instruction `jmp initializer` in unrelocated read-only code.
        var inlineThunk = 0ul;
        if (candidateInline != 0 && read(candidateInline, 1) is [{ Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 } jmp]
            && jmp.NearBranchTarget == initializer)
        {
            inlineThunk = candidateInline;
        }

        return new Protocol(initializer, inlineThunk, proven);
    }

    private static bool ProveOutlinedFencedWrapper(ApplicationAnalysisContext app, ulong address, ulong initializer)
    {
        if (app.Binary is not PE { is32Bit: false } pe || !pe.TryMapVirtualAddressToRaw(address, out var offset)) return false;
        var raw = pe.GetRawBinaryContent();
        if (offset < 0 || offset >= raw.Length) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(raw.Slice((int)offset, Math.Min(64, raw.Length - (int)offset)).ToArray()));
        decoder.IP = address;
        var body = new List<Instruction>(5);
        for (var i = 0; i < 5; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid || ins.SegmentPrefix is Register.FS or Register.GS) return false;
            body.Add(ins);
        }
        var length = (int)(body[4].NextIP - address);
        if (length <= 0 || !pe.TryReadReadOnlyUnrelocatedBytes(address, length, out _)) return false;
        return body[0].Mnemonic == Mnemonic.Sub && body[0].Op0Kind == OpKind.Register && body[0].Op0Register == Register.RSP
            && body[0].Op1Kind == OpKind.Immediate8to64 && body[0].Immediate8to64 == 0x28
            && body[1].Mnemonic == Mnemonic.Call && body[1].Op0Kind == OpKind.NearBranch64 && body[1].NearBranchTarget == initializer
            && body[2].Mnemonic == Mnemonic.Or && body[2].HasLockPrefix && !body[2].HasXacquirePrefix && !body[2].HasXreleasePrefix
            && body[2].Op0Kind == OpKind.Memory && body[2].MemoryBase == Register.RSP && body[2].MemoryIndex == Register.None
            && body[2].MemorySize.GetSize() is 4 or 8 && body[2].Op1Kind.IsImmediate() && body[2].GetImmediate(1) == 0
            && body[3].Mnemonic == Mnemonic.Add && body[3].Op0Kind == OpKind.Register && body[3].Op0Register == Register.RSP
            && body[3].Op1Kind == OpKind.Immediate8to64 && body[3].Immediate8to64 == 0x28
            && body[4].Code == Code.Retnq;
    }

    private static bool IsMovR9Rax(Instruction ins) =>
        ins.Code is Code.Mov_r64_rm64 or Code.Mov_rm64_r64
        && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
        && ins.Op0Register == Register.R9 && ins.Op1Register == Register.RAX;
}
