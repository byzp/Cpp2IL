using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86EmptyStringMetadataProtocol
{
    internal static bool Prove(ApplicationAnalysisContext app)
    {
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || app.MetadataVersion is < 27 or > 31) return false;
        IReadOnlyList<Instruction>? Read(ulong address, int? count = null)
        {
            if (address == 0 || !pe.TryMapVirtualAddressToRaw(address, out var offset)) return null;
            var raw = pe.GetRawBinaryContent();
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(raw.Slice((int)offset, Math.Min(1024, raw.Length - (int)offset)).ToArray())); decoder.IP = address;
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
        var initializer = app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_initialize_runtime_metadata;
        return Prove(initializer, app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier, Read,
            (address, length) => pe.TryReadReadOnlyUnrelocatedBytes(address, length, out var bytes) ? bytes : null,
            allocation => app.SystemTypes.SystemStringType.Methods.Where(method => method.Name == "FastAllocateString" && method.IsStatic
                    && method.Parameters.Count == 1 && method.Parameters[0].ParameterType.FullName == "System.Int32")
                .Any(method => Read(method.UnderlyingPointer, 1) is { } wrapper && wrapper[0].Mnemonic == Mnemonic.Jmp
                    && wrapper[0].Op0Kind == OpKind.NearBranch64 && wrapper[0].NearBranchTarget == allocation));
    }

    internal static bool Prove(ulong initializer, ulong barrier, Func<ulong, int?, IReadOnlyList<Instruction>?> read,
        Func<ulong, int, byte[]?> data, Func<ulong, bool> isStringAllocation)
    {
        if (initializer == 0 || barrier == 0 || read(initializer, 28) is not { } prefix
            || !Matches(prefix, X86EmptyStringTemplates.InitializerPrefix)) return false;
        if (read(barrier, null) is not { } barrierBody || barrierBody.Any(instruction => instruction.HasXacquirePrefix || instruction.HasXreleasePrefix)
            || WriteBarrierRecovery.MatchRuntimeHelper(barrierBody) is not { FlagAddress: not 0, BitmapAddress: not 0 }) return false;
        var image = prefix[22].IPRelativeMemoryAddress;
        var entry = data(image + prefix[25].MemoryDisplacement64 + 16, 4);
        if (entry is not { Length: 4 } || read(image + BitConverter.ToUInt32(entry, 0), 31) is not { } arm
            || !Matches(arm, X86EmptyStringTemplates.StringArm) || arm[0].IPRelativeMemoryAddress != arm[15].IPRelativeMemoryAddress
            || arm[0].IPRelativeMemoryAddress != arm[20].IPRelativeMemoryAddress || arm[22].NearBranchTarget != barrier
            || arm[19].NearBranchTarget != arm[24].IP || read(arm[23].NearBranchTarget, 9) is not { } publish
            || !Matches(publish, X86EmptyStringTemplates.Publication) || arm[4].NearBranchTarget != publish[2].IP
            || publish[1].NearBranchTarget != publish[4].IP || prefix[21].NearBranchTarget != publish[5].IP) return false;
        var newLength = read(arm[14].NearBranchTarget, null);
        if (newLength == null || !Matches(newLength, X86EmptyStringTemplates.NewLength)) return false;
        var convert = read(newLength[7].NearBranchTarget, null);
        var allocation = read(newLength[14].NearBranchTarget, null);
        var copy = read(newLength[20].NearBranchTarget, null);
        if (convert == null || allocation == null || copy == null || !Matches(convert, X86EmptyStringTemplates.Utf8Converter)
            || !Matches(allocation, X86EmptyStringTemplates.Allocate) || !isStringAllocation(newLength[14].NearBranchTarget)
            || !Matches(copy, X86EmptyStringTemplates.Copy)) return false;
        var reserve = read(convert.Where(instruction => instruction.Mnemonic == Mnemonic.Call).ElementAt(1).NearBranchTarget, null);
        if (reserve == null || !Matches(reserve, X86EmptyStringTemplates.Reserve)) return false;
        // memcpy's size-zero table entry must return immediately without touching
        // the source, destination, runtime feature state or an external function.
        var copyEntry = data(copy[1].IPRelativeMemoryAddress + copy[5].MemoryDisplacement64, 4);
        return copy[1].IPRelativeMemoryAddress == image && copyEntry is { Length: 4 }
            && copy[1].IPRelativeMemoryAddress + BitConverter.ToUInt32(copyEntry, 0) == copy[8].IP;
    }

    internal static bool Matches(IReadOnlyList<Instruction> body, string template) => Normalize(body) == template;

    internal static string Normalize(IReadOnlyList<Instruction> body)
    {
        if (body.Count == 0) return "";
        return string.Join("\n", body.Select(original =>
        {
            var instruction = original;
            if (instruction.IsIPRelativeMemoryOperand) instruction.MemoryDisplacement64 = 0;
            if (instruction.Mnemonic == Mnemonic.Call && instruction.Op0Kind == OpKind.NearBranch64) instruction.NearBranch64 = 0;
            else if (instruction.Op0Kind == OpKind.NearBranch64) instruction.NearBranch64 -= body[0].IP;
            if (instruction.MemoryBase == Register.R10 && instruction.MemoryIndex is Register.RAX or Register.R8 && instruction.MemoryIndexScale == 4)
                instruction.MemoryDisplacement64 = 0;
            return X86InstructionSet.FormatInstruction(instruction);
        }));
    }
}
