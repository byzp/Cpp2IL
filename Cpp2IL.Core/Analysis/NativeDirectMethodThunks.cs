using System;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A single immutable JMP preserves every incoming argument and the complete
// registered method body. Do not treat arbitrary forwarding wrappers as thunks.
internal static class NativeDirectMethodThunks
{
    internal static bool Matches(ApplicationAnalysisContext app, ulong address, ulong target)
    {
        if (address == 0 || target == 0 || app.Binary is not PE { is32Bit: false } pe
            || app.InstructionSet is not X86InstructionSet) return false;
        if (address == target) return true;
        return Matches(address, target, (entry, size) => pe.IsExceptionHandlerFree(entry)
            && pe.TryReadReadOnlyExecutableBytes(entry, size, out var bytes) ? bytes : null);
    }

    internal static bool Matches(ulong address, ulong target, Func<ulong, int, byte[]?> read)
    {
        if (address == 0 || target == 0 || address == target) return false;
        if (read(address, 5) is not { Length: 5 } bytes) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var jump = decoder.Decode();
        return jump.Code == Code.Jmp_rel32_64 && jump.Length == 5 && jump.NearBranchTarget == target;
    }
}
