using System;
using System.Collections.Concurrent;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// The complete MSVC Object::NewAllocSpecific body returns the newly allocated
// object only after Runtime::ClassInit. This is a runtime API proof: native GC,
// layout, finalizer and profiler mechanisms remain managed runtime effects.
internal static class X86ObjectAllocatorInitialization
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, bool>> Cache = new();
    private const int InitializerCall = 0xfd;
    private const string Pattern =
        "48 89 5c 24 18 57 48 83 ec 30 48 8b d9 e8 ?? ?? ?? ?? 48 83 7b 60 00 74 0d f6 83 32 01 00 00 08 74 04 48 8b 5b 40 " +
        "f6 83 32 01 00 00 20 8b 8b f8 00 00 00 75 5a 33 d2 e8 ?? ?? ?? ?? 33 d2 48 8b f8 48 89 18 48 8d 48 10 48 89 50 08 " +
        "44 8b 83 f8 00 00 00 41 81 f8 80 00 00 00 73 28 49 03 c0 4c 8b c0 4c 2b c1 49 83 c0 07 49 c1 e8 03 48 3b c8 4c 0f 47 c2 " +
        "4d 85 c0 74 3a 49 c1 e0 03 e8 ?? ?? ?? ?? eb 2f 49 83 c0 f0 e8 ?? ?? ?? ?? eb 24 48 83 7b 08 00 74 0d 48 8b d3 e8 ?? ?? ?? ?? " +
        "48 8b f8 eb 18 ba 01 00 00 00 e8 ?? ?? ?? ?? 48 8b f8 48 89 18 f0 48 ff 05 ?? ?? ?? ?? f6 83 33 01 00 00 02 74 1e " +
        "48 8d 44 24 40 48 8b cf 4c 8d 4c 24 48 48 89 44 24 20 48 8d 15 ?? ?? ?? ?? e8 ?? ?? ?? ?? 8b 05 ?? ?? ?? ?? c1 e8 07 a8 01 74 0b " +
        "48 8b d3 48 8b cf e8 ?? ?? ?? ?? 48 8b cb e8 ?? ?? ?? ?? 48 8b 5c 24 50 48 8b c7 48 83 c4 30 5f c3";
    private static readonly int[] Bytes = Array.ConvertAll(Pattern.Split(' '), item => item == "??" ? -1 : Convert.ToInt32(item, 16));

    internal static bool Prove(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet) return false;
        return Cache.GetValue(app, _ => new()).GetOrAdd(address, target =>
        {
            for (var depth = 0; depth < 6; depth++)
            {
                if (!pe.TryReadReadOnlyExecutableBytes(target, 5, out var prefix)) return false;
                if (prefix[0] != 0xe9)
                    return pe.TryReadReadOnlyExecutableBytes(target, Bytes.Length, out var body)
                        && Match(body, target, callee => X86ClassInitHelpers.IsClassInitializer(app, callee));
                var next = unchecked((ulong)((long)target + 5 + BitConverter.ToInt32(prefix, 1)));
                if (next == target || next == 0) return false;
                target = next;
            }
            return false;
        });
    }

    internal static bool Match(ReadOnlySpan<byte> body, ulong address, Func<ulong, bool> isInitializer)
    {
        if (body.Length < Bytes.Length) return false;
        for (var index = 0; index < Bytes.Length; index++)
            if (Bytes[index] >= 0 && body[index] != Bytes[index]) return false;
        var target = unchecked((ulong)((long)address + InitializerCall + 5 + BitConverter.ToInt32(body.Slice(InitializerCall + 1, 4).ToArray(), 0)));
        return isInitializer(target);
    }
}
