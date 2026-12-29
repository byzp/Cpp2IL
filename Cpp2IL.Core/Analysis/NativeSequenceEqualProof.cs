using System;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// The complete MSVC byte comparison covers every byte, using whole words and
// an overlapping final word for larger counts. Its only managed initializer
// is an independently proved empty UIntPtr constructor.
internal static class NativeSequenceEqualProof
{
    private sealed record Result(bool Value);
    private static readonly ConditionalWeakTable<MethodAnalysisContext, Result> Cache = new();
    private static readonly byte[] Pattern = Hex(
        "405356574883EC20803D0000000000498BD8488BFA488BF17518488D0D00000000E800000000F0830C2400C605000000000148896C24404C896424484C897424504C897C2458483BF7742F4883FB0873474885DB7424488BCF482BF70F1F40000FB60138040E0F859C00000048FFC1488BC1482BC7483BD877E6B0014C8B7C24584C8B7424504C8B642448488B6C24404883C4205F5E5BC34C8D73F84D85F6743F4C8BE6488BDF4C2BE7660F1F440000488B0D000000004A8B2C234C8B3B83B9E0000000007505E800000000493BEF75374883C308488BC3482BC74C3BF077D0488B0D00000000498B1C36498B3C3E83B9E0000000007505E800000000483BDF0F94C0E974FFFFFF32C0E96DFFFFFF");
    private static readonly int[] Relocations = [0x0a, 0x1d, 0x22, 0x2d, 0xb3, 0xc8, 0xe3, 0xf9];

    internal static bool TryProve(MethodAnalysisContext method) => Cache.GetValue(method, Prove).Value;

    internal static byte[] Template() => (byte[])Pattern.Clone();

    private static byte[] Hex(string value) => Enumerable.Range(0, value.Length / 2)
        .Select(index => Convert.ToByte(value.Substring(index * 2, 2), 16)).ToArray();

    internal static bool MatchesCode(byte[] bytes)
    {
        if (bytes.Length != Pattern.Length) return false;
        for (var index = 0; index < Pattern.Length; index++)
            if (!Relocations.Any(offset => index >= offset && index < offset + 4) && bytes[index] != Pattern[index]) return false;
        return true;
    }

    private static Result Prove(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (!method.IsStatic || method.IsVirtual || method.GenericParameters.Count != 0 || method.Name != "SequenceEqual"
            || method.ReturnType.FullName != "System.Boolean" || method.DeclaringType?.FullName != "System.SpanHelpers"
            || method.DeclaringType.DeclaringAssembly.Name != "mscorlib" || method.DeclaringType.Definition?.HasCctor == true
            || method.Parameters.Count != 3
            || method.Parameters[0].ParameterType is not ByRefTypeAnalysisContext { ElementType.FullName: "System.Byte" }
            || method.Parameters[1].ParameterType is not ByRefTypeAnalysisContext { ElementType.FullName: "System.Byte" }
            || method.Parameters[2].ParameterType.FullName != "System.UInt64"
            || method.UnderlyingPointer == 0 || app.Binary is not PE { is32Bit: false } pe
            || !pe.IsExceptionHandlerFree(method.UnderlyingPointer)
            || !pe.TryReadReadOnlyExecutableBytes(method.UnderlyingPointer, Pattern.Length, out var bytes)
            || !pe.TryReadReadOnlyUnrelocatedBytes(method.UnderlyingPointer, Pattern.Length, out _)) return new(false);
        if (!MatchesCode(bytes)) return new(false);
        var body = X86Utils.Disassemble(bytes, method.UnderlyingPointer, false).ToDictionary(instruction => checked((int)(instruction.IP - method.UnderlyingPointer)));
        var flag = body[8].IPRelativeMemoryAddress;
        if (!pe.IsUnwrittenWritableZeroFilledByte(flag) || body[0x2b].IPRelativeMemoryAddress != flag
            || body[0x21].NearBranchTarget != app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_initialize_runtime_metadata
            || !X86ClassInitHelpers.IsClassInitializer(app, body[0xc7].NearBranchTarget)
            || !X86ClassInitHelpers.IsClassInitializer(app, body[0xf8].NearBranchTarget)) return new(false);
        var slot = body[0x1a].IPRelativeMemoryAddress;
        if (body[0xb0].IPRelativeMemoryAddress != slot || body[0xe0].IPRelativeMemoryAddress != slot
            || app.LibCpp2IlContext.GetRawTypeGlobalByAddress(slot) is not { Type: LibCpp2IL.MetadataUsageType.TypeInfo, IsValid: true } usage)
            return new(false);
        var type = app.ResolveIl2CppType(usage.AsType());
        if (type.FullName != "System.UIntPtr" || type.DeclaringAssembly.Name != "mscorlib") return new(false);
        var constructors = type.Methods.Where(candidate => candidate.Name == ".cctor").ToArray();
        if (constructors.Length != 1 || constructors[0].UnderlyingPointer == 0
            || !pe.IsExceptionHandlerFree(constructors[0].UnderlyingPointer)
            || !pe.TryReadReadOnlyExecutableBytes(constructors[0].UnderlyingPointer, 3, out var initializer)
            || !(initializer[0] == 0xc3 || initializer[0] == 0xc2 && initializer[1] == 0 && initializer[2] == 0)) return new(false);
        return new(true);
    }
}
