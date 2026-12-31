using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

internal static class NativeSingleRoundingRecovery
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, MethodAnalysisContext> Targets = new();
    private sealed class Target(ApplicationAnalysisContext app) : InjectedMethodAnalysisContext(app.SystemTypes.SystemSingleType,
        "Cpp2IL_RoundSingle", app.SystemTypes.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static,
        [app.SystemTypes.SystemSingleType]);
    private static readonly IReadOnlyList<Instruction> Template = Decode(
        "4883ec380f29742420488d5424480f28f00f57c90f2ff10f57c0f30f5ac6724fe800000000"
        + "660f2e05000000007a277525f20f10442448f2480f2cc0660f5ac0a8017471f30f580500000000"
        + "0f287424204883c438c3f30f5835000000000f28c60f287424204883c438e900000010"
        + "e800000000660f2e05000000007a277525f20f10442448f2480f2cc0660f5ac0a8017422"
        + "f30f5c05000000000f287424204883c438c3f30f5c35000000000f28c6e8000000000f287424204883c438c3");
    private static readonly IReadOnlyList<Instruction> CeilingTemplate = Decode(
        "4533c0f30f114424088b5424088bc20fbaf01f3bd0410f95c03d0000804b720e3d0000807f76658bcae900000010"
        + "3d0000803f732385c074534585c07410c744240800000080f30f10442408eb3ef30f100500000000eb34"
        + "8bc2b996000000c1e8172bc8b801000000d3e0ffc8f7d023c289442408f30f104424084585c0750c3bd07408f30f580500000000c3");
    private static readonly IReadOnlyList<Instruction> QuietNaNTemplate = Decode("0fbae916894c2408f30f10442408c3");

    internal static bool IsTarget(MethodAnalysisContext method) => method is Target;

    // A leaf kernel can legitimately have no unwind entry. These templates
    // prove every path, with only ABI home-space scratch and a pure quiet-NaN
    // tail. The return of a negative subunit input must remain negative zero.
    internal static bool IsCeilingKernel(IReadOnlyList<Instruction> body, Func<ulong, uint?> constant,
        Func<ulong, IReadOnlyList<Instruction>?> quietNaN) =>
        NativeOutlinedHelperRecovery.MatchesTemplate(body, CeilingTemplate, (index, instruction) => index switch
        {
            12 => quietNaN(instruction.NearBranchTarget) is { } helper
                && NativeOutlinedHelperRecovery.MatchesTemplate(helper, QuietNaNTemplate, (_, _) => false),
            22 or 39 => constant(instruction.IPRelativeMemoryAddress) == 0x3F800000U,
            _ => false,
        });

    internal static bool IsKernel(IReadOnlyList<Instruction> body, Func<ulong, int, ulong?> constant,
        Func<ulong, string, bool> call)
    {
        ulong modf = 0;
        return NativeOutlinedHelperRecovery.MatchesTemplate(body, Template, (index, instruction) => index switch
        {
            9 => SetModf(instruction.NearBranchTarget),
            27 => instruction.NearBranchTarget == modf && call(modf, "ModF"),
            10 => constant(instruction.IPRelativeMemoryAddress, 8) == 0x3FE0000000000000UL,
            28 => constant(instruction.IPRelativeMemoryAddress, 8) == 0xBFE0000000000000UL,
            18 or 36 => constant(instruction.IPRelativeMemoryAddress, 4) == 0x3F800000U,
            22 or 40 => constant(instruction.IPRelativeMemoryAddress, 4) == 0x3F000000U,
            26 => call(instruction.NearBranchTarget, "Floor"),
            42 => call(instruction.NearBranchTarget, "Ceiling"),
            _ => false,
        });
        bool SetModf(ulong address) { modf = address; return address != 0 && call(address, "ModF"); }
    }

    internal static MethodAnalysisContext? Find(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe || pe.GetRuntimeFunctionRange(address) is not { } range
            || range.Start != address || range.End - address != 191 || !pe.IsExceptionHandlerFree(address)
            || !pe.TryReadReadOnlyExecutableBytes(address, 191, out var bytes)) return null;
        var body = Decode(bytes, address);
        if (body.Any(instruction => instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP))
            || !IsKernel(body, (va, length) => pe.TryReadReadOnlyUnrelocatedBytes(va, length, out var value)
                ? length == 8 ? BitConverter.ToUInt64(value, 0) : BitConverter.ToUInt32(value, 0) : null, IsMathCall)) return null;
        return Targets.GetValue(app, context => new Target(context));

        bool IsMathCall(ulong target, string operation)
        {
            if (app.MethodsByAddress.TryGetValue(target, out var methods) && methods.Count != 0
                && methods.All(method => method.IsStatic && method.Name == operation
                    && method.DeclaringType?.FullName is "System.Math" or "System.MathF"
                    && (operation == "ModF" ? method.ReturnType.FullName == "System.Double" && method.Parameters.Count == 2
                        && method.Parameters[0].ParameterType.FullName == "System.Double"
                        && method.Parameters[1].ParameterType.FullName == "System.Double*"
                        : method.ReturnType.FullName == "System.Single" && method.Parameters.Count == 1
                            && method.Parameters[0].ParameterType.FullName == "System.Single"))) return true;
            if (operation == "Ceiling" && ReadLeaf(target, 141) is { } ceiling
                && IsCeilingKernel(ceiling, va => pe.TryReadReadOnlyUnrelocatedBytes(va, 4, out var value)
                    ? BitConverter.ToUInt32(value, 0) : null, va => ReadLeaf(va, 15))) return true;
            if (operation == "ModF" || !pe.TryReadReadOnlyExecutableBytes(target, 6, out var thunk)) return false;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(thunk)); decoder.IP = target;
            var jump = decoder.Decode();
            return jump.Code == Code.Jmp_rm64 && jump.IsIPRelativeMemoryOperand && jump.MemorySize.GetSize() == 8
                && pe.GetImportByAddress(jump.IPRelativeMemoryAddress) is { } import
                && string.Equals(import.Name, operation == "Floor" ? "floorf" : "ceilf", StringComparison.Ordinal)
                && (import.Module.StartsWith("api-ms-win-crt-math-", StringComparison.OrdinalIgnoreCase)
                    || string.Equals(import.Module, "ucrtbase.dll", StringComparison.OrdinalIgnoreCase));
        }

        IReadOnlyList<Instruction>? ReadLeaf(ulong va, int size)
        {
            if (pe.GetRuntimeFunctionRange(va) is { } interval
                && (interval.Start != va || interval.End - va != (ulong)size || !pe.IsExceptionHandlerFree(va))) return null;
            if (!pe.TryReadReadOnlyExecutableBytes(va, size, out var data)) return null;
            var instructions = Decode(data, va);
            return instructions.Any(instruction => instruction.IsInvalid) ? null : instructions;
        }
    }

    private static IReadOnlyList<Instruction> Decode(string hex)
    {
        var bytes = new byte[hex.Length / 2];
        for (var index = 0; index < bytes.Length; index++) bytes[index] = Convert.ToByte(hex.Substring(index * 2, 2), 16);
        return Decode(bytes, 0);
    }

    private static IReadOnlyList<Instruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }
}
