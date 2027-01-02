using System;
using System.Collections.Generic;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

internal static class NativeDoubleRoundingRecovery
{
    private sealed class DoubleTarget(ApplicationAnalysisContext app) : InjectedMethodAnalysisContext(app.SystemTypes.SystemDoubleType,
        "Cpp2IL_RoundDouble", app.SystemTypes.SystemDoubleType, MethodAttributes.Public | MethodAttributes.Static,
        [app.SystemTypes.SystemDoubleType]);
    private sealed class IntegerTarget(ApplicationAnalysisContext app) : InjectedMethodAnalysisContext(app.SystemTypes.SystemInt32Type,
        "Cpp2IL_RoundToInt", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
        [app.SystemTypes.SystemSingleType]);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, DoubleTarget> DoubleTargets = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, IntegerTarget> IntegerTargets = new();

    internal static bool IsDoubleTarget(MethodAnalysisContext method) => method is DoubleTarget;
    internal static bool IsIntegerTarget(MethodAnalysisContext method) => method is IntegerTarget;
    internal static MethodAnalysisContext GetIntegerTarget(ApplicationAnalysisContext app) => IntegerTargets.GetValue(app, context => new IntegerTarget(context));

    private static readonly IReadOnlyList<Instruction> Template = Decode(
        "4883ec380f57c90f29742420660f2fc1488d5424400f28f0724be8d9774a00f20f100d79323307660f2ec17a237521"
        + "f20f10442440f2480f2cc0a8017469f20f58051a3333070f287424204883c438c3f20f58f10f28c60f287424204883c438e903994c00"
        + "e88e774a00660f2e053e3d33077a237521f20f10442440f2480f2cc0a8017422f20f5c05d33233070f287424204883c438c3"
        + "f20f5c35013233070f28c6e889544c000f287424204883c438c3");
    private static readonly IReadOnlyList<Instruction> FractionTemplate = Decode(
        "48b9ffffffffffffff7ff20f114424084c8b4424080f28c8498bc04823c148b90000000000004043483bc1723548b9000000000000f07f"
        + "f20f1102483bc17609f20f58c9e99200000048b800000000000000804c23c04c89442408f20f10442408c3"
        + "48b9000000000000f03f483bc1731e48b800000000000000804c23c04c89442408f20f10442408f20f1102eb4c"
        + "498bc0b93300000048c1e8342ac8b80100000048d3e048ffc848f7d04923c04889442408f20f10542408660f2ecaf20f1112"
        + "7a1475120f57c0660f2fc17609f20f1005c2c3e806c3f20f5cca0f28c1c3");
    private static readonly IReadOnlyList<Instruction> CeilingTemplate = Decode(
        "4533c0f20f11442408488b54240848b9ffffffffffffff7f488bc24823c148b90000000000004043483bd0410f95c0483bc17217"
        + "48b9000000000000f07f483bc1767e488bcae9d96dffff48b9000000000000f03f483bc1732b4885c074624d85c07417"
        + "48b800000000000000804889442408f20f10442408eb46f20f1005addde606eb3c488bc2b93300000048c1e8342ac8b801000000"
        + "48d3e048ffc848f7d04823c24889442408f20f104424084d85c0750d483bc27408f20f58056fdde606c3");
    private static readonly IReadOnlyList<Instruction> QuietNaNTemplate = Decode("48b80000000000000800480bc848894c2408f20f10442408c3");

    internal static bool IsKernel(IReadOnlyList<Instruction> body, Func<ulong, ulong?> constant, Func<ulong, string, bool> call)
    {
        ulong fraction = 0;
        return NativeOutlinedHelperRecovery.MatchesTemplate(body, Template, (index, instruction) => index switch
        {
            7 => SetFraction(instruction.NearBranchTarget),
            25 => instruction.NearBranchTarget == fraction && call(fraction, "Fraction"),
            8 or 37 => constant(instruction.IPRelativeMemoryAddress) == 0x3FE0000000000000UL,
            26 => constant(instruction.IPRelativeMemoryAddress) == 0xBFE0000000000000UL,
            16 or 33 => constant(instruction.IPRelativeMemoryAddress) == 0x3FF0000000000000UL,
            24 => call(instruction.NearBranchTarget, "Floor"),
            39 => call(instruction.NearBranchTarget, "Ceiling"),
            _ => false,
        });
        bool SetFraction(ulong address) { fraction = address; return address != 0 && call(address, "Fraction"); }
    }

    internal static bool IsFractionKernel(IReadOnlyList<Instruction> body, Func<ulong, ulong?> constant) =>
        NativeOutlinedHelperRecovery.MatchesTemplate(body, FractionTemplate,
            (index, instruction) => index == 47 && constant(instruction.IPRelativeMemoryAddress) == 0x8000000000000000UL);

    internal static bool IsCeilingKernel(IReadOnlyList<Instruction> body, Func<ulong, ulong?> constant,
        Func<ulong, IReadOnlyList<Instruction>?> quietNaN) =>
        NativeOutlinedHelperRecovery.MatchesTemplate(body, CeilingTemplate, (index, instruction) => index switch
        {
            15 => quietNaN(instruction.NearBranchTarget) is { } helper
                && NativeOutlinedHelperRecovery.MatchesTemplate(helper, QuietNaNTemplate, (_, _) => false),
            27 or 44 => constant(instruction.IPRelativeMemoryAddress) == 0x3FF0000000000000UL,
            _ => false,
        });

    // Read every path within the unwind-bounded wrapper. Leaf dependencies
    // have exact complete templates, including signed zero and quiet NaNs.
    internal static MethodAnalysisContext? Find(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe || pe.GetRuntimeFunctionRange(address) is not { } range
            || range.Start != address || range.End - address != 177 || ReadBody(address, 177) is not { } body
            || !IsKernel(body, Constant, Call)) return null;
        return DoubleTargets.GetValue(app, context => new DoubleTarget(context));

        ulong? Constant(ulong va) => pe.TryReadReadOnlyUnrelocatedBytes(va, 8, out var bytes) ? BitConverter.ToUInt64(bytes, 0) : null;
        bool Call(ulong va, string operation) => operation switch
        {
            "Fraction" => ReadBody(va, 223) is { } fraction && IsFractionKernel(fraction, Constant),
            "Floor" => ReadBody(va, 176) is { } floor
                && NativeOutlinedHelperRecovery.IsUcrtFloorKernel(floor, Constant, target => ReadBody(target, 25)),
            "Ceiling" => ReadBody(va, 194) is { } ceiling && IsCeilingKernel(ceiling, Constant, target => ReadBody(target, 25)),
            _ => false,
        };
        IReadOnlyList<Instruction>? ReadBody(ulong va, int size)
        {
            if (pe.GetRuntimeFunctionRange(va) is { } interval && (interval.Start != va || interval.End - va != (ulong)size)
                || !pe.IsExceptionHandlerFree(va) || !pe.TryReadReadOnlyExecutableBytes(va, size, out var bytes)) return null;
            var instructions = Decode(bytes, va);
            foreach (var instruction in instructions)
                if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return null;
            return instructions;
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
        var instructions = new List<Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) instructions.Add(decoder.Decode());
        return instructions;
    }
}
