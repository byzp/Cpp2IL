using System;
using System.Collections.Generic;
using Iced.Intel;

namespace Cpp2IL.Core.Analysis;

// Full Win64 float-component conversion bodies. The outlined form spills its
// unused MethodInfo input into its private home area, then overwrites the four
// bytes it reads there with the packed result. No home address escapes. All
// component accesses, branches, rounding calls and nonvolatile saves must match.
internal static class NativePackedByteConversionProof
{
    private static readonly IReadOnlyList<Instruction> Outlined = Decode(
        "488bc448895010534881ec80000000f30f1001488bd90f2970e80f57f60f2ff00f2978d8"
        + "f30f103d00000000440f2940c8440f2948b8440f2950a8440f295898770a0f2fc776080f28c7eb030f57c0"
        + "f3440f101d00000000f3410f59c3e800000000440f28d0f30f1043040f2ff0770a0f2fc776080f28c7eb030f57c0"
        + "f3410f59c3e800000000440f28c8f30f1043080f2ff0770a0f2fc776080f28c7eb030f57c0"
        + "f3410f59c3e800000000440f28c0f30f10430c0f2ff0770a0f2fc776080f28c7eb030f57c0"
        + "f3410f59c3e800000000f3440f2cc0f3410f2cd0448884249b000000f3410f2cc98894249a000000"
        + "f3410f2cc2888c2499000000888424980000008b842498000000"
        + "0f287424700f287c2460440f28442450440f284c2440440f28542430440f285c24204881c4800000005bc3");
    private static readonly IReadOnlyList<Instruction> Canonical = Decode(
        "40534881ec80000000f30f1001488bd90f297424700f57f60f2ff00f297c2460"
        + "f30f103d00000000440f29442450440f294c2440440f29542430440f295c2420770a0f2fc776080f28c7eb030f57c0"
        + "f3440f101d00000000f3410f59c3e800000000440f28d0f30f1043040f2ff0770a0f2fc776080f28c7eb030f57c0"
        + "f3410f59c3e800000000440f28c8f30f1043080f2ff0770a0f2fc776080f28c7eb030f57c0"
        + "f3410f59c3e800000000440f28c0f30f10430c0f2ff0770a0f2fc776080f28c7eb030f57c0"
        + "f3410f59c3e800000000f3440f2cc0f3410f2cd04488842493000000f3410f2cc988942492000000"
        + "f3410f2cc2888c2491000000888424900000008b842490000000"
        + "0f287424700f287c2460440f28442450440f284c2440440f28542430440f285c24204881c4800000005bc3");

    internal static bool AreEquivalent(IReadOnlyList<Instruction> outlined, IReadOnlyList<Instruction> canonical)
    {
        var external = new Queue<(FlowControl Flow, ulong Address)>();
        if (!NativeOutlinedHelperRecovery.MatchesTemplate(outlined, Outlined, (_, instruction) =>
        {
            external.Enqueue((instruction.FlowControl, instruction.IsIPRelativeMemoryOperand
                ? instruction.IPRelativeMemoryAddress : instruction.NearBranchTarget));
            return true;
        })) return false;
        return NativeOutlinedHelperRecovery.MatchesTemplate(canonical, Canonical, (_, instruction) =>
        {
            if (external.Count == 0) return false;
            var expected = external.Dequeue();
            return expected == (instruction.FlowControl, instruction.IsIPRelativeMemoryOperand
                ? instruction.IPRelativeMemoryAddress : instruction.NearBranchTarget);
        }) && external.Count == 0;
    }

    private static IReadOnlyList<Instruction> Decode(string hex)
    {
        var bytes = new byte[hex.Length / 2];
        for (var index = 0; index < bytes.Length; index++) bytes[index] = Convert.ToByte(hex.Substring(index * 2, 2), 16);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)bytes.Length) instructions.Add(decoder.Decode());
        return instructions;
    }
}
