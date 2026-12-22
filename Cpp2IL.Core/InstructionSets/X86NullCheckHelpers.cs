using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86NullCheckHelpers
{
    internal static ulong GetThrowTarget(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || !pe.TryReadReadOnlyExecutableBytes(address, 64, out var bytes)) return 0;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var body = new List<Instruction>();
        for (var index = 0; index < 7; index++)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return 0;
            body.Add(instruction);
        }
        return FindThrowTarget(body);
    }

    // The non-null path returns without touching the argument. The null path
    // reaches exactly one throw helper, with no intervening observable work.
    internal static ulong FindThrowTarget(IReadOnlyList<Instruction> body)
    {
        if (body.Count != 7) return 0;
        for (var index = 0; index < body.Count; index++)
            if (body[index].IsInvalid || body[index].HasLockPrefix || body[index].HasRepPrefix || body[index].HasRepnePrefix
                || body[index].SegmentPrefix != Register.None
                || index > 0 && body[index - 1].NextIP != body[index].IP) return 0;
        if (!Stack(body[0], Mnemonic.Sub)
            || body[1].Mnemonic != Mnemonic.Test || body[1].Op0Kind != OpKind.Register || body[1].Op1Kind != OpKind.Register
            || body[1].Op0Register != Register.RCX || body[1].Op1Register != Register.RCX
            || body[2].Mnemonic != Mnemonic.Je || body[2].Op0Kind != OpKind.NearBranch64
            || body[2].NearBranchTarget != body[5].IP || !Stack(body[3], Mnemonic.Add)
            || body[4].Code != Code.Retnq || body[4].OpCount != 0
            || body[5].Mnemonic != Mnemonic.Call || body[5].Op0Kind != OpKind.NearBranch64
            || body[6].Code != Code.Int3) return 0;
        return body[5].NearBranchTarget;
    }

    private static bool Stack(Instruction instruction, Mnemonic mnemonic) => instruction.Mnemonic == mnemonic
        && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == Register.RSP
        && instruction.Op1Kind == OpKind.Immediate8to64 && instruction.Immediate8to64 == 0x28;
}
