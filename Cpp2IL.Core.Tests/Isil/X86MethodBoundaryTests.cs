using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86MethodBoundaryTests
{
    [Test]
    public void CodeRvaInsideAnImmediateCannotTruncateLaterInstructions()
    {
        // At 0x180001000 the aligned immediate 0x1008 looks like a
        // pointer into this function. Its following addition and ret are code.
        var bytes = Convert.FromHexString("909090B8081000004883C007C3CCCCCC");
        var length = X86Utils.GetMethodCodeLength(bytes, 0, bytes.Length);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes[..length]));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)length) instructions.Add(decoder.Decode());
        Assert.That(instructions[^1].Mnemonic, Is.EqualTo(Mnemonic.Ret));
        Assert.That(instructions[^2].Mnemonic, Is.EqualTo(Mnemonic.Add));
        Assert.That(instructions[3].GetImmediate(1), Is.EqualTo(0x1008));
        Assert.That(instructions, Has.Count.EqualTo(6));
    }

    [Test]
    public void OnlyPaddingAtTheEndOfTheFunctionIsRemoved()
    {
        var bytes = Convert.FromHexString("90CCC3CCCC");
        Assert.That(X86Utils.GetMethodCodeLength(bytes, 0, bytes.Length), Is.EqualTo(3));
    }

    [Test]
    public void ABranchDisplacementEqualToInt3CannotBeRemovedAsPadding()
    {
        var bytes = Enumerable.Repeat((byte)0x90, 51).Concat(Convert.FromHexString("EBCCCCCCCCCC")).ToArray();
        Assert.That(X86Utils.GetMethodCodeLength(bytes, 0, bytes.Length), Is.EqualTo(53));
    }
}
