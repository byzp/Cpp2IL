using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86SimdRegisterInputTests
{
    [TestCase("c3", Register.XMM1, true)]
    [TestCase("c3", Register.XMM0, false)]
    [TestCase("66 0f ef c0 c3", Register.XMM0, true)]
    [TestCase("0f 57 c9 c3", Register.XMM1, true)]
    [TestCase("66 0f 57 c9 c3", Register.XMM1, true)]
    [TestCase("c5 f1 ef c9 c3", Register.XMM1, true)]
    [TestCase("0f 28 ca c3", Register.XMM1, true)]
    [TestCase("f3 0f 10 08 c3", Register.XMM1, true)]
    [TestCase("f2 0f 10 08 c3", Register.XMM1, true)]
    [TestCase("f3 0f 10 ca 66 48 0f 7e c8 c3", Register.XMM1, false)]
    [TestCase("0f 12 ca 66 48 0f 7e c8 c3", Register.XMM1, false)]
    [TestCase("66 48 0f 7e c8 c3", Register.XMM1, false)]
    [TestCase("f2 0f 11 09 c3", Register.XMM1, false)]
    [TestCase("66 0f 3a 16 c8 01 c3", Register.XMM1, false)]
    [TestCase("c5 fc 11 08 c3", Register.XMM1, false)]
    [TestCase("c5 f8 77 66 48 0f 7e c8 c3", Register.XMM1, false)]
    [TestCase("74 05 0f 57 c9 c3 90 66 48 0f 7e c8 c3", Register.XMM1, false)]
    [TestCase("ff d0 c3", Register.XMM1, false)]
    [TestCase("0f ae 01 c3", Register.XMM1, false)]
    [TestCase("48 0f ae 01 c3", Register.XMM1, false)]
    [TestCase("0f ae 21 c3", Register.XMM1, false)]
    [TestCase("0f ae 31 c3", Register.XMM1, false)]
    [TestCase("0f c7 21 c3", Register.XMM1, false)]
    [TestCase("0f c7 29 c3", Register.XMM1, false)]
    public void SimdInputsRequireAFullIndependentWriteOnEveryObservedPath(string bytes, Register register, bool expected)
    {
        var proof = Inputs(Decode(bytes, 0x1000));
        Assert.That(proof.DoesNotRead(0x1000, register), Is.EqualTo(expected));
        Assert.That(proof.DoesNotRead(0x1000, register), Is.EqualTo(expected), "cached result");
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void AReturningCalleeDoesNotProveThatItClobberedTheVectorInput(bool readAfterCall, bool ignored)
    {
        var caller = Decode("e8 fb 0f 00 00 " + (readAfterCall ? "66 48 0f 7e c8 " : "") + "c3", 0x1000);
        var callee = Decode("0f 57 c9 c3", 0x2000);
        Assert.That(Inputs(caller.Concat(callee)).DoesNotRead(0x1000, Register.XMM1), Is.EqualTo(ignored));
    }

    [Test]
    public void ADirectCalleeCanReadAnInputBeforeItsCallerOverwritesIt()
    {
        var caller = Decode("e8 fb 0f 00 00 0f 57 c9 c3", 0x1000);
        var callee = Decode("66 48 0f 7e c8 c3", 0x2000);
        Assert.That(Inputs(caller.Concat(callee)).DoesNotRead(0x1000, Register.XMM1), Is.False);
    }

    private static X86RegisterInputs Inputs(IEnumerable<Instruction> instructions)
    {
        var map = instructions.ToDictionary(instruction => instruction.IP);
        return new X86RegisterInputs(address => map.TryGetValue(address, out var instruction) ? instruction : null);
    }

    private static Instruction[] Decode(string program, ulong address)
    {
        var bytes = program.Split(' ').Select(item => Convert.ToByte(item, 16)).ToArray();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result.ToArray();
    }
}
