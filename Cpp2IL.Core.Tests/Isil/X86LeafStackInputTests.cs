using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86LeafStackInputTests
{
    [TestCase("c3", true)]
    [TestCase("488b442428c3", false)]
    [TestCase("8b44242cc3", false)]
    [TestCase("0fb644242fc3", false)]
    [TestCase("668b442427c3", false)]
    [TestCase("488b442420c3", true)]
    [TestCase("488b442430c3", true)]
    [TestCase("4883ec20488b4424484883c420c3", false)]
    [TestCase("4883ec20488b4424404883c420c3", true)]
    [TestCase("50488b44243058c3", false)]
    [TestCase("50488b44242858c3", true)]
    [TestCase("488d442428c3", false)]
    [TestCase("4889e0c3", false)]
    [TestCase("488b4424284831c0c3", false)]
    [TestCase("e8fb0f0000c3", false)]
    [TestCase("ff2500000000", false)]
    [TestCase("ebfe", true)]
    [TestCase("85c97406488b442428c3c3", false)]
    [TestCase("85c97406488b442420c3c3", true)]
    [TestCase("4883ec20c3", false)]
    [TestCase("4889c4c3", false)]
    public void EveryLeafPathMustAvoidTheActualIncomingStackBytes(string hex, bool expected)
    {
        var proof = Inputs(hex);
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.EqualTo(expected));
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.EqualTo(expected));
    }

    [TestCase("48b80020000000000000488b00c3", true)]
    [TestCase("48b80020000000000000488b00488b00c3", false)]
    [TestCase("48b80040000000000000488b00c3", false)]
    [TestCase("488b00c3", false)]
    [TestCase("83e13f48b80020000000000000488d04c8488b00c3", true)]
    [TestCase("48b80020000000000000488d04c8488b00c3", false)]
    [TestCase("83e13f48b8f8ffffffffffffff488d04c8488b00c3", false)]
    public void OnlyCompleteBoundedImageReadsAreDisjointFromTheFrame(string hex, bool expected)
    {
        Assert.That(Inputs(hex).DoesNotRead(0x1000, 0x28), Is.EqualTo(expected));
    }

    [Test]
    public void TheImageProofMustCoverEveryPossibleIndexedByte()
    {
        const string hex = "83e13f48b80020000000000000488d04c8488b00c3";
        var spans = new List<(ulong Address, int Size)>();
        var proof = Inputs(hex, (address, size) => { spans.Add((address, size)); return address >= 0x2000 && address + (ulong)size <= 0x2200; });
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.True);
        Assert.That(spans, Does.Contain((0x2000UL, 512)));
        proof = Inputs(hex, (address, size) => address >= 0x2000 && address + (ulong)size < 0x2200);
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.False);
    }

    [Test]
    public void ConditionalWritesCannotInventACompleteImageBase()
    {
        var proof = Inputs("48b80020000000000000480f44c1488b00c3");
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.False);
        proof = Inputs("48b80020000000000000b000488b00c3");
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.False);
    }

    [Test]
    public void LocalHandlersMissingInstructionsAndBudgetsRequireMoreEvidence()
    {
        var native = Decode("488b442420c3", 0x1000).ToDictionary(instruction => instruction.IP);
        var proof = new X86LeafStackInputs(address => native.GetValueOrDefault(address), (_, _) => false, handlerFree: _ => false);
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.False);
        proof = new X86LeafStackInputs(address => native.TryGetValue(address, out var instruction) ? instruction : null, (_, _) => false, maximumInstructions: 1);
        Assert.That(proof.DoesNotRead(0x1000, 0x28), Is.False);
        Assert.That(Inputs("eb7f").DoesNotRead(0x1000, 0x28), Is.False);
        Assert.That(Inputs("c3").DoesNotRead(0x1000, 0x20), Is.False);
        Assert.That(Inputs("c3").DoesNotRead(0x1000, 0x29), Is.False);
    }

    private static X86LeafStackInputs Inputs(string hex, Func<ulong, int, bool>? image = null)
    {
        var native = Decode(hex, 0x1000).ToDictionary(instruction => instruction.IP);
        return new X86LeafStackInputs(address => native.TryGetValue(address, out var instruction) ? instruction : null,
            image ?? ((address, size) => address >= 0x2000 && address <= ulong.MaxValue - (ulong)size && address + (ulong)size <= 0x2200));
    }

    internal static List<N.Instruction> Decode(string hex, ulong address)
    {
        var bytes = Convert.FromHexString(hex); var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var native = new List<N.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) native.Add(decoder.Decode());
        return native;
    }
}
