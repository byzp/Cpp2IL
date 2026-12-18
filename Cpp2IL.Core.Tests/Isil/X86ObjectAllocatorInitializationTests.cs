using System;
using System.Collections.Generic;
using Cpp2IL.Core.InstructionSets;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86ObjectAllocatorInitializationTests
{
    private const ulong Address = 0x1000;
    private const ulong Initializer = 0x2000;
    private const string Body = "48895c2418574883ec30488bd9e8aeaafdff48837b6000740df68332010000087404488b5b40f68332010000208b8bf8000000755a33d2e8942cfcff33d2488bf8488918488d481048895008448b83f80000004181f88000000073284903c04c8bc04c2bc14983c00749c1e803483bc84c0f47c24d85c0743a49c1e003e8ceb30800eb2f4983c0f0e8c3b30800eb2448837b0800740d488bd3e8b2f8ffff488bf8eb18ba01000000e8232cfcff488bf8488918f048ff05d536ba07f6833301000002741e488d442440488bcf4c8d4c24484889442420488d15131dffffe82e0dfcff8b057837ba07c1e807a801740b488bd3488bcfe8969a0100488bcbe86e590800488b5c2450488bc74883c4305fc3";

    [Test]
    public void OnlyACompleteAllocatorWithTheOriginalClassInitializerEstablishesInitialization()
    {
        var bytes = Convert.FromHexString(Body);
        BitConverter.GetBytes(checked((int)(Initializer - Address - 0x102))).CopyTo(bytes, 0xfe);
        Assert.That(X86ObjectAllocatorInitialization.Match(bytes, Address, target => target == Initializer), Is.True);
        Assert.That(X86ObjectAllocatorInitialization.Match(bytes, Address, _ => false), Is.False);
        Assert.That(X86ObjectAllocatorInitialization.Match(bytes.AsSpan(0, bytes.Length - 1), Address, _ => true), Is.False);

        var relocations = new HashSet<int>();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = Address;
        while (decoder.IP < Address + (ulong)bytes.Length)
        {
            var instruction = decoder.Decode();
            var offset = checked((int)(instruction.IP - Address));
            var constants = decoder.GetConstantOffsets(instruction);
            if (instruction.FlowControl == FlowControl.Call)
                for (var index = 0; index < constants.ImmediateSize; index++) relocations.Add(offset + constants.ImmediateOffset + index);
            if (instruction.IsIPRelativeMemoryOperand)
                for (var index = 0; index < constants.DisplacementSize; index++) relocations.Add(offset + constants.DisplacementOffset + index);
        }
        for (var offset = 0; offset < bytes.Length; offset++)
        {
            if (relocations.Contains(offset)) continue;
            var changed = (byte[])bytes.Clone(); changed[offset] ^= 1;
            Assert.That(X86ObjectAllocatorInitialization.Match(changed, Address, _ => true), Is.False, $"changed operation at {offset:X}");
        }
        bytes[0xfe] ^= 1;
        Assert.That(X86ObjectAllocatorInitialization.Match(bytes, Address, target => target == Initializer), Is.False, "initializer target must still be proven");
    }
}
