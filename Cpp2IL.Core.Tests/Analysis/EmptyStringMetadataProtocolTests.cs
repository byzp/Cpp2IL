using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class EmptyStringMetadataProtocolTests
{
    [Test]
    public void AuditedNativeEmptyStringPathRequiresTheCompleteCacheAndAllocationProtocol()
        => Assert.That(Prove(EmptyStringProtocolFixture.Bodies()), Is.True);

    [TestCase("atomic read")]
    [TestCase("cache pointer")]
    [TestCase("cache publication")]
    [TestCase("constructor argument")]
    [TestCase("conversion capacity")]
    [TestCase("allocation branch")]
    [TestCase("copy table")]
    [TestCase("allocation identity")]
    [TestCase("GC barrier")]
    [TestCase("GC body")]
    public void ChangedNativeProtocolsRemainUnrecovered(string change)
    {
        var bodies = EmptyStringProtocolFixture.Bodies();
        var table = 0x4ace0eu;
        var allocation = true;
        var barrier = 0x180412590UL;
        void Change(ulong address, string from, string to)
        {
            var source = Convert.ToHexString(bodies[address]);
            Assert.That(source.Contains(from, StringComparison.Ordinal), Is.True);
            bodies[address] = Convert.FromHexString(source.Replace(from, to, StringComparison.Ordinal));
        }
        switch (change)
        {
            case "atomic read": Change(0x180442AD0, "F04C0FC101", "904C0FC101"); break;
            case "cache pointer": Change(0x180442B66, "488B0D7A3AB807", "488B0D7B3AB807"); break;
            case "cache publication": Change(0x180442B66, "F04C0FB10C19", "F04C0FB11419"); break;
            case "constructor argument": Change(0x180470920, "8BCB", "8BCA"); break;
            case "conversion capacity": Change(0x180476E60, "07000000", "08000000"); break;
            case "allocation branch": Change(0x1804709D0, "750D", "740D"); break;
            case "copy table": table++; break;
            case "allocation identity": allocation = false; break;
            case "GC barrier": barrier++; break;
            case "GC body": Change(0x180412590, "41 81 E0 FF FF 1F 00".Replace(" ", ""), "4181E0FFFF0F00"); break;
        }
        Assert.That(Prove(bodies, table, allocation, barrier), Is.False);
    }

    internal static bool Prove(Dictionary<ulong, byte[]> bodies, uint copyTarget = 0x4ace0e, bool allocation = true, ulong barrier = 0x180412590)
    {
        IReadOnlyList<Instruction>? Read(ulong address, int? count)
        {
            if (!bodies.TryGetValue(address, out var bytes)) return null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
            var result = new List<Instruction>();
            while (decoder.IP < address + (ulong)bytes.Length && result.Count < (count ?? 256))
            {
                var instruction = decoder.Decode(); if (instruction.IsInvalid) return null;
                result.Add(instruction);
                if (count == null && instruction.Mnemonic == Mnemonic.Ret) break;
            }
            return result;
        }
        byte[]? Data(ulong address, int length) => length != 4 ? null : address switch
        {
            0x180442C20 => BitConverter.GetBytes(0x442b66u),
            0x188758000 => BitConverter.GetBytes(copyTarget),
            _ => null,
        };
        return X86EmptyStringMetadataProtocol.Prove(0x180442AD0, barrier, Read, Data, target => allocation && target == 0x1804709D0);
    }
}
