using System;
using System.IO;
using System.Linq;
using System.Text;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Tests;

public class PeImageMemoryTests
{
    [TestCase(0x60000020u, true)]
    [TestCase(0x40000040u, false)]
    [TestCase(0xe0000020u, false)]
    public void InstructionEvidenceRequiresImmutableExecutableImageBytes(uint characteristics, bool expected)
    {
        var (original, imageBase) = Image(false);
        var raw = original.GetRawBinaryContent().ToArray();
        BitConverter.GetBytes(characteristics).CopyTo(raw, 0x98 + 240 + 40 + 36);
        using var stream = new MemoryStream(raw, 0, raw.Length, false, true);
        var pe = new PE(stream);
        Assert.That(pe.TryReadReadOnlyExecutableBytes(imageBase + 0x2000, 8, out _), Is.EqualTo(expected));
        Assert.That(pe.TryReadReadOnlyExecutableBytes(imageBase + 0x201f, 2, out _), Is.False);
        Assert.That(pe.TryReadReadOnlyExecutableBytes(imageBase + 0x1020, 8, out _), Is.False);
    }

    [Test]
    public void ExecutableInstructionEvidenceStillExcludesLoaderRelocations()
    {
        var (original, imageBase) = LoaderImage(false, "readonly-relocation");
        var raw = original.GetRawBinaryContent().ToArray();
        BitConverter.GetBytes(0x60000020u).CopyTo(raw, 0x98 + 240 + 40 + 36);
        using var stream = new MemoryStream(raw, 0, raw.Length, false, true);
        var pe = new PE(stream);
        Assert.That(pe.TryReadReadOnlyExecutableBytes(imageBase + 0x4000, 8, out _), Is.False);
        Assert.That(pe.TryReadReadOnlyExecutableBytes(imageBase + 0x4008, 8, out _), Is.True);
    }

    [Test]
    public void AnImmutableFlagWriteDoesNotRequireUnrelatedLaterInstructionsToBeUnrelocated()
    {
        var (original, imageBase) = LoaderImage(false, "readonly-relocation");
        var raw = original.GetRawBinaryContent().ToArray();
        BitConverter.GetBytes(0x60000020u).CopyTo(raw, 0x98 + 240 + 40 + 36);
        var directory = 0x98 + 112 + 5 * 8;
        BitConverter.GetBytes(0x4100u).CopyTo(raw, directory);
        BitConverter.GetBytes(12u).CopyTo(raw, directory + 4);
        BitConverter.GetBytes(0x4000u).CopyTo(raw, 0x500);
        BitConverter.GetBytes(12u).CopyTo(raw, 0x504);
        BitConverter.GetBytes((ushort)0xa006).CopyTo(raw, 0x508);
        BitConverter.GetBytes((ushort)0).CopyTo(raw, 0x50a);
        Convert.FromHexString("4883C00748B80000000000000000C3").CopyTo(raw, 0x400);
        using var stream = new MemoryStream(raw, 0, raw.Length, false, true);
        var pe = new PE(stream);
        Assert.That(pe.TryReadReadOnlyExecutableBytes(imageBase + 0x4000, 4, out _), Is.True);
        Assert.That(pe.TryReadReadOnlyExecutableBytes(imageBase + 0x4000, 15, out _), Is.False);
        Assert.That(Cpp2IL.Core.InstructionSets.X86FlagInputs.ForBinary(pe)!.DoesNotRead(imageBase + 0x4000,
            Iced.Intel.RflagsBits.CF), Is.True);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void WritableImageReadsPreserveInitialBytesAndExcludeReadonlyRangesAndLoaderWrites(bool x86)
    {
        var (pe, imageBase) = Image(x86);
        Assert.That(pe.TryReadUnrelocatedWritableImageBytes(imageBase + 0x1018, 16, out var bytes), Is.True);
        Assert.That(bytes, Is.EqualTo(new byte[] { 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0, 0, 0, 0, 0, 0, 0, 0 }));
        Assert.That(pe.TryReadUnrelocatedWritableImageBytes(imageBase + 0x2000, 8, out _), Is.False);
        Assert.That(pe.TryReadUnrelocatedWritableImageBytes(imageBase + 0x105f, 2, out _), Is.False);
        Assert.That(pe.TryReadUnrelocatedWritableImageBytes(ulong.MaxValue - 3, 8, out _), Is.False);
        var (relocated, _) = LoaderImage(x86, "relocation", 10);
        Assert.That(relocated.TryReadUnrelocatedWritableImageBytes(imageBase + 0x1300, 8, out _), Is.False);
        Assert.That(relocated.TryReadUnrelocatedWritableImageBytes(imageBase + 0x1308, 8, out _), Is.True);
    }
    [TestCase(0, 0)]
    [TestCase(1, 2)]
    [TestCase(2, 2)]
    [TestCase(3, 4)]
    [TestCase(4, 2)]
    [TestCase(10, 8)]
    public void RelocationsExcludeOnlyTheBytesTheyChange(int kind, int width)
    {
        var (pe, imageBase) = LoaderImage(false, "relocation", kind);
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x12ff), Is.True);
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x1300), Is.EqualTo(width == 0));
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x1300 + (ulong)width), Is.True);
    }

    [TestCase(5, false)]
    [TestCase(4, true)]
    public void UnknownAndTruncatedPairedRelocationsDoNotSupplyConstants(int kind, bool truncated)
    {
        var (pe, imageBase) = LoaderImage(false, "relocation", kind, truncated);
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x3000), Is.False);
        Assert.That(pe.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x4000, 4, out _), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ImmutableIntegerReadsExcludeWritableZeroFilledAndRelocatedBytes(bool x86)
    {
        var (pe, imageBase) = Image(x86);
        Assert.That(pe.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x2000, 8, out var bytes), Is.True);
        Assert.That(bytes, Is.EqualTo(new byte[] { 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5 }));
        Assert.That(pe.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x1000, 8, out _), Is.False);
        Assert.That(pe.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x1020, 8, out _), Is.False);
        Assert.That(pe.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x201f, 2, out _), Is.False);
        Assert.That(pe.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x2000, 0, out _), Is.False);
        var (relocated, _) = LoaderImage(x86, "readonly-relocation");
        Assert.That(relocated.TryReadReadOnlyBytes(imageBase + 0x4000, 8, out _), Is.True);
        Assert.That(relocated.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x4000, 8, out _), Is.False);
        Assert.That(relocated.TryReadReadOnlyUnrelocatedBytes(imageBase + 0x4008, 8, out _), Is.True);
    }

    [TestCase("readonly", true)]
    [TestCase("writable", false)]
    [TestCase("relocated", false)]
    [TestCase("boundary", false)]
    [TestCase("alignment", false)]
    [TestCase("scalar", false)]
    [TestCase("indexed", false)]
    [TestCase("x86", false)]
    public void ImmutableAggregateReadsRequireEveryOriginalByteAndAlignment(string kind, bool expected)
    {
        var (pe, imageBase) = kind == "relocated" ? LoaderImage(false, "readonly-relocation") : Image(kind == "x86");
        var address = imageBase + (kind == "relocated" ? 0x4000u : kind == "writable" ? 0x1000u : kind == "boundary" ? 0x2018u : kind == "alignment" ? 0x2001u : 0x2000u);
        var memory = new Cpp2IL.Core.ISIL.MemoryOperand(addend: unchecked((long)address)) { WidthBits = kind == "scalar" ? 64 : 128, RequiredAlignment = 16 };
        if (kind == "indexed") memory.Index = new Cpp2IL.Core.ISIL.Immediate(0);
        Assert.That(Cpp2IL.Core.Analysis.NativeReadOnlyValueConstants.TryRead(memory, pe, out var bytes), Is.EqualTo(expected));
        if (expected) Assert.That(bytes, Is.EqualTo(Enumerable.Repeat((byte)0xa5, 16).ToArray()));
        else Assert.That(bytes, Is.Empty);
        foreach (var postSsa in new[] { false, true })
        {
            var value = new Cpp2IL.Core.ISIL.LocalVariable("unused", new Cpp2IL.Core.ISIL.Register(null, "unused"));
            var load = new Cpp2IL.Core.ISIL.Instruction(0, Cpp2IL.Core.ISIL.OpCode.Move, value, memory);
            var graph = new Cpp2IL.Core.Graphs.ISILControlFlowGraph([load, new(1, Cpp2IL.Core.ISIL.OpCode.Return)]);
            if (postSsa) Cpp2IL.Core.Analysis.DeadCodeEliminator.RunPostSsa(graph, pe);
            else Cpp2IL.Core.Analysis.DeadCodeEliminator.Run(graph, pe);
            Assert.That(load.OpCode == Cpp2IL.Core.ISIL.OpCode.Nop, Is.EqualTo(expected));

            load = new Cpp2IL.Core.ISIL.Instruction(0, Cpp2IL.Core.ISIL.OpCode.Move, value, memory);
            graph = new Cpp2IL.Core.Graphs.ISILControlFlowGraph([load, new(1, Cpp2IL.Core.ISIL.OpCode.Return, value)]);
            if (postSsa) Cpp2IL.Core.Analysis.DeadCodeEliminator.RunPostSsa(graph, pe);
            else Cpp2IL.Core.Analysis.DeadCodeEliminator.Run(graph, pe);
            Assert.That(load.OpCode, Is.EqualTo(Cpp2IL.Core.ISIL.OpCode.Move), "live constants remain at their original native read");
        }
    }
    [TestCase(false)]
    [TestCase(true)]
    public void OnlyWritableUnwrittenVirtualBytesCanBackSharedFlags(bool x86)
    {
        var (pe, imageBase) = Image(x86);
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x1020), Is.True);
        foreach (var address in new[] { imageBase - 1, imageBase + 0x101f, imageBase + 0x1060, imageBase + 0x2000, imageBase + 0x100001020 })
            Assert.That(pe.IsUnwrittenWritableZeroFilledByte(address), Is.False);
    }

    [TestCase(false, "relocation")]
    [TestCase(true, "relocation")]
    [TestCase(false, "tls")]
    [TestCase(true, "tls")]
    [TestCase(false, "iat")]
    [TestCase(true, "iat")]
    [TestCase(false, "imports")]
    [TestCase(true, "imports")]
    [TestCase(false, "config")]
    [TestCase(true, "config")]
    public void LoaderDestinationsCannotBeReplacedByZeroInitializedFields(bool x86, string loader)
    {
        var (pe, imageBase) = LoaderImage(x86, loader);
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x1300), Is.False);
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x3000), Is.True);
        if (loader == "tls") Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x1304), Is.True);
    }

    [TestCase(false, "malformed-relocation")]
    [TestCase(true, "malformed-relocation")]
    [TestCase(false, "dynamic")]
    [TestCase(true, "dynamic")]
    [TestCase(false, "delay")]
    [TestCase(true, "delay")]
    public void UnmodeledOrMalformedLoaderWritesLeaveGlobalsUnrecovered(bool x86, string loader)
    {
        var (pe, imageBase) = LoaderImage(x86, loader);
        Assert.That(pe.IsUnwrittenWritableZeroFilledByte(imageBase + 0x3000), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void VirtualZeroFillCannotAliasTheFollowingSectionInTheFile(bool x86)
    {
        var (pe, imageBase) = Image(x86);
        Assert.That(pe.MapVirtualAddressToRaw(imageBase + 0x101f), Is.EqualTo(0x21f));
        Assert.That(pe.TryMapVirtualAddressToRaw(imageBase + 0x1020, out _), Is.False);
        Assert.That(() => pe.MapVirtualAddressToRaw(imageBase + 0x1020), Throws.TypeOf<ArgumentOutOfRangeException>());
        Assert.That(pe.TryReadInitialImageBytes(imageBase + 0x1018, 16, out var crossed), Is.True);
        Assert.That(crossed, Is.EqualTo(new byte[] { 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0, 0, 0, 0, 0, 0, 0, 0 }));
        Assert.That(pe.TryReadInitialImageBytes(imageBase + 0x1020, 32, out var zeros), Is.True);
        Assert.That(zeros, Is.EqualTo(new byte[32]));
        Assert.That(pe.TryReadInitialImageBytes(imageBase + 0x2000, 4, out var next), Is.True);
        Assert.That(next, Is.EqualTo(new byte[] { 0xa5, 0xa5, 0xa5, 0xa5 }));
        Assert.That(pe.TryReadReadOnlyBytes(imageBase + 0x1020, 4, out _), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ImageReadsRejectGapsTruncationAndWrappedAddresses(bool x86)
    {
        var (pe, imageBase) = Image(x86);
        foreach (var address in new[] { imageBase - 1, imageBase + 0x1060, imageBase + 0x1100, imageBase + 0x2020,
                     imageBase + 0x100001000 })
        {
            Assert.That(pe.TryMapVirtualAddressToRaw(address, out _), Is.False);
            Assert.That(pe.TryReadInitialImageBytes(address, 1, out var bytes), Is.False);
            Assert.That(bytes, Is.Empty);
        }
        Assert.That(pe.TryReadInitialImageBytes(imageBase + 0x105f, 2, out _), Is.False);
        Assert.That(pe.TryReadInitialImageBytes(imageBase + 0x1000, -1, out _), Is.False);
        Assert.That(pe.TryReadInitialImageBytes(imageBase + 0x1000, 0, out var empty), Is.True);
        Assert.That(empty, Is.Empty);
        var (truncated, _) = Image(x86, truncated: true);
        Assert.That(truncated.TryReadInitialImageBytes(imageBase + 0x2000, 8, out _), Is.False);
    }

    internal static (PE Pe, ulong Base) Image(bool x86, bool truncated = false)
    {
        var imageBase = x86 ? 0x400000UL : 0x180000000UL;
        var raw = new byte[truncated ? 0x220 : 0x240];
        var input = new MemoryStream(raw.Length);
        input.Write(raw);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        input.Position = 0; writer.Write((ushort)0x5a4d);
        input.Position = 0x3c; writer.Write(0x80u);
        input.Position = 0x80; writer.Write(0x4550u); writer.Write((ushort)(x86 ? 0x14c : 0x8664)); writer.Write((ushort)2);
        input.Position = 0x94; writer.Write((ushort)(x86 ? 224 : 240)); writer.Write((ushort)0x2022);
        input.Position = 0x98; writer.Write((ushort)(x86 ? 0x10b : 0x20b));
        input.Position = x86 ? 0xb4 : 0xb0;
        if (x86) writer.Write((uint)imageBase); else writer.Write(imageBase);
        input.Position = 0xb8; writer.Write(0x1000u); writer.Write(0x200u);
        input.Position = 0xd0; writer.Write(0x3000u); writer.Write(0x200u);
        input.Position = 0x98 + (x86 ? 92 : 108); writer.Write(16u);
        input.Position = 0x98 + (x86 ? 224 : 240);
        Section(".data", 0x1000, 0x60, 0x200, 0x20);
        Section(".next", 0x2000, 0x20, 0x220, 0x20, 0x40000040);
        input.Position = 0x200;
        for (byte i = 0; i < 32; i++) writer.Write(i);
        if (!truncated) for (var i = 0; i < 32; i++) writer.Write((byte)0xa5);
        input.Position = 0;
        return (new PE(input), imageBase);

        void Section(string name, uint rva, uint virtualSize, uint offset, uint size, uint characteristics = 0xc0000040)
        {
            writer.Write(Encoding.ASCII.GetBytes(name.PadRight(8, '\0'))); writer.Write(virtualSize); writer.Write(rva);
            writer.Write(size); writer.Write(offset); writer.Write(0u); writer.Write(0u); writer.Write((ushort)0); writer.Write((ushort)0); writer.Write(characteristics);
        }
    }

    private static (PE Pe, ulong Base) LoaderImage(bool x86, string loader, int? relocationKind = null, bool truncatedPair = false)
    {
        var (original, imageBase) = Image(x86);
        var input = new MemoryStream();
        input.Write(original.GetRawBinaryContent());
        input.SetLength(0x800);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        var sections = 0x98 + (x86 ? 224 : 240);
        input.Position = sections + 8; writer.Write(0x2100u);
        input.Position = sections + 16; writer.Write(0x200u);
        input.Position = sections + 40 + 8; writer.Write(0x200u); writer.Write(0x4000u); writer.Write(0x200u); writer.Write(0x400u);
        var directory = 0x98 + (x86 ? 96 : 112);
        void Directory(int index, uint rva, uint size)
        {
            input.Position = directory + index * 8; writer.Write(rva); writer.Write(size);
        }
        void Pointer(int offset, ulong value)
        {
            input.Position = 0x400 + offset;
            if (x86) writer.Write((uint)value); else writer.Write(value);
        }
        switch (loader)
        {
            case "relocation":
            case "malformed-relocation":
            case "readonly-relocation":
                Directory(5, 0x4000, truncatedPair ? 10u : 12u);
                input.Position = 0x400; writer.Write(loader == "readonly-relocation" ? 0x4000u : 0x1000u);
                writer.Write(loader == "malformed-relocation" ? 9u : truncatedPair ? 10u : 12u);
                writer.Write((ushort)(((relocationKind ?? (x86 ? 3 : 10)) << 12) | (loader == "readonly-relocation" ? 0 : 0x300)));
                writer.Write((ushort)0);
                break;
            case "tls":
                Directory(9, 0x4000, x86 ? 24u : 40u);
                Pointer(x86 ? 8 : 16, imageBase + 0x1300);
                break;
            case "iat":
                Directory(12, 0x1300, 8);
                break;
            case "imports":
                Directory(1, 0x4000, 40);
                input.Position = 0x400; writer.Write(0x4050u);
                input.Position = 0x40c; writer.Write(0x4080u); writer.Write(0x1300u);
                Pointer(0x50, 0x4080); Pointer(0x50 + (x86 ? 4 : 8), 0);
                break;
            case "config":
            case "dynamic":
                var length = x86 ? 192u : 320u;
                Directory(10, 0x4000, length);
                input.Position = 0x400; writer.Write(length);
                Pointer(x86 ? 60 : 88, imageBase + 0x1300);
                if (loader == "dynamic") Pointer(x86 ? 120 : 192, imageBase + 0x1400);
                break;
            case "delay": Directory(13, 0x4000, 32); break;
        }
        input.Position = 0;
        return (new PE(input), imageBase);
    }
}
