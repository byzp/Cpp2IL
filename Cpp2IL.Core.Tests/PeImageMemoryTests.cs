using System;
using System.IO;
using System.Text;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Tests;

public class PeImageMemoryTests
{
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

    private static (PE Pe, ulong Base) Image(bool x86, bool truncated = false)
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
        Section(".next", 0x2000, 0x20, 0x220, 0x20);
        input.Position = 0x200;
        for (byte i = 0; i < 32; i++) writer.Write(i);
        if (!truncated) for (var i = 0; i < 32; i++) writer.Write((byte)0xa5);
        input.Position = 0;
        return (new PE(input), imageBase);

        void Section(string name, uint rva, uint virtualSize, uint offset, uint size)
        {
            writer.Write(Encoding.ASCII.GetBytes(name.PadRight(8, '\0'))); writer.Write(virtualSize); writer.Write(rva);
            writer.Write(size); writer.Write(offset); writer.Write(0u); writer.Write(0u); writer.Write((ushort)0); writer.Write((ushort)0); writer.Write(0xc0000040u);
        }
    }
}
