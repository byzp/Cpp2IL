using System;
using System.IO;
using System.Text;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Tests;

public class PeChainedUnwindTests
{
    [TestCase("xmm")]
    [TestCase("xmm-far")]
    [TestCase("gpr")]
    [TestCase("gpr-far")]
    [TestCase("frame")]
    [TestCase("empty")]
    public void CompleteRegisterSaveChainsInheritTheExactPrimaryFrame(string kind)
    {
        var (pe, imageBase) = Image(kind);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2010), Is.True);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x201f), Is.True, "the entire secondary range shares this unwind record");
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2020), Is.True, "a second level retains the complete primary proof");
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2020), Is.True);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2020), Is.True, "cached evidence agrees");
    }

    [TestCase(0, true, true)]
    [TestCase(1, false, false)]
    [TestCase(2, false, true)]
    [TestCase(3, false, false)]
    [TestCase(8, false, false)]
    public void AChainCannotHideThePrimaryExceptionOrTerminationHandler(int flags, bool handlerFree, bool searchFree)
    {
        var (pe, imageBase) = Image(rootFlags: flags);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2020), Is.EqualTo(handlerFree));
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2020), Is.EqualTo(searchFree));
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2020), Is.EqualTo(handlerFree));
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2020), Is.EqualTo(searchFree));
    }

    [TestCase("missing-parent")]
    [TestCase("different-parent-end")]
    [TestCase("different-parent-unwind")]
    [TestCase("null-parent-unwind")]
    [TestCase("misaligned-parent-unwind")]
    [TestCase("nonexecutable-parent")]
    [TestCase("unmapped-parent-extent")]
    [TestCase("self-cycle")]
    [TestCase("two-cycle")]
    [TestCase("frame-mismatch")]
    [TestCase("invalid-frame")]
    [TestCase("changes-allocation")]
    [TestCase("changes-frame")]
    [TestCase("volatile-save")]
    [TestCase("unknown-operation")]
    [TestCase("unordered-codes")]
    [TestCase("out-of-prolog")]
    [TestCase("short-save")]
    [TestCase("unaligned-far-save")]
    [TestCase("truncated-trailer")]
    [TestCase("truncated-codes")]
    [TestCase("unknown-version")]
    [TestCase("parent-unknown-version")]
    [TestCase("combined-flags")]
    [TestCase("writable")]
    [TestCase("header-relocation")]
    [TestCase("trailer-relocation")]
    [TestCase("parent-relocation")]
    [TestCase("directory-relocation")]
    public void IncompleteOrChangedChainsNeverExcludeAnExceptionHandler(string mismatch)
    {
        var (pe, imageBase) = Image(mismatch);
        var address = imageBase + (mismatch == "unmapped-parent-extent" ? 0x2010u : 0x2020u);
        Assert.That(pe.IsExceptionHandlerFree(address), Is.False);
        Assert.That(pe.IsExceptionSearchHandlerFree(address), Is.False);
        Assert.That(pe.IsExceptionHandlerFree(address), Is.False, "a negative cache entry cannot become a partial proof");
    }

    [TestCase(1, true)]
    [TestCase(2, true)]
    [TestCase(64, true)]
    [TestCase(65, false)]
    public void EveryBoundedLinkMustReachAPrimaryRecord(int count, bool expected)
    {
        var (pe, imageBase) = Image(count: count);
        var address = imageBase + 0x2000 + (ulong)(count - 1) * 16;
        Assert.That(pe.IsExceptionHandlerFree(address), Is.EqualTo(expected));
        Assert.That(pe.IsExceptionSearchHandlerFree(address), Is.EqualTo(expected));
    }

    private static (PE Pe, ulong Base) Image(string kind = "", int rootFlags = 0, int count = 3)
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var input = new MemoryStream(); input.Write(original.GetRawBinaryContent()); input.SetLength(0x4400);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        var section = 0x98 + 240 + 40;
        input.Position = section + 8; writer.Write(0x4000u); writer.Write(0x2000u); writer.Write(0x4000u); writer.Write(0x400u);
        input.Position = section + 36; writer.Write(kind == "writable" ? 0xe0000020u : 0x60000020u);
        var directories = 0x98 + 112;
        input.Position = directories + 3 * 8; writer.Write(0x3000u); writer.Write((uint)count * 12);
        uint Start(int index) => index == 0 && kind == "nonexecutable-parent" ? 0x1000u : 0x2000u + (uint)index * 16;
        uint End(int index) => kind == "unmapped-parent-extent" && index == 2 ? 0x6001u : Start(index) + 16;
        uint Unwind(int index) => kind == "unmapped-parent-extent" && index == 2 ? 0x4000u
            : index == 1 && kind is "truncated-trailer" or "truncated-codes" ? 0x5ff4u : 0x4000u + (uint)index * 32;
        void At(uint rva) => input.Position = 0x400 + rva - 0x2000;
        for (var index = 0; index < count; index++)
        {
            At(0x3000u + (uint)index * 12); writer.Write(Start(index)); writer.Write(End(index)); writer.Write(Unwind(index));
            if (Start(index) >= 0x2000)
            {
                At(Start(index)); writer.Write(new byte[16]);
                At(Start(index)); writer.Write(Convert.FromHexString(index == 0 ? "4883ec28" : index == 1 && kind != "empty"
                    ? kind is "gpr" or "gpr-far" ? "4c89642410" : "0f29742410" : "90"));
            }
        }
        byte frame = kind == "frame" ? (byte)5 : kind == "invalid-frame" ? (byte)0x10 : (byte)0;
        At(Unwind(0));
        writer.Write((byte)((rootFlags << 3) | (kind == "parent-unknown-version" ? 3 : 1)));
        writer.Write((byte)(kind == "frame" ? 8 : 4)); writer.Write((byte)(kind == "frame" ? 3 : 1)); writer.Write(frame);
        writer.Write(Convert.FromHexString(kind == "frame" ? "0803054201500000" : "04420000"));
        if (rootFlags != 0) writer.Write(0x2050u);
        if (kind == "frame") { At(Start(0)); writer.Write(Convert.FromHexString("554883ec28488bec")); }
        for (var index = 1; index < count; index++)
        {
            if (kind == "unmapped-parent-extent" && index == 2) continue;
            var codes = index != 1 || kind == "empty" ? Array.Empty<byte>() : Convert.FromHexString(kind switch
            {
                "xmm-far" => "056910000000", "gpr" => "05c40200", "gpr-far" => "05c510000000",
                "changes-allocation" => "05220100", "changes-frame" => "05030100", "volatile-save" => "05580100",
                "unknown-operation" => "056f0100", "unordered-codes" => "0568010006780100", "out-of-prolog" => "06680100",
                "short-save" => "0568", "unaligned-far-save" => "056911000000", _ => "05680100",
            });
            At(Unwind(index)); writer.Write((byte)(((kind == "combined-flags" ? 5 : 4) << 3) | (kind == "unknown-version" ? 3 : 1)));
            writer.Write((byte)(index == 1 ? kind == "unordered-codes" ? 6 : 5 : 0));
            writer.Write((byte)(kind == "truncated-codes" && index == 1 ? 255 : codes.Length / 2));
            writer.Write(kind == "frame-mismatch" && index == 1 ? (byte)5 : frame); writer.Write(codes);
            if ((codes.Length & 3) != 0) writer.Write((ushort)0);
            if (kind is "truncated-trailer" or "truncated-codes" && index == 1) continue;
            var parent = kind == "self-cycle" && index == 1 ? 1
                : kind is "two-cycle" or "unmapped-parent-extent" && index == 1 ? 2 : index - 1;
            writer.Write(Start(parent) + (kind == "missing-parent" && index == 1 ? 1u : 0));
            writer.Write(End(parent) - (kind == "different-parent-end" && index == 1 ? 1u : 0));
            writer.Write(index == 1 ? kind switch
            {
                "different-parent-unwind" => Unwind(2), "null-parent-unwind" => 0u,
                "misaligned-parent-unwind" => Unwind(parent) | 2, _ => Unwind(parent),
            } : Unwind(parent));
        }
        if (kind is "header-relocation" or "trailer-relocation" or "parent-relocation" or "directory-relocation")
        {
            input.Position = directories + 5 * 8; writer.Write(0x5800u); writer.Write(12u);
            At(0x5800); writer.Write(kind == "directory-relocation" ? 0x3000u : 0x4000u); writer.Write(12u);
            writer.Write((ushort)(0xa000 | (kind == "header-relocation" ? 0x20 : kind == "trailer-relocation" ? 0x28 : 0))); writer.Write((ushort)0);
        }
        input.Position = 0;
        return (new PE(input), imageBase);
    }
}
