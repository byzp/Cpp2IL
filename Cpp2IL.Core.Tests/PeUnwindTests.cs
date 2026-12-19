using System;
using System.IO;
using System.Text;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Tests;

public class PeUnwindTests
{
    [TestCase(0, true)]
    [TestCase(1, false)]
    [TestCase(2, false)]
    [TestCase(3, false)]
    [TestCase(4, false)]
    [TestCase(8, false)]
    public void HandlerAndChainedUnwindRecordsRequireAdditionalEvidence(int flags, bool expected)
    {
        var (pe, imageBase) = Image(flags: flags);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2000), Is.EqualTo(expected));
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x200f), Is.EqualTo(expected), "the entire function has the same handler evidence");
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2000), Is.EqualTo(expected), "cached evidence agrees");
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2010), Is.True, "the exclusive end does not borrow the prior handler");
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2000), Is.EqualTo(flags is 0 or 2));
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x200f), Is.EqualTo(flags is 0 or 2));
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2000), Is.EqualTo(flags is 0 or 2), "separate cached handler contracts");
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2000), Is.EqualTo(expected), "cleanup is still an input-observation risk");
        Assert.That(pe.GetRuntimeFunctionRange(imageBase + 0x2000), Is.EqualTo((imageBase + 0x2000, imageBase + 0x2010)));
        Assert.That(pe.GetRuntimeFunctionRange(imageBase + 0x200f), Is.EqualTo((imageBase + 0x2000, imageBase + 0x2010)));
        Assert.That(pe.GetRuntimeFunctionRange(imageBase + 0x2010), Is.Null);
    }

    [TestCase(0, false)]
    [TestCase(1, true)]
    [TestCase(2, true)]
    [TestCase(3, false)]
    public void UnknownUnwindVersionsDoNotExcludeExceptionHandlers(int version, bool expected)
    {
        var (pe, imageBase) = Image(version: version);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2000), Is.EqualTo(expected));
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2000), Is.EqualTo(expected));
    }

    [TestCase("missing-directory")]
    [TestCase("directory-size")]
    [TestCase("directory-gap")]
    [TestCase("overlap")]
    [TestCase("order")]
    [TestCase("null-unwind")]
    [TestCase("misaligned-unwind")]
    [TestCase("truncated-codes")]
    [TestCase("header-relocation")]
    [TestCase("directory-relocation")]
    [TestCase("writable")]
    public void MalformedOrMutableUnwindEvidenceCannotSupplyAHandlerFreeContract(string mismatch)
    {
        var (pe, imageBase) = Image(mismatch);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2000), Is.False);
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2000), Is.False);
    }

    [Test]
    public void AbsentStaticUnwindEntriesOnlyAdmitImmutableExecutableLeafCode()
    {
        var (pe, imageBase) = Image("absent");
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2000), Is.True);
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2000), Is.True);
        Assert.That(pe.GetRuntimeFunctionRange(imageBase + 0x2000), Is.Null);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x1000), Is.False);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x3000), Is.False);
        Assert.That(pe.IsExceptionHandlerFree(ulong.MaxValue), Is.False);
        Assert.That(pe.GetRuntimeFunctionRange(ulong.MaxValue), Is.Null);
        var (x86, x86Base) = PeImageMemoryTests.Image(true);
        Assert.That(x86.IsExceptionHandlerFree(x86Base + 0x2000), Is.False);
        Assert.That(x86.IsExceptionSearchHandlerFree(x86Base + 0x2000), Is.False);
    }

    [TestCase("null-handler")]
    [TestCase("nonexecutable-handler")]
    [TestCase("unmapped-handler")]
    [TestCase("relocated-handler")]
    public void InvalidTerminationHandlerRecordsDoNotExcludeExceptionSearch(string mismatch)
    {
        var (pe, imageBase) = Image(mismatch, flags: 2);
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2000), Is.False);
        Assert.That(pe.IsExceptionSearchHandlerFree(imageBase + 0x2000), Is.False);
        Assert.That(pe.IsExceptionHandlerFree(imageBase + 0x2000), Is.False);
    }

    [TestCase(0, true)]
    [TestCase(1, false)]
    [TestCase(2, true)]
    [TestCase(3, false)]
    [TestCase(4, false)]
    public void NonreturnProofsPermitCleanupWithoutAdmittingLocalExceptionSearch(int flags, bool expected)
    {
        var (pe, imageBase) = Image(flags: flags);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(Convert.FromHexString("E80B000000")));
        decoder.IP = imageBase + 0x2000;
        var call = decoder.Decode();
        Iced.Intel.Instruction? Read(ulong address) => address == call.IP ? call : null;
        var proof = new Cpp2IL.Core.InstructionSets.X86NativeNonReturningCalls(Read, _ => null,
            new System.Collections.Generic.HashSet<ulong> { imageBase + 0x2010 }, handlerFree: pe.IsExceptionSearchHandlerFree);
        Assert.That(proof.DoesNotReturn(call.IP), Is.EqualTo(expected));
        Assert.That(proof.DoesNotReturn(call.IP), Is.EqualTo(expected));
        Assert.That(call.Mnemonic, Is.EqualTo(Iced.Intel.Mnemonic.Call), "the original call and termination cleanup remain");
        Assert.That(pe.IsExceptionHandlerFree(call.IP), Is.EqualTo(flags == 0), "input proofs retain their stronger gate");
    }

    private static (PE Pe, ulong Base) Image(string mismatch = "", int flags = 0, int version = 1)
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var input = new MemoryStream(); input.Write(original.GetRawBinaryContent()); input.SetLength(0x1000);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        var section = 0x98 + 240 + 40;
        input.Position = section + 8; writer.Write(0x600u); writer.Write(0x2000u); writer.Write(0x600u); writer.Write(0x400u);
        input.Position = section + 36; writer.Write(mismatch == "writable" ? 0xe0000020u : 0x60000020u);
        var directories = 0x98 + 112;
        input.Position = directories + 3 * 8;
        writer.Write(mismatch is "absent" or "missing-directory" ? 0u : mismatch == "directory-gap" ? 0x3000u : 0x2100u);
        writer.Write(mismatch == "absent" ? 0u : mismatch == "directory-size" ? 13u : mismatch is "overlap" or "order" ? 24u : 12u);
        input.Position = 0x500;
        writer.Write(mismatch == "order" ? 0x2010u : 0x2000u); writer.Write(mismatch == "order" ? 0x2020u : 0x2010u);
        writer.Write(mismatch == "null-unwind" ? 0u : mismatch == "misaligned-unwind" ? 0x2401u : 0x2400u);
        if (mismatch is "overlap" or "order")
        { writer.Write(mismatch == "overlap" ? 0x2008u : 0x2000u); writer.Write(mismatch == "overlap" ? 0x2018u : 0x2010u); writer.Write(0x2400u); }
        input.Position = 0x800; writer.Write((byte)((flags << 3) | version)); writer.Write((byte)0);
        writer.Write((byte)(mismatch == "truncated-codes" ? 255 : 0)); writer.Write((byte)0);
        writer.Write(mismatch == "null-handler" ? 0u : mismatch == "nonexecutable-handler" ? 0x1000u : mismatch == "unmapped-handler" ? 0x3000u : 0x2000u);
        if (mismatch is "header-relocation" or "directory-relocation" or "relocated-handler")
        {
            input.Position = directories + 5 * 8; writer.Write(0x2500u); writer.Write(12u);
            input.Position = 0x900; writer.Write(0x2000u); writer.Write(12u);
            writer.Write((ushort)(mismatch == "header-relocation" ? 0xa400 : mismatch == "relocated-handler" ? 0xa404 : 0xa100)); writer.Write((ushort)0);
        }
        input.Position = 0;
        return (new PE(input), imageBase);
    }
}
