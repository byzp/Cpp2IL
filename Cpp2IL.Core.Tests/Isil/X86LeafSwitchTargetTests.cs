using System;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;
using Cpp2IL.Core.InstructionSets;
using LibCpp2IL.PE;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86LeafSwitchTargetTests
{
    private const string Code = "89c89083f80377254c8d05f1ffffff90909090909090904898418b9480000100004c01c2ffe2ffc883f80376ea31c0c3b801000000c3";
    private static readonly uint[] Rvas = [0x26, 0x30, 0x26, 0x30];

    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    public void BothGuardedLeafEntriesKeepAllCasesAndActualIncomingRegisterReads(bool wideInput, bool readsR9, bool omitExtension)
    {
        var bytes = Bytes(wideInput, readsR9);
        if (omitExtension) Array.Fill(bytes, (byte)0x90, 0x17, 2);
        var (pe, entry) = Image(bytes);
        var targets = X86NativeSwitchTargets.ForBinary(pe);
        Assert.That(pe.GetRuntimeFunctionRange(entry), Is.Null, "leaf routines do not require invented static bounds");
        Assert.That(targets.Targets(entry + 0x24), Is.Null);
        var branch = targets.TargetsForFunction(entry, entry + 0x24);
        Assert.That(branch, Is.EqualTo(Rvas.Select(rva => entry + rva)));
        Assert.That(targets.TargetsForFunction(entry, entry + 0x24), Is.EqualTo(branch), "cached complete graph");
        N.Instruction? Read(ulong address)
        {
            if (!pe.TryReadReadOnlyBytes(address, 15, out var data)) return null;
            var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(data)); decoder.IP = address;
            return decoder.Decode();
        }
        var inputs = new X86RegisterInputs(Read, functionBranchTargets: targets.TargetsForFunction, branchFunctionEntry: targets.EntryForBranch);
        Assert.That(inputs.DoesNotRead(entry, N.Register.R9), Is.EqualTo(!readsR9));
        Assert.That(inputs.DoesNotRead(entry, N.Register.RCX), Is.False, "the actual selector is still an input");

        if (RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires x64 native execution.");
        // An adapter outside the analyzed entry supplies a controlled incoming
        // R9 value. The leaf itself neither defines nor hides that input.
        var program = new byte[0x113]; Convert.FromHexString("4D89C1").CopyTo(program, 0); bytes.CopyTo(program, 3);
        Rvas.SelectMany(BitConverter.GetBytes).ToArray().CopyTo(program, 0x103);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var execute = Marshal.GetDelegateForFunctionPointer<Run>(cpu.Address);
        foreach (var selector in new[] { -1L, 0, 1, 2, 3, 4, long.MinValue, long.MaxValue, 0x100000000L, 0x100000003L })
        foreach (var incoming in new[] { 0L, 19, long.MinValue, long.MaxValue })
        {
            var index = unchecked((uint)selector);
            while (index <= 3 && index is not (1 or 3)) index = unchecked(index - 1);
            var expected = index <= 3 ? readsR9 ? incoming : 1L : 0L;
            Assert.That(execute(selector, 0, incoming), Is.EqualTo(expected), $"selector={selector:X} incomingR9={incoming:X}");
        }
    }

    [TestCase("missing image")]
    [TestCase("signed first guard")]
    [TestCase("signed loop guard")]
    [TestCase("missing first guard")]
    [TestCase("bypass image")]
    [TestCase("base write")]
    [TestCase("partial base write")]
    [TestCase("conditional base write")]
    [TestCase("call")]
    [TestCase("mutable table")]
    [TestCase("relocated table")]
    [TestCase("relocated code")]
    [TestCase("middle target")]
    [TestCase("external target")]
    [TestCase("unknown jump")]
    [TestCase("wide unnormalized index")]
    [TestCase("handler")]
    public void MissingLeafEvidenceCannotSupplyAClosedBranchContract(string mismatch)
    {
        var bytes = Bytes(mismatch == "wide unnormalized index", false);
        if (mismatch == "missing image") Array.Fill(bytes, (byte)0x90, 8, 7);
        if (mismatch == "signed first guard") bytes[6] = 0x7f;
        if (mismatch == "signed loop guard") bytes[0x2b] = 0x7e;
        if (mismatch == "missing first guard") Array.Fill(bytes, (byte)0x90, 6, 2);
        if (mismatch == "bypass image") bytes[7] = 0x0f; // JA enters CDQE without establishing R8.
        if (mismatch == "base write") Convert.FromHexString("4D89C8").CopyTo(bytes, 0xf);
        if (mismatch == "partial base write") Convert.FromHexString("41B001").CopyTo(bytes, 0xf);
        if (mismatch == "conditional base write") Convert.FromHexString("4D0F45C1").CopyTo(bytes, 0xf);
        if (mismatch == "call") Convert.FromHexString("E800000000").CopyTo(bytes, 0xf);
        if (mismatch == "mutable table") BitConverter.GetBytes(-0x1000).CopyTo(bytes, 0x1d);
        if (mismatch == "unknown jump") Convert.FromHexString("41FFE19090").CopyTo(bytes, 0x30);
        if (mismatch == "wide unnormalized index") Array.Fill(bytes, (byte)0x90, 0x17, 2);
        var (pe, entry) = Image(bytes, mismatch);
        var targets = X86NativeSwitchTargets.ForBinary(pe);
        Assert.That(targets.TargetsForFunction(entry, entry + 0x24), Is.Null);
        Assert.That(targets.TargetsForFunction(entry, entry + 0x24), Is.Null, "cached rejection remains a rejection");
    }

    [Test]
    public void AProofForOneEntryCannotBeBorrowedByAnEntryWithUninitializedImageOrIndex()
    {
        var (pe, entry) = Image(Bytes(false, false));
        var targets = X86NativeSwitchTargets.ForBinary(pe);
        Assert.That(targets.TargetsForFunction(entry, entry + 0x24), Has.Count.EqualTo(4));
        Assert.That(targets.TargetsForFunction(entry + 8, entry + 0x24), Is.Null);
        Assert.That(targets.TargetsForFunction(entry + 0x17, entry + 0x24), Is.Null);
        Assert.That(targets.TargetsForFunction(entry, entry + 0x25), Is.Null, "an instruction interior is not a branch");
        Assert.That(targets.TargetsForFunction(entry, ulong.MaxValue), Is.Null);
        Assert.That(targets.TargetsForFunction(entry, entry + 0x24), Has.Count.EqualTo(4));
    }

    [Test]
    public void InstructionBudgetExhaustionCannotInventAClosedLeaf()
    {
        var bytes = Enumerable.Repeat((byte)0x90, 4097).Concat(Bytes(false, false)).ToArray();
        var (pe, entry) = Image(bytes, prefixLength: 4097);
        Assert.That(X86NativeSwitchTargets.ForBinary(pe).TargetsForFunction(entry, entry + 4097 + 0x24), Is.Null);
    }

    [Test]
    public void ActualCallAndTailEntriesCannotBorrowAnotherFunctionsInitializationProof()
    {
        var bytes = Convert.FromHexString("56488d35f8ffffff89c883f8030f872300000048988b8c86800000004803ceffe1b80a0000005ec3b8140000005ec3b81e0000005ec3b8ffffffff5ec3");
        var (original, entry) = Image(bytes, "static range", hoistedTable: true);
        var raw = original.GetRawBinaryContent().ToArray();
        void Branch(int rva, int destination, bool call, bool readsAfter = false)
        {
            var offset = 0x400 + rva - 0x2000;
            raw[offset] = call ? (byte)0xe8 : (byte)0xe9;
            BitConverter.GetBytes(destination - rva - 5).CopyTo(raw, offset + 1);
            if (call)
            {
                if (readsAfter) Convert.FromHexString("4C89C8C3").CopyTo(raw, offset + 5);
                else raw[offset + 5] = 0xc3;
            }
        }
        Branch(0x2400, 0x2008, false); Branch(0x2420, 0x2000, false);
        Branch(0x2440, 0x2008, true); Branch(0x2460, 0x2000, true); Branch(0x2480, 0x2000, true, readsAfter: true);
        using var stream = new MemoryStream(raw, 0, raw.Length, false, true);
        var pe = new PE(stream); var targets = X86NativeSwitchTargets.ForBinary(pe);
        Assert.That(targets.Targets(entry + 0x1f), Has.Count.EqualTo(4));
        Assert.That(targets.TargetsForFunction(entry + 8, entry + 0x1f), Is.Null, "the actual entry bypasses the image definition");
        N.Instruction? Read(ulong address)
        {
            if (!pe.TryReadReadOnlyBytes(address, 15, out var data)) return null;
            var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(data)); decoder.IP = address;
            return decoder.Decode();
        }
        var inputs = new X86RegisterInputs(Read, functionBranchTargets: targets.TargetsForFunction, branchFunctionEntry: targets.EntryForBranch);
        Assert.That(inputs.DoesNotRead(entry, N.Register.R9), Is.True);
        Assert.That(inputs.DoesNotRead(entry + 8, N.Register.R9), Is.False);
        Assert.That(inputs.DoesNotRead(entry + 0x400, N.Register.R9), Is.False, "tail into a bypassed initialization");
        Assert.That(inputs.DoesNotRead(entry + 0x420, N.Register.R9), Is.True, "tail into the complete function entry");
        Assert.That(inputs.DoesNotRead(entry + 0x440, N.Register.R9), Is.False, "call into a bypassed initialization");
        Assert.That(inputs.DoesNotRead(entry + 0x460, N.Register.R9), Is.True, "call into the complete function entry");
        Assert.That(inputs.DoesNotRead(entry + 0x480, N.Register.R9), Is.False, "mere callee non-use still preserves the caller's incoming value");
    }

    private static byte[] Bytes(bool wideInput, bool readsR9)
    {
        var bytes = Convert.FromHexString(Code);
        if (wideInput) Convert.FromHexString("4889C8").CopyTo(bytes, 0);
        if (readsR9) Convert.FromHexString("4C89C89090").CopyTo(bytes, 0x30);
        return bytes;
    }

    private static (PE Pe, ulong Entry) Image(byte[] bytes, string mismatch = "", int prefixLength = 0, bool hoistedTable = false)
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var input = new MemoryStream(); input.Write(original.GetRawBinaryContent()); input.SetLength(0x4000);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        var section = 0x98 + 240 + 40;
        input.Position = section + 8; writer.Write(0x3000u); writer.Write(0x2000u); writer.Write(0x3000u); writer.Write(0x400u);
        input.Position = section + 36; writer.Write(0x60000020u);
        input.Position = 0x400; writer.Write(bytes);
        input.Position = mismatch == "mutable table" ? 0x200 : (hoistedTable ? 0x480 : 0x500) + prefixLength;
        foreach (var rva in hoistedTable ? new uint[] { 0x21, 0x28, 0x21, 0x2f } : Rvas)
            writer.Write(mismatch == "middle target" ? 0x1au : mismatch == "external target" ? 0x200000u : rva);
        var directories = 0x98 + 112;
        if (mismatch is "relocated table" or "relocated code")
        {
            input.Position = directories + 5 * 8; writer.Write(0x2500u); writer.Write(12u);
            input.Position = 0x900; writer.Write(0x2000u); writer.Write(12u);
            writer.Write((ushort)(mismatch == "relocated table" ? 0xa100 : 0xa019)); writer.Write((ushort)0);
        }
        if (mismatch is "handler" or "static range")
        {
            input.Position = directories + 3 * 8; writer.Write(0x2200u); writer.Write(12u);
            input.Position = 0x600; writer.Write(0x2000u); writer.Write(0x2000u + (uint)bytes.Length); writer.Write(0x2300u);
            input.Position = 0x700; writer.Write(new byte[] { mismatch == "handler" ? (byte)9 : (byte)1, 0, 0, 0 }); writer.Write(0x2000u);
        }
        input.Position = 0;
        return (new PE(input), imageBase + 0x2000);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Run(long selector, long scratch, long incomingR9);
}
