using System;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;
using Cpp2IL.Core.InstructionSets;
using LibCpp2IL.PE;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86LeafSwitchCopyTests
{
    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, false, true)]
    [TestCase(true, true, true)]
    public void GuardedSourceCopiesPreserveEveryCaseAndActualIncomingReads(bool selfCopy, bool readsR9, bool boundedBranch)
    {
        var (bytes, rvas, jump, _) = Body(selfCopy ? "self copy" : "", readsR9, boundedBranch);
        var (pe, entry) = Image(bytes, rvas);
        var switches = X86NativeSwitchTargets.ForBinary(pe);
        Assert.That(switches.TargetsForFunction(entry, entry + (ulong)jump), Is.EqualTo(rvas.Select(rva => entry + rva)));
        N.Instruction? Read(ulong address)
        {
            if (!pe.TryReadReadOnlyBytes(address, 15, out var data)) return null;
            var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(data)); decoder.IP = address;
            return decoder.Decode();
        }
        var inputs = new X86RegisterInputs(Read, functionBranchTargets: switches.TargetsForFunction, branchFunctionEntry: switches.EntryForBranch);
        Assert.That(inputs.DoesNotRead(entry, N.Register.R9), Is.EqualTo(!readsR9));
        Assert.That(inputs.DoesNotRead(entry, N.Register.RCX), Is.False);

        if (RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires x64 native execution.");
        var program = new byte[0x127]; Convert.FromHexString("4d89c1").CopyTo(program, 0); bytes.CopyTo(program, 3);
        rvas.SelectMany(BitConverter.GetBytes).ToArray().CopyTo(program, 0x103);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var execute = Marshal.GetDelegateForFunctionPointer<Run>(cpu.Address);
        foreach (var selector in new[] { -1L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, long.MinValue, long.MaxValue, 0x100000001L, unchecked((long)0xffffffff00000008UL) })
        foreach (var incoming in new[] { 0L, 19, long.MinValue, long.MaxValue })
        {
            var value = unchecked((uint)selector);
            var expected = value is >= 1 and <= 8 ? readsR9 && value == 8 ? unchecked((byte)incoming) : (byte)(1 << (int)(value - 1)) : (byte)0;
            Assert.That(execute(selector, 0, incoming), Is.EqualTo(expected), $"selector={selector:X} R9={incoming:X}");
        }
    }

    [TestCase("missing copy")]
    [TestCase("wrong source")]
    [TestCase("signed guard")]
    [TestCase("source partial write")]
    [TestCase("source full write")]
    [TestCase("source conditional write")]
    [TestCase("index write")]
    [TestCase("changed flags")]
    [TestCase("bypassed copy")]
    [TestCase("narrow copy")]
    [TestCase("ambiguous source")]
    [TestCase("mutable table")]
    [TestCase("relocated table")]
    public void UnprovenCopiedSelectorsCannotSupplyDispatchEdges(string mismatch)
    {
        var (bytes, rvas, jump, _) = Body(mismatch, false);
        var (pe, entry) = Image(bytes, rvas, mismatch);
        Assert.That(X86NativeSwitchTargets.ForBinary(pe).TargetsForFunction(entry, entry + (ulong)jump), Is.Null);
    }

    [Test]
    public void ASourceGuardDoesNotProveAnEntryThatSkipsItsCopy()
    {
        var (bytes, rvas, jump, copy) = Body("", false);
        var (pe, entry) = Image(bytes, rvas); var switches = X86NativeSwitchTargets.ForBinary(pe);
        Assert.That(switches.TargetsForFunction(entry, entry + (ulong)jump), Has.Count.EqualTo(9));
        Assert.That(switches.TargetsForFunction(entry + (ulong)copy, entry + (ulong)jump), Is.Null);
        Assert.That(switches.TargetsForFunction(entry + (ulong)copy + 3, entry + (ulong)jump), Is.Null);
        Assert.That(switches.TargetsForFunction(entry, entry + (ulong)jump), Has.Count.EqualTo(9));
    }

    [Test]
    public void AnUnrelatedCopyAfterDispatchCannotEnlargeItsAlreadyGuardedTable()
    {
        var (bytes, rvas, jump, _) = Body("unrelated source", false);
        var (pe, entry) = Image(bytes, rvas, "unrelated source");
        Assert.That(X86NativeSwitchTargets.ForBinary(pe).TargetsForFunction(entry, entry + (ulong)jump),
            Is.EqualTo(rvas.Select(rva => entry + rva)));
    }

    private static (byte[] Bytes, uint[] Rvas, int Jump, int Copy) Body(string mismatch, bool readsR9, bool boundedBranch = false)
    {
        using var code = new MemoryStream(); using var writer = new BinaryWriter(code);
        void Hex(string value) => writer.Write(Convert.FromHexString(value));
        if (mismatch == "bypassed copy") Hex("85ff7400");
        var selfCopy = mismatch is "self copy" or "unrelated source";
        if (selfCopy) Hex("89c8");
        Hex(selfCopy ? "83f808" : "83f908");
        if (mismatch == "changed flags") Hex("85db");
        var guard = (int)code.Length; Hex(mismatch == "signed guard" ? "7f00" : boundedBranch ? "7600" : "7700");
        if (boundedBranch) Hex("32c0c3");
        if (mismatch == "source partial write") Hex("b107");
        if (mismatch == "source full write") Hex("89d9");
        if (mismatch == "source conditional write") Hex("0f45cb");
        if (mismatch == "ambiguous source") Hex("4863c2");
        var copy = (int)code.Length;
        Hex(mismatch switch { "missing copy" => "909090", "wrong source" => "4863c2", "self copy" or "unrelated source" => "4863c0", "narrow copy" => "480fbfc1", _ => "4863c1" });
        if (mismatch == "index write") Hex("48ffc0");
        var image = (int)code.Length; Hex("488d15"); writer.Write(-(image + 7));
        Hex("8b8c82000100004803ca"); var jump = (int)code.Length; Hex("ffe1");
        var rvas = new uint[9];
        for (var index = 1; index <= 8; index++)
        {
            rvas[index] = (uint)code.Length;
            if (mismatch == "unrelated source" && index == 8) Hex("83fa204863c2");
            if (readsR9 && index == 8) Hex("4c89c8c3");
            else { writer.Write((byte)0xb0); writer.Write((byte)(1 << (index - 1))); Hex("c3"); }
        }
        rvas[0] = (uint)code.Length; Hex("32c0c3");
        var bytes = code.ToArray(); bytes[guard + 1] = checked((byte)((boundedBranch ? copy : rvas[0]) - guard - 2));
        if (mismatch == "bypassed copy") bytes[3] = checked((byte)(image - 4));
        return (bytes, rvas, jump, copy);
    }

    private static (PE Pe, ulong Entry) Image(byte[] bytes, uint[] rvas, string mismatch = "")
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var input = new MemoryStream(); input.Write(original.GetRawBinaryContent()); input.SetLength(0x1000);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        var section = 0x98 + 240 + 40;
        input.Position = section + 8; writer.Write(0x800u); writer.Write(0x2000u); writer.Write(0x800u); writer.Write(0x400u);
        input.Position = section + 36; writer.Write(0x60000020u);
        input.Position = 0x400; writer.Write(bytes);
        input.Position = mismatch == "mutable table" ? 0x200 : 0x500; foreach (var rva in rvas) writer.Write(rva);
        if (mismatch == "unrelated source") writer.Write(0xdeadbeefu);
        if (mismatch == "mutable table") { input.Position = 0x400 + bytes.AsSpan().IndexOf(Convert.FromHexString("8b8c82")) + 3; writer.Write(-0x1000); }
        if (mismatch == "relocated table")
        {
            input.Position = 0x98 + 112 + 5 * 8; writer.Write(0x2500u); writer.Write(12u);
            input.Position = 0x900; writer.Write(0x2000u); writer.Write(12u); writer.Write((ushort)0xa100); writer.Write((ushort)0);
        }
        input.Position = 0;
        return (new PE(input), imageBase + 0x2000);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate byte Run(long selector, long scratch, long incomingR9);
}
