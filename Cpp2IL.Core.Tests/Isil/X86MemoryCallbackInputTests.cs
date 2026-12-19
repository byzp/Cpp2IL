using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Cpp2IL.Core.InstructionSets;
using Iced.Intel;
using LibCpp2IL.PE;
using Decoder = Iced.Intel.Decoder;

namespace Cpp2IL.Core.Tests.Isil;

public class X86MemoryCallbackInputTests
{
    [TestCase(0, 1)] // malloc
    [TestCase(1, 2)] // aligned_malloc
    [TestCase(2, 1)] // free
    [TestCase(3, 1)] // aligned_free
    [TestCase(4, 2)] // calloc
    [TestCase(5, 2)] // realloc
    [TestCase(6, 3)] // aligned_realloc
    public void RegisteredCallbacksKeepEveryDocumentedArgumentForCallsAndTails(int slot, int count)
    {
        var (pe, imageBase) = Image();
        Assert.That(X86MemoryCallbackInputs.FindTable(pe), Is.EqualTo(imageBase + 0x1000));
        var proof = X86MemoryCallbackInputs.ForBinary(pe);
        foreach (var tail in new[] { false, true })
        {
            var call = Call(imageBase + 0x2300, imageBase + 0x1000 + (ulong)slot * 8, tail);
            var registers = new[] { Register.RCX, Register.RDX, Register.R8, Register.R9 };
            for (var index = 0; index < registers.Length; index++)
                Assert.That(proof.DoesNotRead(call, registers[index]), Is.EqualTo(index >= count));
            Assert.That(proof.DoesNotRead(call, Register.XMM0), Is.False);
            Assert.That(proof.DoesNotRead(call, Register.None), Is.False);
            Assert.That(call.FlowControl, Is.EqualTo(tail ? FlowControl.IndirectBranch : FlowControl.IndirectCall));
        }
    }

    [TestCase("thunk")]
    [TestCase("padding")]
    [TestCase("relocated-callback")]
    public void CompleteSettersLocateStorageWithoutAssumingInitialCallbackPointerValues(string variant)
    {
        var (pe, imageBase) = Image(variant);
        Assert.That(X86MemoryCallbackInputs.FindTable(pe), Is.EqualTo(imageBase + 0x1000));
        if (variant == "relocated-callback")
        {
            Assert.That(pe.TryReadUnrelocatedWritableImageBytes(imageBase + 0x1000, 56, out _), Is.False);
            Assert.That(pe.TryReadInitialWritableImageBytes(imageBase + 0x1000, 56, out _), Is.True);
        }
    }

    [TestCase("other-export")]
    [TestCase("no-export")]
    [TestCase("forwarder")]
    [TestCase("missing-return")]
    [TestCase("extra-call")]
    [TestCase("missing-copy")]
    [TestCase("wrong-field")]
    [TestCase("wrong-register")]
    [TestCase("wrong-destination")]
    [TestCase("readonly-callback")]
    [TestCase("executable-callback")]
    [TestCase("short-callback-span")]
    [TestCase("writable-setter")]
    [TestCase("relocated-setter")]
    [TestCase("relocated-return")]
    [TestCase("handler")]
    [TestCase("extra-store")]
    [TestCase("segment")]
    [TestCase("loop-thunk")]
    [TestCase("too-much-padding")]
    public void IncompleteOrUntrustedRegistrationCannotSupplyCallbackContracts(string variant)
    {
        var (pe, imageBase) = Image(variant);
        Assert.That(X86MemoryCallbackInputs.FindTable(pe), Is.Null);
        Assert.That(X86MemoryCallbackInputs.ForBinary(pe).DoesNotRead(Call(imageBase + 0x2300, imageBase + 0x1020), Register.R9), Is.False);
    }

    [TestCase(0x0fff)]
    [TestCase(0x1001)]
    [TestCase(0x1038)]
    [TestCase(0x1040)]
    public void OnlyExactRegisteredSlotsSupplyContracts(int rva)
    {
        var (pe, imageBase) = Image();
        Assert.That(X86MemoryCallbackInputs.ForBinary(pe).DoesNotRead(Call(imageBase + 0x2300, imageBase + (ulong)rva), Register.R9), Is.False);
    }

    [Test]
    public void SegmentOverridesAndOtherOperandsCannotBorrowARegisteredSlot()
    {
        var (pe, imageBase) = Image();
        var proof = X86MemoryCallbackInputs.ForBinary(pe);
        var call = Call(imageBase + 0x2300, imageBase + 0x1020);
        call.SegmentPrefix = Register.FS;
        Assert.That(proof.DoesNotRead(call, Register.R9), Is.False);
        call = Call(imageBase + 0x2300, imageBase + 0x1020); call.HasLockPrefix = true;
        Assert.That(proof.DoesNotRead(call, Register.R9), Is.False);
        call = Decode(Convert.FromHexString("ffd0"), imageBase + 0x2300)[imageBase + 0x2300];
        Assert.That(proof.DoesNotRead(call, Register.R9), Is.False);
    }

    [TestCase(0, false, false)]
    [TestCase(0, true, true)]
    [TestCase(2, false, false)]
    [TestCase(2, true, true)]
    [TestCase(4, false, false)]
    [TestCase(4, true, true)]
    public void ReturningAllocationAndReleaseCallbacksPreserveLaterInputDependencies(int slot, bool overwrite, bool expected)
    {
        var (pe, imageBase) = Image();
        var start = imageBase + 0x2300;
        var call = Call(start, imageBase + 0x1000 + (ulong)slot * 8);
        var native = Decode(Convert.FromHexString((overwrite ? "4531c9" : "") + "498bc1c3"), call.NextIP);
        native.Add(start, call);
        var callbacks = X86MemoryCallbackInputs.ForBinary(pe);
        var proof = new X86RegisterInputs(address => native.TryGetValue(address, out var instruction) ? instruction : null,
            importedCallDoesNotRead: callbacks.DoesNotRead);
        Assert.That(proof.DoesNotRead(start, Register.R9), Is.EqualTo(expected));
        Assert.That(native[start].Mnemonic, Is.EqualTo(Mnemonic.Call), "allocation/release effects remain real calls");
    }

    [Test]
    public void CallbackStorageContractsAreCachedPerImage()
    {
        var (good, imageBase) = Image(); var (bad, _) = Image("other-export");
        var cached = X86MemoryCallbackInputs.ForBinary(good);
        var call = Call(imageBase + 0x2300, imageBase + 0x1020);
        Assert.That(X86MemoryCallbackInputs.ForBinary(good).DoesNotRead(call, Register.R9), Is.True);
        Assert.That(X86MemoryCallbackInputs.ForBinary(bad).DoesNotRead(call, Register.R9), Is.False);
        Assert.That(X86MemoryCallbackInputs.ForBinary(good), Is.SameAs(cached));
        var (x86, _) = PeImageMemoryTests.Image(true);
        Assert.That(X86MemoryCallbackInputs.FindTable(x86), Is.Null);
    }

    private static Instruction Call(ulong address, ulong slot, bool tail = false)
    {
        var bytes = new byte[6]; bytes[0] = 0xff; bytes[1] = tail ? (byte)0x25 : (byte)0x15;
        BitConverter.GetBytes(checked((int)((long)slot - (long)address - 6))).CopyTo(bytes, 2);
        return Decode(bytes, address)[address];
    }

    private static Dictionary<ulong, Instruction> Decode(byte[] bytes, ulong address)
    {
        var result = new Dictionary<ulong, Instruction>();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        while (decoder.IP < address + (ulong)bytes.Length) { var instruction = decoder.Decode(); result.Add(instruction.IP, instruction); }
        return result;
    }

    private static (PE Pe, ulong Base) Image(string variant = "")
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var input = new MemoryStream(); input.Write(original.GetRawBinaryContent()); input.SetLength(0x1000);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        var data = 0x98 + 240;
        if (variant == "short-callback-span") { input.Position = data + 8; writer.Write(48u); }
        if (variant is "readonly-callback" or "executable-callback")
        { input.Position = data + 36; writer.Write(variant == "readonly-callback" ? 0x40000040u : 0xe0000040u); }
        input.Position = data + 40 + 8; writer.Write(0x800u); writer.Write(0x2000u); writer.Write(0x800u); writer.Write(0x400u);
        input.Position = data + 40 + 36; writer.Write(variant == "writable-setter" ? 0xe0000020u : 0x60000020u);
        var directories = 0x98 + 112;
        if (variant != "no-export") { input.Position = directories; writer.Write(0x2400u); writer.Write(0x100u); }
        input.Position = 0x800 + 20; writer.Write(1u); writer.Write(1u); writer.Write(0x2440u); writer.Write(0x2448u); writer.Write(0x2450u);
        input.Position = 0x840; writer.Write(variant == "forwarder" ? 0x2460u : 0x2000u);
        input.Position = 0x848; writer.Write(0x2460u);
        input.Position = 0x860; writer.Write(Encoding.ASCII.GetBytes((variant == "other-export" ? "set_memory_callbacks" : "il2cpp_set_memory_callbacks") + '\0'));

        using var code = new MemoryStream(); using var body = new BinaryWriter(code);
        if (variant == "thunk") body.Write(Convert.FromHexString("e900000000"));
        if (variant == "loop-thunk") body.Write(Convert.FromHexString("ebfe"));
        if (variant is "padding" or "too-much-padding") for (var index = 0; index < (variant == "padding" ? 3 : 40); index++) body.Write((byte)0x90);
        for (var offset = 0; offset < 56; offset += 16)
        {
            if (variant == "missing-copy" && offset == 32) continue;
            var scalar = offset == 48;
            if (variant == "segment" && offset == 0) body.Write((byte)0x64);
            body.Write(Convert.FromHexString(scalar ? "f20f104130" : offset == 0 ? "0f1001" : "0f1041"));
            if (!scalar && offset != 0) body.Write((byte)(variant == "wrong-field" && offset == 32 ? 24 : offset));
            body.Write(Convert.FromHexString(scalar ? "f20f1105" : variant == "wrong-register" && offset == 16 ? "0f110d" : "0f1105"));
            var target = 0x1000 + (variant == "wrong-destination" && offset == 32 ? 24 : offset);
            body.Write(target - (0x2000 + (int)code.Length + 4));
        }
        body.Write(Convert.FromHexString(variant == "missing-return" ? "cc" : variant == "extra-call" ? "ffd0c3"
            : variant == "extra-store" ? "c6050000000001c3" : "c3"));
        input.Position = 0x400; writer.Write(code.ToArray());
        if (variant is "relocated-callback" or "relocated-setter" or "relocated-return")
        {
            input.Position = directories + 5 * 8; writer.Write(0x2500u); writer.Write(12u);
            input.Position = 0x900; writer.Write(variant == "relocated-callback" ? 0x1000u : 0x2000u);
            writer.Write(12u); writer.Write((ushort)(0xa000 | (variant == "relocated-return" ? (int)code.Length - 1 : 0))); writer.Write((ushort)0);
        }
        if (variant == "handler")
        {
            input.Position = directories + 3 * 8; writer.Write(0x2500u); writer.Write(12u);
            input.Position = 0x900; writer.Write(0x2000u); writer.Write(0x2100u); writer.Write(0x2580u);
            input.Position = 0x980; writer.Write(new byte[] { 9, 0, 0, 0 });
        }
        input.Position = 0;
        return (new PE(input), imageBase);
    }
}
