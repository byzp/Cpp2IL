using System;
using System.IO;
using System.Text;
using Cpp2IL.Core.InstructionSets;
using Iced.Intel;
using LibCpp2IL.PE;
using Decoder = Iced.Intel.Decoder;

namespace Cpp2IL.Core.Tests;

public class PeImportTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void AnImageWithoutAnExportDirectoryHasNoNamedEntryPoints(bool x86)
    {
        var (pe, _) = PeImageMemoryTests.Image(x86);
        Assert.That(pe.GetVirtualAddressOfExportedFunctionByName("il2cpp_get_corlib"), Is.Zero);
        Assert.That(pe.GetVirtualAddressOfExportedFunctionByName("il2cpp_class_from_name"), Is.Zero, "cached empty exports agree");
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ImportsUseOriginalNamesAndExactIatSlotsRatherThanBoundPointers(bool x86)
    {
        var (pe, imageBase) = Image(x86);
        Assert.That(pe.GetImportByAddress(imageBase + 0x1008), Is.EqualTo(("KERNEL32.dll", "GetCurrentThreadId")));
        Assert.That(pe.GetImportByAddress(imageBase + 0x1008), Is.EqualTo(("KERNEL32.dll", "GetCurrentThreadId")), "cached names agree");
        Assert.That(pe.GetImportByAddress(imageBase + 0x1009), Is.Null);
        Assert.That(pe.GetImportByAddress(imageBase + 0x1010), Is.Null);
        Assert.That(pe.GetImportByAddress(0x12345678), Is.Null);
        Assert.That(pe.GetImportByAddress(ulong.MaxValue), Is.Null);
    }

    [TestCase("bound")]
    [TestCase("ordinal")]
    [TestCase("lookup")]
    [TestCase("unterminated")]
    [TestCase("duplicate")]
    [TestCase("relocation")]
    public void UnidentifiedOrMalformedImportsCannotSupplyAnArgumentContract(string mismatch)
    {
        var (pe, imageBase) = Image(false, mismatch: mismatch);
        Assert.That(pe.GetImportByAddress(imageBase + 0x1008), Is.Null);
    }

    [TestCase("KERNEL32.dll", "GetCurrentThreadId", true)]
    [TestCase("kernel32.DLL", "GetCurrentThreadId", true)]
    [TestCase("KERNEL32.dll", "GetLastError", true)]
    [TestCase("kernel32.DLL", "GetLastError", true)]
    [TestCase("application.dll", "GetLastError", false)]
    [TestCase("KERNEL32.dll", "getlasterror", false)]
    [TestCase("KERNEL32.dll", "GetLastErrorEx", false)]
    [TestCase("baselib.dll", "?Baselib_Thread_GetCurrentThreadId@il2cpp_baselib@@YA_JXZ", true)]
    [TestCase("KERNEL32.dll", "SetThreadAffinityMask", false)]
    [TestCase("application.dll", "GetCurrentThreadId", false)]
    [TestCase("baselib.dll", "?Baselib_Thread_GetCurrentThreadId@il2cpp_baselib@@YA_JH@Z", false)]
    public void OnlyTheKnownZeroArgumentImportSignaturesProveNonObservation(string module, string name, bool expected)
    {
        var (pe, imageBase) = Image(false, module, name);
        var bytes = Convert.FromHexString("ff1502000000");
        var decoder = Iced.Intel.Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = imageBase + 0x1000;
        var instruction = decoder.Decode();
        Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction), Is.EqualTo(expected));
        instruction.MemoryDisplacement64++;
        Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction), Is.False);
    }

    [TestCase("?Baselib_SystemSemaphore_Acquire@il2cpp_baselib@@YAXUBaselib_SystemSemaphore_Handle@1@@Z")]
    [TestCase("?Baselib_SystemSemaphore_Release@il2cpp_baselib@@YAXUBaselib_SystemSemaphore_Handle@1@I@Z")]
    public void SemaphoresKeepTheirHandleArgumentAndDoNotConsumeHigherIntegerSlots(string name)
    {
        var (pe, imageBase) = Image(false, "baselib.dll", name);
        var decoder = Iced.Intel.Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString("ff1502000000"))); decoder.IP = imageBase + 0x1000;
        var instruction = decoder.Decode();
        Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, Register.RCX), Is.False);
        Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, Register.R9), Is.True);
    }

    [TestCase("HeapAlloc")]
    [TestCase("HeapFree")]
    public void HeapOperationsKeepTheirThreeActualArgumentsAndExcludeOnlyTheFourthIntegerSlot(string name)
    {
        var (pe, imageBase) = Image(false, "KERNEL32.dll", name);
        foreach (var bytes in new[] { "ff1502000000", "ff2502000000" })
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(bytes))); decoder.IP = imageBase + 0x1000;
            var instruction = decoder.Decode();
            foreach (var register in new[] { Register.RCX, Register.RDX, Register.R8, Register.XMM0, Register.None })
                Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, register), Is.False);
            Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, Register.R9), Is.True);
            Assert.That(instruction.Mnemonic, Is.EqualTo(bytes == "ff1502000000" ? Mnemonic.Call : Mnemonic.Jmp));
        }
    }

    [TestCase("application.dll", "HeapFree")]
    [TestCase("KERNEL32.dll", "HeapFreeEx")]
    [TestCase("KERNEL32.dll", "RtlFreeHeap")]
    [TestCase("KERNEL32.dll", "SetLastError")]
    public void OtherImportsCannotBorrowHeapOrZeroArgumentErrorContracts(string module, string name)
    {
        var (pe, imageBase) = Image(false, module, name);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString("ff1502000000"))); decoder.IP = imageBase + 0x1000;
        Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, decoder.Decode(), Register.R9), Is.False);
    }

    [TestCase("HeapFree", false, false)]
    [TestCase("HeapFree", true, true)]
    [TestCase("GetLastError", false, false)]
    [TestCase("GetLastError", true, true)]
    public void ReturningHeapAndErrorCallsDoNotInventAClobberOfAnIgnoredInput(string name, bool overwritten, bool expected)
    {
        var (pe, imageBase) = Image(false, "KERNEL32.dll", name);
        var bytes = Convert.FromHexString("ff1502000000" + (overwritten ? "4531c9" : "") + "498bc1c3");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = imageBase + 0x1000;
        var native = new System.Collections.Generic.Dictionary<ulong, Instruction>();
        while (decoder.IP < imageBase + 0x1000 + (ulong)bytes.Length)
        { var instruction = decoder.Decode(); native.Add(instruction.IP, instruction); }
        var proof = new X86RegisterInputs(address => native.TryGetValue(address, out var instruction) ? instruction : null,
            importedCallDoesNotRead: (instruction, register) => X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, register));
        Assert.That(proof.DoesNotRead(imageBase + 0x1000, Register.R9), Is.EqualTo(expected));
        Assert.That(native[imageBase + 0x1000].Mnemonic, Is.EqualTo(Mnemonic.Call), "memory release and error-state reads remain calls");
    }

    [TestCase("EnterCriticalSection")]
    [TestCase("InitializeCriticalSectionAndSpinCount")]
    public void CriticalSectionContractsApplyToOrdinaryCallsAndTailCalls(string name)
    {
        var (pe, imageBase) = Image(false, "KERNEL32.dll", name);
        foreach (var bytes in new[] { "ff1502000000", "ff2502000000" })
        {
            var decoder = Iced.Intel.Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(bytes))); decoder.IP = imageBase + 0x1000;
            var instruction = decoder.Decode();
            Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, Register.RCX), Is.False);
            Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, Register.R9), Is.True);
        }
    }

    [TestCase("InitializeSRWLock")]
    [TestCase("AcquireSRWLockShared")]
    [TestCase("AcquireSRWLockExclusive")]
    [TestCase("ReleaseSRWLockShared")]
    [TestCase("ReleaseSRWLockExclusive")]
    [TestCase("TryAcquireSRWLockShared")]
    [TestCase("TryAcquireSRWLockExclusive")]
    public void SrwLockContractsKeepTheirLockPointerAndIgnoreOnlyHigherIntegerSlots(string name)
    {
        var (pe, imageBase) = Image(false, "KERNEL32.dll", name);
        foreach (var bytes in new[] { "ff1502000000", "ff2502000000" })
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(bytes))); decoder.IP = imageBase + 0x1000;
            var instruction = decoder.Decode();
            Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, Register.RCX), Is.False);
            foreach (var register in new[] { Register.RDX, Register.R8, Register.R9 })
                Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, register), Is.True);
            Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, Register.XMM0), Is.False);
        }
    }

    [TestCase("application.dll", "AcquireSRWLockShared")]
    [TestCase("KERNEL32.dll", "AcquireSRWLockSharedEx")]
    [TestCase("KERNEL32.dll", "SleepConditionVariableSRW")]
    public void OtherSymbolsCannotBorrowTheOneArgumentLockContract(string module, string name)
    {
        var (pe, imageBase) = Image(false, module, name);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString("ff1502000000"))); decoder.IP = imageBase + 0x1000;
        Assert.That(X86RegisterInputs.ImportedCallDoesNotRead(pe, decoder.Decode(), Register.R8), Is.False);
    }

    [TestCase(false, false)]
    [TestCase(true, true)]
    public void SrwImportsDoNotEraseARegisterReadAfterReturning(bool overwritten, bool expected)
    {
        var (pe, imageBase) = Image(false, "KERNEL32.dll", "AcquireSRWLockShared");
        var bytes = Convert.FromHexString("ff1502000000" + (overwritten ? "4531c0" : "") + "498bc0c3");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = imageBase + 0x1000;
        var instructions = new System.Collections.Generic.Dictionary<ulong, Instruction>();
        while (decoder.IP < imageBase + 0x1000 + (ulong)bytes.Length) { var instruction = decoder.Decode(); instructions.Add(instruction.IP, instruction); }
        var proof = new X86RegisterInputs(address => instructions.TryGetValue(address, out var instruction) ? instruction : null,
            importedCallDoesNotRead: (instruction, register) => X86RegisterInputs.ImportedCallDoesNotRead(pe, instruction, register));
        Assert.That(proof.DoesNotRead(imageBase + 0x1000, Register.R8), Is.EqualTo(expected));
        Assert.That(instructions[imageBase + 0x1000].Mnemonic, Is.EqualTo(Mnemonic.Call), "synchronization remains a real call");
    }

    [TestCase(false, "KERNEL32.dll", "RaiseException", true)]
    [TestCase(true, "KERNEL32.dll", "RaiseException", false)]
    [TestCase(false, "application.dll", "RaiseException", false)]
    [TestCase(false, "KERNEL32.dll", "RaiseExceptionEx", false)]
    public void NativeTerminalProofsUseExactOriginalPeImportSymbols(bool x86, string module, string name, bool expected)
    {
        var (pe, imageBase) = Image(x86, module, name);
        var bytes = Convert.FromHexString("ba01000000ff15fdffffffc3");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = imageBase + 0x1000;
        var native = new System.Collections.Generic.Dictionary<ulong, Instruction>();
        while (decoder.IP < imageBase + 0x1000 + (ulong)bytes.Length) { var instruction = decoder.Decode(); native.Add(instruction.IP, instruction); }
        var proof = new X86NativeNonReturningCalls(address => native.TryGetValue(address, out var instruction) ? instruction : null,
            instruction => X86NativeNonReturningCalls.ResolveImport(pe, instruction), new System.Collections.Generic.HashSet<ulong>());
        Assert.That(proof.DoesNotReturn(imageBase + 0x1000), Is.EqualTo(expected));
        var call = native[imageBase + 0x1005];
        call.MemoryDisplacement64++;
        Assert.That(X86NativeNonReturningCalls.ResolveImport(pe, call), Is.Null);
        call = native[imageBase + 0x1005]; call.SegmentPrefix = Register.FS;
        Assert.That(X86NativeNonReturningCalls.ResolveImport(pe, call), Is.Null);
    }

    private static (PE Pe, ulong Base) Image(bool x86, string module = "KERNEL32.dll", string name = "GetCurrentThreadId", string mismatch = "")
    {
        var (original, imageBase) = PeImageMemoryTests.Image(x86);
        var input = new MemoryStream(); input.Write(original.GetRawBinaryContent()); input.SetLength(0x1000);
        using var writer = new BinaryWriter(input, Encoding.ASCII, leaveOpen: true);
        var section = 0x98 + (x86 ? 224 : 240) + 40;
        input.Position = section + 8; writer.Write(0x600u); writer.Write(0x2000u); writer.Write(0x600u); writer.Write(0x400u);
        var directories = 0x98 + (x86 ? 96 : 112);
        input.Position = directories + 8; writer.Write(0x2000u); writer.Write(mismatch == "unterminated" ? 20u : mismatch == "duplicate" ? 60u : 40u);
        input.Position = 0x400; writer.Write(mismatch == "bound" ? 0u : mismatch == "lookup" ? 0xfffffff0u : 0x2060u);
        input.Position = 0x40c; writer.Write(0x20c0u); writer.Write(0x1008u);
        if (mismatch == "duplicate")
        {
            input.Position = 0x414; writer.Write(0x2060u);
            input.Position = 0x420; writer.Write(0x20c0u); writer.Write(0x1008u);
        }
        input.Position = 0x460;
        if (x86) writer.Write(0x2120u); else writer.Write(mismatch == "ordinal" ? (1UL << 63) | 7 : 0x2120UL);
        input.Position = 0x4c0; writer.Write(Encoding.ASCII.GetBytes(module + '\0'));
        input.Position = 0x522; writer.Write(Encoding.ASCII.GetBytes(name + '\0'));
        input.Position = 0x208; writer.Write(0x12345678u); // An IAT is overwritten by the loader.
        if (mismatch == "relocation")
        {
            input.Position = directories + 5 * 8; writer.Write(0x2300u); writer.Write(12u);
            input.Position = 0x700; writer.Write(0x2000u); writer.Write(12u); writer.Write((ushort)0xa060); writer.Write((ushort)0);
        }
        input.Position = 0;
        return (new PE(input), imageBase);
    }
}
