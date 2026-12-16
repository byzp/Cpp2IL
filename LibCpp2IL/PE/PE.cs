using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.IO;
using System.Linq;
using LibCpp2IL.Logging;

namespace LibCpp2IL.PE;

public sealed class PE : Il2CppBinary
{
    //Initialized in constructor
    private readonly byte[] raw;

    //PE-Specific Stuff
    private readonly SectionHeader[] peSectionHeaders;
    private readonly ulong peImageBase;
    private readonly OptionalHeader64? peOptionalHeader64;
    private readonly OptionalHeader? peOptionalHeader32;

    //Disable null check because this stuff is initialized post-constructor
#pragma warning disable 8618
    private uint[]? peExportedFunctionPointers;
    private uint[] peExportedFunctionNamePtrs;
    private ushort[] peExportedFunctionOrdinals;

    //Il2cpp binary fields:

    //Top-level structs

    //Pointers

    public PE(MemoryStream input) : base(input)
    {
        raw = input.GetBuffer();
        LibLogger.Verbose("\tReading PE File Header...");
        var start = DateTime.Now;

        if (ReadUInt16() != 0x5A4D) //Magic number
            throw new FormatException("ERROR: Magic number mismatch.");
        Position = 0x3C; //Signature position position (lol)
        Position = ReadUInt32(); //Signature position
        if (ReadUInt32() != 0x00004550) //Signature
            throw new FormatException("ERROR: Invalid PE file signature");

        var fileHeader = ReadReadable<FileHeader>();
        if (fileHeader.Machine == 0x014c) //Intel 386
        {
            is32Bit = true;
            InstructionSetId = DefaultInstructionSets.X86_32;
            peOptionalHeader32 = ReadReadable<OptionalHeader>();
            peImageBase = peOptionalHeader32.ImageBase;
        }
        else if (fileHeader.Machine == 0x8664) //AMD64
        {
            InstructionSetId = DefaultInstructionSets.X86_64;
            peOptionalHeader64 = ReadReadable<OptionalHeader64>();
            peImageBase = peOptionalHeader64.ImageBase;
        }
        else
        {
            throw new NotSupportedException("ERROR: Unsupported machine.");
        }

        peSectionHeaders = ReadReadableArrayAtRawAddr<SectionHeader>(-1, fileHeader.NumberOfSections);

        LibLogger.VerboseNewline($"OK ({(DateTime.Now - start).TotalMilliseconds} ms)");
        LibLogger.VerboseNewline($"\t\tImage Base at 0x{peImageBase:X}");
        LibLogger.VerboseNewline($"\t\tDLL is {(is32Bit ? "32" : "64")}-bit");
    }
#pragma warning restore 8618

    public override long MapVirtualAddressToRaw(ulong uiAddr, bool throwOnError = true)
    {
        if (uiAddr < peImageBase)
            if (throwOnError)
                throw new OverflowException($"Provided address, 0x{uiAddr:X}, was less than image base, 0x{peImageBase:X}");
            else
                return VirtToRawInvalidNoMatch;

        var rva = uiAddr - peImageBase;
        if (rva > uint.MaxValue)
        {
            if (throwOnError)
                throw new ArgumentOutOfRangeException(nameof(uiAddr), "The address does not have a PE RVA.");
            return VirtToRawInvalidOutOfBounds;
        }
        var section = peSectionHeaders.FirstOrDefault(x => rva >= x.VirtualAddress && rva - x.VirtualAddress < x.VirtualSize);

        if (section == null)
        {
            if (throwOnError)
                throw new ArgumentOutOfRangeException(nameof(uiAddr), $"Provided address maps to image offset 0x{rva:X} which is outside the range of every section in the file");

            return VirtToRawInvalidOutOfBounds;
        }

        var withinSection = rva - section.VirtualAddress;
        var offset = (ulong)section.PointerToRawData + withinSection;
        if (withinSection >= section.SizeOfRawData || offset >= (ulong)raw.Length)
        {
            if (throwOnError)
                throw new ArgumentOutOfRangeException(nameof(uiAddr), "The image address is not backed by file bytes.");
            return VirtToRawInvalidOutOfBounds;
        }
        return (long)offset;
    }

    public override ulong MapRawAddressToVirtual(uint offset, bool throwOnError = true)
    {
        var section = peSectionHeaders.FirstOrDefault(x => offset >= x.PointerToRawData && offset < x.PointerToRawData + x.SizeOfRawData);
        if (section == null)
            if (throwOnError)
                throw new InvalidOperationException($"Provided offset, 0x{offset:X}, does not fall within any section of the PE file.");
            else
                return 0;

        return peImageBase + section.VirtualAddress + offset - section.PointerToRawData;
    }

    [MemberNotNull(nameof(peExportedFunctionPointers))]
    private void LoadPeExportTable()
    {
        uint addrExportTable;
        if (is32Bit)
        {
            if (peOptionalHeader32?.DataDirectory == null || peOptionalHeader32.DataDirectory.Length == 0)
                throw new InvalidDataException("Could not load 32-bit optional header or data directory, or data directory was empty!");

            //We assume, per microsoft guidelines, that the first datadirectory is the export table.
            addrExportTable = peOptionalHeader32.DataDirectory.First().VirtualAddress;
        }
        else
        {
            if (peOptionalHeader64?.DataDirectory == null || peOptionalHeader64.DataDirectory.Length == 0)
                throw new InvalidDataException("Could not load 64-bit optional header or data directory, or data directory was empty!");

            //We assume, per microsoft guidelines, that the first datadirectory is the export table.
            addrExportTable = peOptionalHeader64.DataDirectory.First().VirtualAddress;
        }

        try
        {
            //Non-virtual addresses for these
            var directoryEntryExports = ReadReadableAtVirtualAddress<PeDirectoryEntryExport>(addrExportTable + peImageBase);

            peExportedFunctionPointers = ReadClassArrayAtVirtualAddress<uint>(directoryEntryExports.RawAddressOfExportTable + peImageBase, directoryEntryExports.NumberOfExports);
            peExportedFunctionNamePtrs = ReadClassArrayAtVirtualAddress<uint>(directoryEntryExports.RawAddressOfExportNameTable + peImageBase, directoryEntryExports.NumberOfExportNames);
            peExportedFunctionOrdinals = ReadClassArrayAtVirtualAddress<ushort>(directoryEntryExports.RawAddressOfExportOrdinalTable + peImageBase, directoryEntryExports.NumberOfExportNames); //This uses the name count per MSoft spec
        }
        catch (EndOfStreamException)
        {
            LibLogger.WarnNewline($"PE does not appear to contain a valid export table! It would be apparently located at virt address 0x{addrExportTable + peImageBase:X}, raw 0x{MapVirtualAddressToRaw(addrExportTable + peImageBase):X}, but that's beyond the end of the binary. No exported functions will be accessible.");
            peExportedFunctionPointers = [];
            peExportedFunctionNamePtrs = [];
            peExportedFunctionOrdinals = [];
        }
    }

    public override ulong GetVirtualAddressOfExportedFunctionByName(string toFind)
    {
        if (peExportedFunctionPointers == null)
            LoadPeExportTable();

        var index = Array.FindIndex(peExportedFunctionNamePtrs, stringAddress =>
        {
            var rawStringAddress = MapVirtualAddressToRaw(stringAddress + peImageBase);
            var exportName = ReadStringToNull(rawStringAddress);
            return exportName == toFind;
        });

        if (index < 0)
            return 0;

        var ordinal = peExportedFunctionOrdinals[index];
        var functionPointer = peExportedFunctionPointers[ordinal];

        return functionPointer + peImageBase;
    }

    public override bool IsExportedFunction(ulong addr)
    {
        if (addr <= peImageBase)
            return false;

        var rva = GetRva(addr);
        if (rva > uint.MaxValue)
            return false;

        if (peExportedFunctionPointers == null)
            LoadPeExportTable();

        return Array.IndexOf(peExportedFunctionPointers, (uint)rva) >= 0;
    }

    public override bool TryGetExportedFunctionName(ulong addr, [NotNullWhen(true)] out string? name)
    {
        if (addr <= peImageBase)
        {
            return base.TryGetExportedFunctionName(addr, out name);
        }

        var rva = GetRva(addr);
        if (rva > uint.MaxValue)
        {
            return base.TryGetExportedFunctionName(addr, out name);
        }

        if (peExportedFunctionPointers == null)
            LoadPeExportTable();

        var index = Array.IndexOf(peExportedFunctionPointers, (uint)rva);
        if (index < 0)
        {
            return base.TryGetExportedFunctionName(addr, out name);
        }
        else
        {
            var rawStringAddress = MapVirtualAddressToRaw(peExportedFunctionNamePtrs[index] + peImageBase);
            name = ReadStringToNull(rawStringAddress);
            return true;
        }
    }

    public override IEnumerable<KeyValuePair<string, ulong>> GetExportedFunctions()
    {
        if (peExportedFunctionPointers == null)
            LoadPeExportTable();

        for (var i = 0; i < peExportedFunctionPointers.Length; i++)
        {
            var functionPointer = peExportedFunctionPointers[i];
            var namePointer = peExportedFunctionNamePtrs[i];

            var name = ReadStringToNull(MapVirtualAddressToRaw(namePointer + peImageBase));
            yield return new(name, functionPointer + peImageBase);
        }
    }

    public override ulong GetRva(ulong pointer)
    {
        return pointer - peImageBase;
    }

    /// <summary>
    /// Reads the initial contents of a readable PE section, including its
    /// zero-filled virtual tail. These bytes describe the loaded image before
    /// relocations or runtime writes; they are not current process memory.
    /// </summary>
    public bool TryReadInitialImageBytes(ulong address, int length, out byte[] bytes)
    {
        bytes = Array.Empty<byte>();
        if (length < 0 || address < peImageBase) return false;
        var rva = address - peImageBase;
        var section = peSectionHeaders.FirstOrDefault(s => rva >= s.VirtualAddress
            && rva - s.VirtualAddress < s.VirtualSize && (ulong)length <= s.VirtualSize - (rva - s.VirtualAddress));
        if (section == null || (section.Characteristics & 0x40000000) == 0) return false;
        var position = rva - section.VirtualAddress;
        var backed = position >= section.SizeOfRawData ? 0 : (int)Math.Min((ulong)length, section.SizeOfRawData - position);
        var offset = (ulong)section.PointerToRawData + position;
        if (backed != 0 && (offset > (ulong)raw.Length || (ulong)backed > (ulong)raw.Length - offset)) return false;
        bytes = new byte[length];
        if (backed != 0) Array.Copy(raw, (long)offset, bytes, 0, backed);
        return true;
    }

    public bool TryReadReadOnlyBytes(ulong address, int length, out byte[] bytes)
    {
        bytes = Array.Empty<byte>();
        if (length < 0 || address < peImageBase) return false;
        var rva = address - peImageBase;
        var section = peSectionHeaders.FirstOrDefault(s => rva >= s.VirtualAddress
            && rva - s.VirtualAddress <= s.SizeOfRawData && (ulong)length <= s.SizeOfRawData - (rva - s.VirtualAddress));
        // A writable table could change between calls. Its entries aren't constants.
        if (section == null || (section.Characteristics & 0x40000000) == 0 || (section.Characteristics & 0x80000000) != 0) return false;
        var offset = (ulong)section.PointerToRawData + rva - section.VirtualAddress;
        if (offset > (ulong)raw.Length || (ulong)length > (ulong)raw.Length - offset) return false;
        bytes = raw.AsSpan((int)offset, length).ToArray();
        return true;
    }

    public override ReadOnlySpan<byte> GetEntirePrimaryExecutableSection()
    {
        var primarySection = peSectionHeaders.FirstOrDefault(s => s.Name == ".text");

        if (primarySection == null)
            return ReadOnlySpan<byte>.Empty;

        return GetRawBinaryContent().Slice((int)primarySection.PointerToRawData, (int)primarySection.SizeOfRawData);
    }

    public override ulong GetVirtualAddressOfPrimaryExecutableSection() => peSectionHeaders.FirstOrDefault(s => s.Name == ".text")?.VirtualAddress + peImageBase ?? 0;

    public override byte GetByteAtRawAddress(ulong addr) => raw[addr];

    public override long RawLength => raw.Length;

    public override ReadOnlySpan<byte> GetRawBinaryContent() => raw;

    public Stream ToStream() => new MemoryStream(raw, false);
}
