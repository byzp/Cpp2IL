using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.IO;
using System.Linq;
using System.Text;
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
    private readonly Lazy<IReadOnlyList<(ulong Start, ulong End)>?> loaderWrites;
    private readonly Lazy<IReadOnlyDictionary<ulong, (string Module, string Name)>?> imports;
    private readonly Lazy<IReadOnlyList<(ulong Start, ulong End, ulong Unwind)>?> functionRanges;
    private readonly ConcurrentDictionary<ulong, bool> handlerFreeUnwind = new();
    private readonly ConcurrentDictionary<ulong, bool> exceptionSearchFreeUnwind = new();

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
        loaderWrites = new Lazy<IReadOnlyList<(ulong Start, ulong End)>?>(GetLoaderWriteRanges);
        imports = new Lazy<IReadOnlyDictionary<ulong, (string Module, string Name)>?>(ReadImports);
        functionRanges = new Lazy<IReadOnlyList<(ulong Start, ulong End, ulong Unwind)>?>(ReadFunctionRanges);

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

        // A normal PE may have no exports. Zero is an absent directory, not
        // an RVA pointing at an export descriptor in the image headers.
        if (addrExportTable == 0)
        {
            peExportedFunctionPointers = [];
            peExportedFunctionNamePtrs = [];
            peExportedFunctionOrdinals = [];
            return;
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

    /// <summary>Identifies a normal import by its loader-populated IAT slot, using the original lookup table.</summary>
    public (string Module, string Name)? GetImportByAddress(ulong address)
        => imports.Value is { } table && table.TryGetValue(address, out var symbol) ? symbol : null;

    /// <summary>Finds the containing immutable AMD64 RUNTIME_FUNCTION interval. Missing or malformed tables return no interval.</summary>
    public (ulong Start, ulong End)? GetRuntimeFunctionRange(ulong address)
    {
        if (is32Bit || !TryReadReadOnlyExecutableBytes(address, 1, out _) || functionRanges.Value is not { } ranges) return null;
        var low = 0; var high = ranges.Count - 1;
        while (low <= high)
        {
            var middle = low + (high - low) / 2; var range = ranges[middle];
            if (address < range.Start) high = middle - 1;
            else if (address >= range.End) low = middle + 1;
            else return (range.Start, range.End);
        }
        return null;
    }

    /// <summary>Whether immutable AMD64 unwind evidence, including proven register-save chains, excludes a local exception handler.</summary>
    public bool IsExceptionHandlerFree(ulong address)
        => IsExceptionHandlerFree(address, allowTerminationHandler: false);

    /// <summary>
    /// Excludes local exception-search handlers. A termination-only handler
    /// runs during unwinding and cannot handle the initial exception search.
    /// This supports nonreturn proofs; cleanup can still observe inputs.
    /// </summary>
    public bool IsExceptionSearchHandlerFree(ulong address)
        => IsExceptionHandlerFree(address, allowTerminationHandler: true);

    private bool IsExceptionHandlerFree(ulong address, bool allowTerminationHandler)
    {
        if (is32Bit || !TryReadReadOnlyExecutableBytes(address, 1, out _) || functionRanges.Value is not { } ranges) return false;
        var low = 0; var high = ranges.Count - 1;
        while (low <= high)
        {
            var middle = low + (high - low) / 2;
            var range = ranges[middle];
            if (address < range.Start) high = middle - 1;
            else if (address >= range.End) low = middle + 1;
            else return (allowTerminationHandler ? exceptionSearchFreeUnwind : handlerFreeUnwind).GetOrAdd(range.Unwind, unwind =>
            {
                var visited = new HashSet<ulong>();
                byte? frame = null;
                while (visited.Count < 64 && visited.Add(unwind))
                {
                    if (!TryReadReadOnlyUnrelocatedBytes(unwind, 4, out var header) || (header[0] & 7) is not (1 or 2)
                        || frame is { } expected && header[3] != expected) return false;
                    var length = 4 + ((header[2] + 1) & ~1) * 2;
                    if (header[0] >> 3 == 0) return TryReadReadOnlyUnrelocatedBytes(unwind, length, out _);
                    if (header[0] >> 3 == 4)
                    {
                        // CHAININFO cannot also name a handler. These secondary
                        // records only save registers: they inherit the primary
                        // fixed allocation and must keep its frame information.
                        if (!TryReadReadOnlyUnrelocatedBytes(unwind, length + 12, out var chain)
                            || !IsRegisterSaveUnwind(chain)) return false;
                        frame = header[3];
                        var start = BitConverter.ToUInt32(chain, length);
                        var end = BitConverter.ToUInt32(chain, length + 4);
                        var parent = BitConverter.ToUInt32(chain, length + 8);
                        if (start >= end || parent == 0 || (parent & 3) != 0 || peImageBase > ulong.MaxValue - end
                            || peImageBase > ulong.MaxValue - parent) return false;
                        var parentLow = 0; var parentHigh = ranges.Count - 1; var found = false;
                        while (parentLow <= parentHigh)
                        {
                            var parentMiddle = parentLow + (parentHigh - parentLow) / 2; var candidate = ranges[parentMiddle];
                            if (candidate.Start < peImageBase + start) parentLow = parentMiddle + 1;
                            else if (candidate.Start > peImageBase + start) parentHigh = parentMiddle - 1;
                            else
                            {
                                found = candidate.End == peImageBase + end && candidate.Unwind == peImageBase + parent
                                    && IsReadOnlyExecutableRange(start, end)
                                    && TryReadReadOnlyExecutableBytes(candidate.Start, 1, out _);
                                break;
                            }
                        }
                        if (!found) return false;
                        unwind = peImageBase + parent;
                        continue;
                    }
                    // UHANDLER alone participates only in termination. Keep
                    // cleanup excluded from the stronger input-observation proof.
                    if (!allowTerminationHandler || header[0] >> 3 != 2
                        || !TryReadReadOnlyUnrelocatedBytes(unwind, length + 4, out var record)) return false;
                    var handler = BitConverter.ToUInt32(record, length);
                    return handler != 0 && peImageBase <= ulong.MaxValue - handler
                        && TryReadReadOnlyExecutableBytes(peImageBase + handler, 1, out _);
                }
                return false; // cyclic or unbounded metadata supplies no contract
            });
        }
        // Leaf routines without a static RUNTIME_FUNCTION have no local PE handler.
        return true;
    }

    private bool IsReadOnlyExecutableRange(uint start, uint end) => peSectionHeaders.Any(section =>
        start >= section.VirtualAddress && (ulong)start - section.VirtualAddress < Math.Min(section.VirtualSize, section.SizeOfRawData)
        && (ulong)end - start <= Math.Min(section.VirtualSize, section.SizeOfRawData) - ((ulong)start - section.VirtualAddress)
        && (section.Characteristics & 0xe0000000) == 0x60000000
        && (ulong)section.PointerToRawData + start - section.VirtualAddress <= (ulong)raw.Length
        && (ulong)end - start <= (ulong)raw.Length - ((ulong)section.PointerToRawData + start - section.VirtualAddress));

    private static bool IsRegisterSaveUnwind(byte[] record)
    {
        if ((record[0] & 7) != 1 || record[3] != 0 && !IsNonvolatileRegister(record[3] & 15)) return false;
        var previousOffset = (int)record[1];
        for (var slot = 0; slot < record[2];)
        {
            var offset = 4 + slot * 2;
            var operation = record[offset + 1] & 15; var register = record[offset + 1] >> 4;
            if (record[offset] > previousOffset) return false;
            previousOffset = record[offset];
            var slots = operation is 4 or 8 ? 2 : operation is 5 or 9 ? 3 : 0;
            if (slots == 0 || slot + slots > record[2]
                || (operation is 4 or 5 ? !IsNonvolatileRegister(register) : register < 6)
                || operation is 5 or 9 && BitConverter.ToUInt32(record, offset + 2) % (operation == 5 ? 8u : 16u) != 0) return false;
            slot += slots;
        }
        return true;

        static bool IsNonvolatileRegister(int register) => register is 3 or 5 or 6 or 7 or >= 12 and <= 15;
    }

    private IReadOnlyList<(ulong Start, ulong End, ulong Unwind)>? ReadFunctionRanges()
    {
        var result = new List<(ulong Start, ulong End, ulong Unwind)>();
        var directories = peOptionalHeader64?.DataDirectory;
        if (directories == null || directories.Length < 4) return result;
        var directory = directories[3];
        if (directory.VirtualAddress == 0 && directory.Size == 0) return result;
        if (directory.VirtualAddress == 0 || directory.Size == 0 || directory.Size % 12 != 0 || directory.Size > 1 << 24
            || peImageBase > ulong.MaxValue - directory.VirtualAddress
            || !TryReadReadOnlyUnrelocatedBytes(peImageBase + directory.VirtualAddress, (int)directory.Size, out var bytes)) return null;
        for (var offset = 0; offset < bytes.Length; offset += 12)
        {
            var start = BitConverter.ToUInt32(bytes, offset); var end = BitConverter.ToUInt32(bytes, offset + 4);
            var unwind = BitConverter.ToUInt32(bytes, offset + 8);
            if (start >= end || unwind == 0 || (unwind & 3) != 0 || peImageBase > ulong.MaxValue - end
                || peImageBase > ulong.MaxValue - unwind || result.Count != 0 && peImageBase + start < result[^1].End) return null;
            result.Add((peImageBase + start, peImageBase + end, peImageBase + unwind));
        }
        return result;
    }

    private IReadOnlyDictionary<ulong, (string Module, string Name)>? ReadImports()
    {
        var directories = peOptionalHeader64?.DataDirectory ?? peOptionalHeader32?.DataDirectory;
        var result = new Dictionary<ulong, (string Module, string Name)>();
        var slots = new HashSet<ulong>();
        if (directories == null || directories.Length < 2) return result;
        var directory = directories[1];
        if (directory.VirtualAddress == 0 && directory.Size == 0) return result;
        if (directory.VirtualAddress == 0 || directory.Size < 20 || directory.Size > 1 << 20
            || !TryReadReadOnlyUnrelocatedBytes(peImageBase + directory.VirtualAddress, (int)directory.Size, out var descriptors)) return null;
        string? Name(uint rva)
        {
            var bytes = new List<byte>();
            for (var index = 0; index < 1024; index++)
            {
                if ((ulong)rva + (uint)index > uint.MaxValue
                    || !TryReadReadOnlyUnrelocatedBytes(peImageBase + rva + (uint)index, 1, out var value)) return null;
                if (value[0] == 0) return bytes.Count == 0 ? null : Encoding.ASCII.GetString(bytes.ToArray());
                if (value[0] > 127) return null;
                bytes.Add(value[0]);
            }
            return null;
        }
        for (var offset = 0; offset <= descriptors.Length - 20; offset += 20)
        {
            var lookup = BitConverter.ToUInt32(descriptors, offset);
            var name = BitConverter.ToUInt32(descriptors, offset + 12);
            var destination = BitConverter.ToUInt32(descriptors, offset + 16);
            if (descriptors.Skip(offset).Take(20).All(value => value == 0)) return result;
            // A bound IAT without an original lookup table cannot identify its symbols.
            if (lookup == 0 || destination == 0 || Name(name) is not { } module) return null;
            var terminated = false;
            for (var index = 0; index < 65536; index++)
            {
                var displacement = (ulong)(index * PointerSizeBytes);
                if (lookup + displacement > uint.MaxValue || destination + displacement > uint.MaxValue
                    || !TryReadReadOnlyUnrelocatedBytes(peImageBase + lookup + displacement, PointerSizeBytes, out var bytes)) return null;
                var token = is32Bit ? BitConverter.ToUInt32(bytes, 0) : BitConverter.ToUInt64(bytes, 0);
                if (token == 0) { terminated = true; break; }
                var slot = peImageBase + destination + displacement;
                if (!TryMapVirtualAddressToRaw(slot, out var first) || !TryMapVirtualAddressToRaw(slot + (uint)PointerSizeBytes - 1, out var last)
                    || last - first != PointerSizeBytes - 1 || !slots.Add(slot)) return null;
                if ((token & (is32Bit ? 1UL << 31 : 1UL << 63)) != 0) continue;
                if (token > uint.MaxValue - 2 || Name((uint)token + 2) is not { } symbol || result.ContainsKey(slot)) return null;
                result.Add(slot, (module, symbol));
            }
            if (!terminated) return null;
        }
        return null;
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

    /// <summary>
    /// Whether a byte starts as writable zero-filled image storage and is not
    /// a loader relocation, import, TLS index or security-cookie destination.
    /// This does not prove that application code never subsequently writes it.
    /// </summary>
    public bool IsUnwrittenWritableZeroFilledByte(ulong address)
    {
        if (address < peImageBase || address - peImageBase > uint.MaxValue) return false;
        var rva = address - peImageBase;
        var section = peSectionHeaders.FirstOrDefault(s => rva >= s.VirtualAddress && rva - s.VirtualAddress < s.VirtualSize);
        if (section == null || (section.Characteristics & 0xc0000000) != 0xc0000000
            || (section.Characteristics & 0x20000000) != 0
            || rva - section.VirtualAddress < section.SizeOfRawData) return false;
        var writes = loaderWrites.Value;
        return writes != null && !OverlapsLoaderWrite(writes, address, 1);
    }

    /// <summary>Initial writable image bytes untouched by modeled loader writes.</summary>
    public bool TryReadUnrelocatedWritableImageBytes(ulong address, int length, out byte[] bytes)
    {
        bytes = Array.Empty<byte>();
        if (length <= 0 || address > ulong.MaxValue - (ulong)length || address < peImageBase
            || loaderWrites.Value is not { } writes || OverlapsLoaderWrite(writes, address, length)) return false;
        return TryReadInitialWritableImageBytes(address, length, out bytes);
    }

    /// <summary>
    /// Initial readable, writable, non-executable image storage. Relocations
    /// and runtime writes may change its contents; this proves only the span.
    /// </summary>
    public bool TryReadInitialWritableImageBytes(ulong address, int length, out byte[] bytes)
    {
        bytes = Array.Empty<byte>();
        if (length <= 0 || address > ulong.MaxValue - (ulong)length || address < peImageBase) return false;
        var rva = address - peImageBase;
        var section = peSectionHeaders.FirstOrDefault(section => rva >= section.VirtualAddress && rva - section.VirtualAddress < section.VirtualSize
            && (ulong)length <= section.VirtualSize - (rva - section.VirtualAddress));
        return section != null && (section.Characteristics & 0xc0000000) == 0xc0000000
            && (section.Characteristics & 0x20000000) == 0 && TryReadInitialImageBytes(address, length, out bytes);
    }

    private static bool OverlapsLoaderWrite(IReadOnlyList<(ulong Start, ulong End)> writes, ulong address, int length)
    {
        // The ranges are sorted and disjoint. Only the preceding range and the
        // first following range can overlap this access.
        var low = 0; var high = writes.Count;
        while (low < high)
        {
            var middle = low + (high - low) / 2;
            if (writes[middle].Start <= address) low = middle + 1;
            else high = middle;
        }
        return low > 0 && writes[low - 1].End > address
            || low < writes.Count && writes[low].Start < address + (ulong)length;
    }

    private IReadOnlyList<(ulong Start, ulong End)>? GetLoaderWriteRanges()
    {
        var directories = peOptionalHeader64?.DataDirectory ?? peOptionalHeader32?.DataDirectory ?? Array.Empty<DataDirectory>();
        var ranges = new List<(ulong Start, ulong End)>();
        DataDirectory? Directory(int index) => index < directories.Length ? directories[index] : null;
        bool Add(ulong start, ulong length)
        {
            if (length == 0) return true;
            if (start > ulong.MaxValue - length) return false;
            ranges.Add((start, start + length));
            return true;
        }
        bool Bytes(ulong address, int length, out byte[] bytes)
        {
            bytes = Array.Empty<byte>();
            return length > 0 && TryMapVirtualAddressToRaw(address, out var first)
                && address <= ulong.MaxValue - (ulong)length && TryMapVirtualAddressToRaw(address + (ulong)length - 1, out var last)
                && last - first == length - 1 && TryReadInitialImageBytes(address, length, out bytes);
        }
        ulong Pointer(byte[] bytes, int offset) => is32Bit ? BitConverter.ToUInt32(bytes, offset) : BitConverter.ToUInt64(bytes, offset);
        bool Present(DataDirectory? directory) => directory != null && (directory.VirtualAddress != 0 || directory.Size != 0);

        // Delayed imports require another protocol proof.
        if (Present(Directory(13))) return null;
        var iat = Directory(12);
        if (Present(iat) && (iat!.VirtualAddress == 0 || iat.Size == 0 || !Add(peImageBase + iat.VirtualAddress, iat.Size))) return null;
        var imports = Directory(1);
        if (Present(imports))
        {
            if (imports!.VirtualAddress == 0 || imports.Size < 20 || imports.Size > int.MaxValue
                || !Bytes(peImageBase + imports.VirtualAddress, (int)imports.Size, out var descriptors)) return null;
            var terminated = false;
            for (var offset = 0; offset <= descriptors.Length - 20; offset += 20)
            {
                var original = BitConverter.ToUInt32(descriptors, offset);
                var name = BitConverter.ToUInt32(descriptors, offset + 12);
                var destination = BitConverter.ToUInt32(descriptors, offset + 16);
                if (original == 0 && name == 0 && destination == 0) { terminated = true; break; }
                if (destination == 0 || name == 0) return null;
                var thunk = peImageBase + (original != 0 ? original : destination);
                var count = 0;
                while (true)
                {
                    if (count >= 65536 || !Bytes(thunk + (ulong)(count * PointerSizeBytes), PointerSizeBytes, out var entry)) return null;
                    if (Pointer(entry, 0) == 0) break;
                    count++;
                }
                if (!Add(peImageBase + destination, (ulong)(count * PointerSizeBytes))) return null;
            }
            if (!terminated) return null;
        }
        var tls = Directory(9);
        if (Present(tls))
        {
            var length = is32Bit ? 24 : 40;
            if (tls!.VirtualAddress == 0 || tls.Size < length || !Bytes(peImageBase + tls.VirtualAddress, length, out var data)
                || !Add(Pointer(data, is32Bit ? 8 : 16), 4)) return null;
        }
        var config = Directory(10);
        if (Present(config))
        {
            if (config!.VirtualAddress == 0 || config.Size < 4 || config.Size > (is32Bit ? 192 : 320)
                || !Bytes(peImageBase + config.VirtualAddress, (int)config.Size, out var data)) return null;
            var size = BitConverter.ToUInt32(data, 0);
            if (size < 4 || size > data.Length) return null;
            ulong ConfigPointer(int offset) => offset + PointerSizeBytes <= size ? Pointer(data, offset) : 0;
            uint ConfigWord(int offset) => offset + 4 <= size ? BitConverter.ToUInt32(data, offset) : 0;
            ushort ConfigShort(int offset) => offset + 2 <= size ? BitConverter.ToUInt16(data, offset) : (ushort)0;
            // Dynamic relocation, hybrid metadata, hotpatch and enclave
            // protocols can describe additional writes that are not modeled.
            if (ConfigPointer(is32Bit ? 120 : 192) != 0 || ConfigPointer(is32Bit ? 124 : 200) != 0
                || ConfigPointer(is32Bit ? 56 : 80) != 0 || ConfigPointer(is32Bit ? 32 : 40) != 0
                || ConfigWord(is32Bit ? 136 : 224) != 0 || ConfigShort(is32Bit ? 140 : 228) != 0
                || ConfigWord(is32Bit ? 148 : 240) != 0 || ConfigPointer(is32Bit ? 156 : 248) != 0) return null;
            var destinations = is32Bit ? new[] { 60, 72, 76, 132, 144, 172, 176, 180, 184, 188 }
                : new[] { 88, 112, 120, 216, 232, 280, 288, 296, 304, 312 };
            foreach (var destination in destinations)
                if (!Add(ConfigPointer(destination), (ulong)PointerSizeBytes)) return null;
        }
        var relocation = Directory(5);
        if (Present(relocation))
        {
            if (relocation!.VirtualAddress == 0 || relocation.Size > int.MaxValue
                || !Bytes(peImageBase + relocation.VirtualAddress, (int)relocation.Size, out var data)) return null;
            for (var offset = 0; offset < data.Length;)
            {
                if (offset > data.Length - 8) return null;
                var page = BitConverter.ToUInt32(data, offset);
                var size = BitConverter.ToUInt32(data, offset + 4);
                if ((page & 0xfff) != 0 || size < 8 || (size & 1) != 0 || size > data.Length - offset) return null;
                for (var entry = offset + 8; entry < offset + size; entry += 2)
                {
                    var fixup = BitConverter.ToUInt16(data, entry);
                    var kind = fixup >> 12;
                    var width = kind switch { 0 => 0, 1 or 2 or 4 => 2, 3 => 4, 10 => 8, _ => -1 };
                    if (width < 0 || !Add(peImageBase + page + (ulong)(fixup & 0xfff), (ulong)width)) return null;
                    // HIGHADJ consumes a second word containing an addend,
                    // rather than another relocation entry.
                    if (kind == 4)
                    {
                        entry += 2;
                        if (entry >= offset + size) return null;
                    }
                }
                offset += (int)size;
            }
        }
        var merged = new List<(ulong Start, ulong End)>();
        foreach (var range in ranges.OrderBy(range => range.Start))
        {
            if (merged.Count == 0 || range.Start > merged[^1].End) merged.Add(range);
            else if (range.End > merged[^1].End) merged[^1] = (merged[^1].Start, range.End);
        }
        return merged;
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

    /// <summary>Reads immutable file bytes whose bits are not changed by the PE loader.</summary>
    public bool TryReadReadOnlyUnrelocatedBytes(ulong address, int length, out byte[] bytes)
    {
        bytes = Array.Empty<byte>();
        if (length <= 0 || address > ulong.MaxValue - (ulong)length || !TryReadReadOnlyBytes(address, length, out var initial)
            || loaderWrites.Value is not { } writes || OverlapsLoaderWrite(writes, address, length)) return false;
        bytes = initial;
        return true;
    }

    /// <summary>Immutable executable bytes whose instruction encodings are unchanged by the loader.</summary>
    public bool TryReadReadOnlyExecutableBytes(ulong address, int length, out byte[] bytes)
    {
        bytes = Array.Empty<byte>();
        if (length <= 0 || address < peImageBase) return false;
        var rva = address - peImageBase;
        var section = peSectionHeaders.FirstOrDefault(section => rva >= section.VirtualAddress
            && rva - section.VirtualAddress < section.SizeOfRawData
            && (ulong)length <= section.SizeOfRawData - (rva - section.VirtualAddress));
        return section != null && (section.Characteristics & 0x20000000) != 0
            && TryReadReadOnlyUnrelocatedBytes(address, length, out bytes);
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
