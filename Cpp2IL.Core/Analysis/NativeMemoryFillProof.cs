using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Recognizes the complete MSVC AMD64 byte-fill implementation, including its
// REP alternative and every small-count table entry. Addresses of performance
// flags, the image base and the table vary; their effects are checked separately.
internal static class NativeMemoryFillProof
{
    private static readonly ConditionalWeakTable<PE, Dictionary<ulong, bool>> Cache = new();
    private const string MainHex =
        "4C8BD90FB6D249B901010101010101014C0FAFCA4983F8100F86F200000066490F6EC1660F60C04981F8800000007710E96B0000006666660F1F840000000000" +
        "F605000000000275970F11014C03C14883C1104883E1F04C2BC14D8BC849C1E907743D4C3B0D000000000F87600000000F29010F2941104881C180000000" +
        "0F2941A00F2941B049FFC90F2941C00F2941D00F2941E0660F2941F075D44983E07F4D8BC849C1E90474130F1F80000000000F11014883C11049FFC975F4" +
        "4983E00F7406420F114401F0498BC3C30F1F40000F2B010F2B41104881C1800000000F2B41A00F2B41B049FFC90F2B41C00F2B41D00F2B41E00F2B41F0" +
        "75D50FAEF84983E07FEB9C666666660F1F840000000000498BD14C8D0D00000000438B8481000000004C03C84903C8498BC341FFE1";
    private static readonly byte[] Pattern = Hex(MainHex);
    private static readonly byte[] RepPattern = Hex("578BC2488BF9498BC8F3AA498BC35FC3");
    private static readonly int[] VariableDwords = [0x42, 0x66, 0x116, 0x11e];

    internal static byte[] MainTemplate() => (byte[])Pattern.Clone();
    internal static byte[] RepTemplate() => (byte[])RepPattern.Clone();

    internal static bool TryProve(PE pe, ulong address)
    {
        var cache = Cache.GetValue(pe, _ => new Dictionary<ulong, bool>());
        lock (cache)
        {
            if (!cache.TryGetValue(address, out var result)) cache[address] = result = Prove(pe, address);
            return result;
        }
    }

    private static bool Prove(PE pe, ulong address)
    {
        if (pe.is32Bit || address < 32 || address > ulong.MaxValue - 0x190
            || !pe.TryReadReadOnlyExecutableBytes(address, 8, out var prefix) || !prefix.SequenceEqual(Pattern.Take(8))
            || !pe.TryReadReadOnlyExecutableBytes(address, Pattern.Length, out var main)
            || !pe.TryReadReadOnlyExecutableBytes(address - 32, RepPattern.Length, out var rep) || !rep.SequenceEqual(RepPattern))
            return false;
        for (var index = 0; index < main.Length; index++)
            if (!VariableDwords.Any(start => index >= start && index < start + 4) && main[index] != Pattern[index]) return false;
        foreach (var region in new[] { (address, main), (address - 32, rep) })
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(region.Item2)); decoder.IP = region.Item1;
            while (decoder.IP < region.Item1 + (ulong)region.Item2.Length)
            {
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return false;
            }
        }
        var imageBase = address - pe.GetRva(address);
        if (Decode(main, address, 0x113).IPRelativeMemoryAddress != imageBase) return false;
        // These globals select ordinary SIMD, non-temporal SIMD or REP stores.
        // All three validated paths fill the same interval with the same byte.
        if (!pe.TryReadInitialImageBytes(Decode(main, address, 0x40).IPRelativeMemoryAddress, 1, out _)
            || !pe.TryReadInitialImageBytes(Decode(main, address, 0x63).IPRelativeMemoryAddress, 8, out _)) return false;
        var tableRva = BitConverter.ToInt32(main, 0x11e);
        if (tableRva < 0 || imageBase > ulong.MaxValue - (uint)tableRva
            || !pe.TryReadReadOnlyUnrelocatedBytes(imageBase + (uint)tableRva, 17 * 4, out var table)) return false;
        for (var length = 0; length <= 16; length++)
        {
            var rva = BitConverter.ToUInt32(table, length * 4);
            if (imageBase > ulong.MaxValue - rva || !ProveSmall(pe, imageBase + rva, address, length)) return false;
        }
        return true;
    }

    private static bool ProveSmall(PE pe, ulong target, ulong entry, int length)
    {
        if (target < entry || target >= entry + 0x190 || !pe.TryReadReadOnlyExecutableBytes(target, 64, out var bytes)) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = target;
        var covered = new bool[length];
        for (var step = 0; step < 16 && decoder.IP < target + (ulong)bytes.Length; step++)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return false;
            if (instruction.Mnemonic == Mnemonic.Ret && instruction.OpCount == 0) return covered.All(value => value);
            if (instruction.Mnemonic == Mnemonic.Nop) continue;
            if (instruction.Mnemonic != Mnemonic.Mov || instruction.Op0Kind != OpKind.Memory || instruction.Op1Kind != OpKind.Register
                || instruction.MemoryIndex != Register.None || instruction.HasLockPrefix || instruction.SegmentPrefix != Register.None)
                return false;
            var width = instruction.GetOpRegister(1) switch { Register.DL => 1, Register.DX => 2, Register.EDX => 4, Register.RDX => 8, _ => 0 };
            if (width == 0 || instruction.MemorySize.GetSize() != width) return false;
            var first = unchecked((long)instruction.MemoryDisplacement64);
            if (instruction.MemoryBase == Register.RCX) first += length;
            else if (instruction.MemoryBase != Register.RAX) return false;
            if (first < 0 || first + width > length) return false;
            for (var index = (int)first; index < first + width; index++) covered[index] = true;
        }
        return false;
    }

    private static Instruction Decode(byte[] bytes, ulong address, int offset)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes.Skip(offset).ToArray())); decoder.IP = address + (uint)offset;
        return decoder.Decode();
    }

    private static byte[] Hex(string value) => Enumerable.Range(0, value.Length / 2).Select(index => Convert.ToByte(value.Substring(index * 2, 2), 16)).ToArray();
}
