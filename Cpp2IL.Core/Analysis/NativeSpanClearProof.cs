using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Prove the complete byte-clear body and every small-count table entry.
// Below 512 it fills the full interval; the larger tail explicitly clears
// the high half of the count before entering the independently proved memset.
internal static class NativeSpanClearProof
{
    private static readonly byte[] Pattern = Hex(
        "4C8BC24C8BC94885D20F84DB010000488D42FF4883F8150F873001000083F8150F8727010000488D15539EF2FA48988B8C82" +
        "6C630D054803CAFFE141C60100C333C066418901C333C06641890141884102C333C0418901C333C041890141884104C333C0" +
        "4189016641894104C333C0418901664189410441884106C333C0498901C333C049890141884108C333C04989016641894108" +
        "C333C049890166418941084188410AC333C049890141894108C333C0498901418941084188410CC333C04989014189410866" +
        "4189410CC333C049890141894108664189410C4188410EC333C049890149894108C333C04989014989410841884110C333C0" +
        "498901498941086641894110C333C049890149894108664189411041884112C333C04989014989410841894110C333C04989" +
        "01498941084189411041884114C333C049890149894108418941106641894114C34981F800020000720D458BC033D2498BC9" +
        "E9CD713DFB418B0933C08BD0F6C1037418F6C101740A4188018D5001A8027509664289040A4883C202418B09FFC9F6C10475" +
        "084289040A4883C2044D8D50F04C2BC2488D4A104A89040A4A89440A08488BD1493BCA76EB41F6C00874084A890409488D51" +
        "0841F6C00474084289040A4883C20441F6C0027409664289040A4883C20241F6C00174044288040AC3");
    private static readonly int[] VariableDwords = [0x29, 0x32, 0x15f];
    private static readonly int[] Leaves = [0x3b, 0x40, 0x47, 0x52, 0x58, 0x62, 0x6d, 0x7c, 0x82, 0x8c, 0x97,
        0xa6, 0xb0, 0xbe, 0xcd, 0xe0, 0xea, 0xf8, 0x107, 0x11a, 0x128, 0x13a];
    private static readonly ConditionalWeakTable<PE, Dictionary<ulong, bool>> Cache = new();

    internal static byte[] Template() => (byte[])Pattern.Clone();
    internal static int[] LeafOffsets() => (int[])Leaves.Clone();

    internal static bool TryProve(MethodAnalysisContext method) => method.IsStatic && method.IsVoid && !method.IsVirtual
        && !method.IsAbstract && method.GenericParameters.Count == 0 && method.Name == "ClearWithoutReferences"
        && method.DeclaringType is { FullName: "System.SpanHelpers", DeclaringAssembly.Name: "mscorlib" } owner
        && !owner.Methods.Any(candidate => candidate.Name == ".cctor")
        && (method.Attributes & MethodAttributes.PinvokeImpl) == 0
        && (method.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask
            | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) == 0
        && method.Parameters is [{ ParameterType: ByRefTypeAnalysisContext { ElementType.FullName: "System.Byte" } },
            { ParameterType.FullName: "System.UInt64" }]
        && method.AppContext.InstructionSet is X86InstructionSet && method.AppContext.Binary is PE { is32Bit: false } pe
        && method.UnderlyingPointer != 0 && TryProve(pe, method.UnderlyingPointer);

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
        if (pe.is32Bit || !pe.TryReadReadOnlyExecutableBytes(address, Pattern.Length, out var bytes)) return false;
        for (var index = 0; index < Pattern.Length; index++)
            if (!VariableDwords.Any(start => index >= start && index < start + 4) && bytes[index] != Pattern[index]) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var instructions = new Dictionary<int, Iced.Intel.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return false;
            instructions.Add(checked((int)(instruction.IP - address)), instruction);
        }
        var image = address - pe.GetRva(address);
        if (instructions[0x26].IPRelativeMemoryAddress != image) return false;
        var tableRva = instructions[0x2f].MemoryDisplacement64;
        if (tableRva > uint.MaxValue || image > ulong.MaxValue - tableRva
            || !pe.TryReadReadOnlyUnrelocatedBytes(image + tableRva, Leaves.Length * 4, out var table)) return false;
        for (var index = 0; index < Leaves.Length; index++)
            if (BitConverter.ToUInt32(table, index * 4) != address - image + (ulong)Leaves[index]) return false;
        // The <512 path reads at most four valid leading bytes to select a
        // contiguous 0..4-byte prefix, then writes the remaining interval.
        // The fixed loops and tails neither skip a byte nor write past count.
        return NativeMemoryFillProof.TryProve(pe, instructions[0x15e].NearBranchTarget);
    }

    private static byte[] Hex(string value) => Enumerable.Range(0, value.Length / 2)
        .Select(index => Convert.ToByte(value.Substring(index * 2, 2), 16)).ToArray();
}

