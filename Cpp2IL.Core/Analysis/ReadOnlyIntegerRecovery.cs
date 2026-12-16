using System;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// An absolute read of immutable, unrelocated image bytes has a fixed integer
// value. Pointer slots and mutable metadata globals need their real protocol.
internal static class ReadOnlyIntegerRecovery
{
    internal static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE pe) return;
        Run(method, pe);
    }

    internal static void Run(MethodAnalysisContext method, PE pe)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand { Base: null, Index: null,
                    Scale: 0, IsFloatingPoint: false, WidthBits: 8 or 16 or 32 or 64 } memory] }
                || destination.Type != null && !IsInteger(destination.Type)
                || !pe.TryReadReadOnlyUnrelocatedBytes(unchecked((ulong)memory.Addend), memory.WidthBits / 8, out var bytes)) continue;
            var value = Value(bytes, memory.SignExtend, memory.ClearUpper32);
            // A not-yet-typed image pointer needs an address representation,
            // even when its fixed-base bits require no loader relocation.
            if (destination.Type == null && (pe.TryMapVirtualAddressToRaw(unchecked((ulong)value), out _)
                || pe.TryReadInitialImageBytes(unchecked((ulong)value), 1, out _))) continue;
            instruction.SetOperand(1, new Immediate(value));
        }
    }

    private static bool IsInteger(TypeAnalysisContext type) => type.FullName is "System.Boolean" or "System.Byte" or "System.SByte"
        or "System.Char" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";

    internal static long Value(byte[] bytes, bool signed, bool clearUpper32)
    {
        // PE x86/x64 is little endian. Get the access width before interpreting
        // sign, then keep a native dword register write's zero-extended bits.
        ulong bits = 0;
        for (var index = 0; index < bytes.Length; index++) bits |= (ulong)bytes[index] << (index * 8);
        long value = bytes.Length switch
        {
            1 => signed ? unchecked((sbyte)bits) : (byte)bits,
            2 => signed ? unchecked((short)bits) : (ushort)bits,
            4 => signed ? unchecked((int)bits) : (uint)bits,
            8 => unchecked((long)bits),
            _ => throw new ArgumentOutOfRangeException(nameof(bytes)),
        };
        return clearUpper32 ? unchecked((uint)value) : value;
    }
}
