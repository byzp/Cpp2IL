using System.Runtime.CompilerServices;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Il2CppMemoryCallbacks contains seven C function pointers, with respectively
// 1, 2, 1, 1, 2, 2 and 3 integer arguments. Derive their storage from the whole
// exported setter; neither initial pointer values nor a call's shape identify it.
internal sealed class X86MemoryCallbackInputs
{
    private static readonly ConditionalWeakTable<PE, X86MemoryCallbackInputs> Cache = new();
    private readonly ulong? table;

    private X86MemoryCallbackInputs(PE pe) => table = FindTable(pe);
    internal static X86MemoryCallbackInputs ForBinary(PE pe) => Cache.GetValue(pe, binary => new(binary));

    internal bool DoesNotRead(Instruction instruction, Register register)
    {
        if (table is not { } start || instruction.Mnemonic is not (Mnemonic.Call or Mnemonic.Jmp)
            || instruction.OpCount != 1 || instruction.Op0Kind != OpKind.Memory || !instruction.IsIPRelativeMemoryOperand
            || instruction.MemoryIndex != Register.None || instruction.MemorySize.GetSize() != 8
            || instruction.SegmentPrefix != Register.None || instruction.HasLockPrefix) return false;
        var address = instruction.IPRelativeMemoryAddress;
        if (address < start || address - start >= 56 || (address - start) % 8 != 0) return false;
        var arguments = ((address - start) / 8) switch { 0 or 2 or 3 => 1, 6 => 3, _ => 2 };
        // Preserve the real allocation/free call, its return and any reads of
        // the incoming register after it. An omitted formal is not a clobber.
        return register switch { Register.RDX => arguments < 2, Register.R8 => arguments < 3, Register.R9 => true, _ => false };
    }

    internal static ulong? FindTable(PE pe)
    {
        if (pe.is32Bit) return null;
        var address = pe.GetVirtualAddressOfExportedFunctionByName("il2cpp_set_memory_callbacks");
        if (address == 0) return null;
        var remaining = 32;
        Instruction? Next()
        {
            while (remaining-- > 0)
            {
                if (!pe.TryReadReadOnlyBytes(address, 15, out var bytes)) return null;
                var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || instruction.NextIP <= address || instruction.SegmentPrefix != Register.None
                    || instruction.HasLockPrefix || !pe.IsExceptionHandlerFree(address)
                    || !pe.TryReadReadOnlyExecutableBytes(address, instruction.Length, out _)) return null;
                address = instruction.NextIP;
                if (instruction.Mnemonic != Mnemonic.Nop) return instruction;
            }
            return null;
        }
        var first = Next();
        // Permit one complete immutable export thunk, before any copied bytes.
        if (first is { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 } thunk)
        { address = thunk.NearBranchTarget; first = Next(); }
        ulong? table = null;
        for (var offset = 0; offset < 56; offset += 16)
        {
            var mnemonic = offset == 48 ? Mnemonic.Movsd : Mnemonic.Movups;
            var width = offset == 48 ? 8 : 16;
            if ((offset == 0 ? first : Next()) is not { } load || load.Mnemonic != mnemonic || load.OpCount != 2
                || load.Op0Kind != OpKind.Register || load.Op0Register is < Register.XMM0 or > Register.XMM5
                || load.Op1Kind != OpKind.Memory || load.MemoryBase != Register.RCX || load.MemoryIndex != Register.None
                || load.MemoryDisplacement64 != (ulong)offset || load.MemorySize.GetSize() != width
                || Next() is not { } store || store.Mnemonic != mnemonic || store.OpCount != 2
                || store.Op0Kind != OpKind.Memory || !store.IsIPRelativeMemoryOperand || store.MemoryIndex != Register.None
                || store.MemorySize.GetSize() != width || store.Op1Kind != OpKind.Register || store.Op1Register != load.Op0Register) return null;
            var destination = store.IPRelativeMemoryAddress;
            if (table == null)
            {
                if ((destination & 7) != 0 || !pe.TryReadInitialWritableImageBytes(destination, 56, out _)) return null;
                table = destination;
            }
            if (destination != table.Value + (ulong)offset) return null;
        }
        return Next() is { Code: Code.Retnq } ? table : null;
    }
}
