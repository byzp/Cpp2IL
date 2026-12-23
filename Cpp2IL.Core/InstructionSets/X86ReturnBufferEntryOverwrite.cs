using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Proves that a native x64 callee unconditionally writes every byte [0, size)
// of its hidden return buffer along every entry path before reading any
// unwritten buffer byte, passing/storing the buffer pointer, or performing
// any indirect control transfer. The caller must still independently prove
// that the buffer does not alias any other argument or escaped memory.
internal static class X86ReturnBufferEntryOverwrite
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<(ulong Address, Register Buffer, int Size), bool>> Cache = new();

    internal static bool OverwritesAllBytes(MethodAnalysisContext method, Register buffer, int size)
    {
        if (size is <= 0 or > 4096 || method.UnderlyingPointer == 0
            || method.AppContext.Binary is not PE { is32Bit: false } pe
            || method.AppContext.InstructionSet is not X86InstructionSet)
            return false;
        var table = Cache.GetValue(method.AppContext, _ => new());
        return table.GetOrAdd((method.UnderlyingPointer, buffer, size), key =>
        {
            if (!pe.TryMapVirtualAddressToRaw(key.Address, out var rawOffset) || rawOffset < 0)
                return false;
            var raw = pe.GetRawBinaryContent();
            if (rawOffset >= raw.Length) return false;
            var maxBytes = Math.Min(512, raw.Length - (int)rawOffset);
            var slice = raw.Slice((int)rawOffset, maxBytes).ToArray();
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(slice));
            decoder.IP = key.Address;
            var body = new List<Instruction>();
            while (body.Count < 120 && decoder.IP < key.Address + (ulong)slice.Length)
            {
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _))
                    break;
                body.Add(instruction);
                if (instruction.Mnemonic == Mnemonic.Int3) break;
            }
            return OverwritesAllBytes(body, key.Buffer, key.Size, pe.IsExceptionHandlerFree);
        });
    }

    internal static bool OverwritesAllBytes(IReadOnlyList<Instruction> body, Register buffer, int size,
        Func<ulong, bool>? isExceptionHandlerFree = null)
    {
        if (body.Count == 0 || size is <= 0 or > 4096 || buffer.GetSize() != 8)
            return false;
        var byAddress = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++)
            byAddress[body[i].IP] = i;

        var factory = new InstructionInfoFactory();
        var pending = new Stack<(int Index, HashSet<Register> Aliases, HashSet<int> Written, HashSet<int> Visited)>();
        pending.Push((0, [buffer], [], []));
        var pathVisits = 0;

        while (pending.Count > 0)
        {
            var (index, aliases, written, visited) = pending.Pop();
            if (++pathVisits > 256) return false;

            while (true)
            {
                if (written.Count == size) break;
                if (index < 0 || index >= body.Count || !visited.Add(index)) return false;

                var instruction = body[index];
                if (instruction.IsInvalid
                    || instruction.HasLockPrefix && instruction.Mnemonic != Mnemonic.Or
                    || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix
                    || instruction.HasRepPrefix || instruction.HasRepnePrefix
                    || instruction.SegmentPrefix is Register.FS or Register.GS)
                    return false;
                if (isExceptionHandlerFree != null && !isExceptionHandlerFree(instruction.IP))
                    return false;

                var info = factory.GetInfo(instruction);

                // Check all memory accesses. Buffer accesses must be exact within [0, size).
                // Stores through an alias register mark bytes written; any read of an unwritten
                // buffer byte rejects immediately.
                var isPlainStore = instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movaps
                    or Mnemonic.Movdqu or Mnemonic.Movdqa or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movq or Mnemonic.Movd;
                var wroteBufferViaMemory = false;
                foreach (var memory in info.GetUsedMemory())
                {
                    if (memory.Access is OpAccess.None or OpAccess.NoMemAccess) continue;
                    var baseReg = memory.Base.GetFullRegister();
                    if (aliases.Contains(baseReg))
                    {
                        if (memory.Index != Register.None) return false;
                        var width = memory.MemorySize.GetSize();
                        var disp = unchecked((long)memory.Displacement);
                        if (width <= 0 || disp < 0 || disp + width > size) return false;
                        if (memory.Access == OpAccess.Write && isPlainStore && instruction.Op0Kind == OpKind.Memory)
                        {
                            // Reject storing an alias pointer into the buffer before all bytes are written
                            // (that would be an alias escape if anything later reads the buffer).
                            if (instruction.Op1Kind == OpKind.Register && aliases.Contains(instruction.Op1Register.GetFullRegister()))
                                return false;
                            for (var offset = 0; offset < width; offset++)
                                written.Add((int)disp + offset);
                            wroteBufferViaMemory = true;
                        }
                        else
                        {
                            for (var offset = 0; offset < width; offset++)
                                if (!written.Contains((int)disp + offset))
                                    return false;
                        }
                    }
                    else if (memory.Index != Register.None && aliases.Contains(memory.Index.GetFullRegister()))
                    {
                        return false;
                    }
                }

                if (written.Count == size) break;

                // Any LEA derived from a buffer alias could escape an interior pointer.
                if (instruction.Mnemonic == Mnemonic.Lea
                    && (aliases.Contains(instruction.MemoryBase.GetFullRegister())
                        || instruction.MemoryIndex != Register.None && aliases.Contains(instruction.MemoryIndex.GetFullRegister())))
                    return false;

                // Storing a buffer alias register to memory (stack or heap) allows it to escape.
                if (instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register
                    && aliases.Contains(instruction.Op1Register.GetFullRegister()))
                    return false;

                // Direct calls are allowed before complete write ONLY if no alias register is in
                // a Windows x64 volatile argument register (RCX/RDX/R8/R9) — because aliases were
                // never stored to memory or LEA'd, the callee cannot obtain the buffer address,
                // and a non-aliased caller buffer cannot be reached through globals/other args.
                // After the call, only Windows x64 nonvolatile registers retain the alias.
                if (instruction.FlowControl == FlowControl.Call)
                {
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    if (aliases.Contains(Register.RCX) || aliases.Contains(Register.RDX)
                        || aliases.Contains(Register.R8) || aliases.Contains(Register.R9))
                        return false;
                    aliases.RemoveWhere(r => !IsWindowsNonvolatile(r));
                    if (aliases.Count == 0) return false;
                    index++;
                    continue;
                }

                if (instruction.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch
                    or FlowControl.Return or FlowControl.Interrupt or FlowControl.Exception)
                    return false;

                // Track register-to-register copies of the buffer alias; reject any other
                // instruction that reads a buffer alias register (e.g. arithmetic/comparison/push).
                Register? copiedTo = null;
                if (instruction.Mnemonic == Mnemonic.Mov
                    && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                    && instruction.Op0Register.GetSize() == 8 && instruction.Op1Register.GetSize() == 8
                    && aliases.Contains(instruction.Op1Register))
                {
                    copiedTo = instruction.Op0Register;
                }
                else if (!wroteBufferViaMemory)
                {
                    foreach (var used in info.GetUsedRegisters())
                    {
                        if (!aliases.Contains(used.Register.GetFullRegister())) continue;
                        if (used.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.CondRead or OpAccess.ReadCondWrite)
                        {
                            // A pure read of an already-written buffer byte was already verified above;
                            // reject any non-memory read of the pointer itself.
                            if (!(isPlainStore && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase.GetFullRegister() == used.Register.GetFullRegister()))
                                return false;
                        }
                    }
                }

                foreach (var used in info.GetUsedRegisters())
                    if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        aliases.Remove(used.Register.GetFullRegister());
                if (copiedTo is { } destination)
                    aliases.Add(destination);
                if (aliases.Count == 0) return false;

                if (instruction.FlowControl == FlowControl.UnconditionalBranch)
                {
                    if (instruction.Op0Kind != OpKind.NearBranch64 || !byAddress.TryGetValue(instruction.NearBranchTarget, out index))
                        return false;
                    continue;
                }
                if (instruction.FlowControl == FlowControl.ConditionalBranch)
                {
                    if (instruction.Op0Kind != OpKind.NearBranch64 || !byAddress.TryGetValue(instruction.NearBranchTarget, out var target))
                        return false;
                    pending.Push((target, new HashSet<Register>(aliases), new HashSet<int>(written), new HashSet<int>(visited)));
                    index++;
                    continue;
                }

                index++;
            }
        }

        return true;
    }

    private static bool IsWindowsNonvolatile(Register register) => register is Register.RBX or Register.RBP
        or Register.RSI or Register.RDI or Register.R12 or Register.R13 or Register.R14 or Register.R15;
}
