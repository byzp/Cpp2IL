using System;
using System.Collections.Generic;
using System.Linq;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// A framed clone may reserve an unused MethodInfo home and move independent
// dword temporaries between caller-provided Win64 shadow slots.
internal static class X86FrameCloneProof
{
    private sealed record StackAccess(long Offset, int Width, bool Read, bool Write, bool Address);
    internal sealed record Result(IReadOnlyDictionary<long, long> Homes, long MetadataHome);

    internal static Result? Match(IReadOnlyList<Instruction> clone, IReadOnlyList<Instruction> canonical)
    {
        if (canonical.Count < 8 || canonical.Count > 512 || clone.Count != canonical.Count + 1
            || !HomeStore(canonical[0], Register.RBX, 8) || !HomeStore(clone[0], Register.RBX, 8)
            || !HomeStore(clone[1], Register.RDX, 16)) return null;
        var reduced = clone.Take(1).Concat(clone.Skip(2)).ToArray();
        var left = Trace(reduced); var right = Trace(canonical);
        if (left == null || right == null) return null;
        var homes = new Dictionary<long, long>(); var reverse = new Dictionary<long, long>();
        for (var index = 0; index < canonical.Count; index++)
        {
            var a = reduced[index]; var b = canonical[index];
            if (a.Code != b.Code || a.OpCount != b.OpCount || !Prefixes(a, b)) return null;
            for (var operand = 0; operand < a.OpCount; operand++)
            {
                var kind = a.GetOpKind(operand);
                if (kind != b.GetOpKind(operand)) return null;
                if (kind == OpKind.Register)
                {
                    if (a.GetOpRegister(operand) != b.GetOpRegister(operand)) return null;
                }
                else if (kind == OpKind.NearBranch64)
                {
                    if (a.FlowControl != FlowControl.Call || a.NearBranchTarget != b.NearBranchTarget) return null;
                }
                else if (kind == OpKind.Memory)
                {
                    if (a.MemoryBase != b.MemoryBase || a.MemoryIndex != b.MemoryIndex || a.MemoryIndexScale != b.MemoryIndexScale
                        || a.MemorySize != b.MemorySize || a.IsIPRelativeMemoryOperand != b.IsIPRelativeMemoryOperand) return null;
                    if (a.IsIPRelativeMemoryOperand)
                    {
                        if (a.IPRelativeMemoryAddress != b.IPRelativeMemoryAddress) return null;
                    }
                    else if (left[index] is { } moved && right[index] is { } original)
                    {
                        if (moved.Offset == original.Offset) continue;
                        if (moved.Width != 4 || original.Width != 4 || moved.Address || original.Address
                            || moved.Offset is < 8 or > 36 || original.Offset is < 8 or > 36
                            || (moved.Offset & 3) != 0 || (original.Offset & 3) != 0) return null;
                        if (homes.TryGetValue(original.Offset, out var prior) && prior != moved.Offset
                            || reverse.TryGetValue(moved.Offset, out var priorOriginal) && priorOriginal != original.Offset) return null;
                        homes[original.Offset] = moved.Offset; reverse[moved.Offset] = original.Offset;
                    }
                    else if (left[index] != null || right[index] != null || a.MemoryDisplacement64 != b.MemoryDisplacement64)
                        return null;
                }
                else if (kind is >= OpKind.Immediate8 and <= OpKind.Immediate32to64)
                {
                    if (a.GetImmediate(operand) != b.GetImmediate(operand)) return null;
                }
                else return null;
            }
        }
        if (homes.Count == 0 || homes.Count > 8) return null;
        var definedOriginal = new HashSet<long>(); var definedClone = new HashSet<long>();
        var metadataBytes = new bool[8];
        for (var index = 0; index < canonical.Count; index++)
        {
            var a = left[index]; var b = right[index];
            if (a == null || b == null) continue;
            var touchesOriginal = homes.Keys.Any(slot => Overlaps(b.Offset, b.Width, slot, 4));
            var touchesClone = reverse.Keys.Any(slot => Overlaps(a.Offset, a.Width, slot, 4));
            if (touchesOriginal || touchesClone)
            {
                if (a.Width != 4 || b.Width != 4 || a.Address || b.Address
                    || !homes.TryGetValue(b.Offset, out var target) || target != a.Offset
                    || b.Read && !definedOriginal.Contains(b.Offset) || a.Read && !definedClone.Contains(a.Offset)) return null;
                if (b.Write) definedOriginal.Add(b.Offset);
                if (a.Write) definedClone.Add(a.Offset);
            }
            if (Overlaps(a.Offset, a.Width, 16, 8))
            {
                if (a.Address) return null;
                for (var offset = Math.Max(a.Offset, 16); offset < Math.Min(a.Offset + a.Width, 24); offset++)
                {
                    if (a.Read && !metadataBytes[(int)(offset - 16)]) return null;
                    if (a.Write) metadataBytes[(int)(offset - 16)] = true;
                }
            }
        }
        return new Result(homes, 16);
    }

    private static bool Overlaps(long offset, int width, long other, int otherWidth)
        => offset < other + otherWidth && other < offset + width;

    private static bool HomeStore(Instruction instruction, Register source, long offset)
        => instruction.Code == Code.Mov_rm64_r64 && instruction.Op0Kind == OpKind.Memory && instruction.Op1Register == source
            && instruction.MemoryBase == Register.RSP && instruction.MemoryIndex == Register.None
            && unchecked((long)instruction.MemoryDisplacement64) == offset
            && !instruction.HasLockPrefix && !instruction.HasRepPrefix && !instruction.HasRepnePrefix && instruction.SegmentPrefix == Register.None;

    private static bool Prefixes(Instruction a, Instruction b)
        => !a.IsInvalid && !b.IsInvalid && !a.HasLockPrefix && !b.HasLockPrefix
            && !a.HasRepPrefix && !b.HasRepPrefix && !a.HasRepnePrefix && !b.HasRepnePrefix
            && a.SegmentPrefix == Register.None && b.SegmentPrefix == Register.None;

    internal static bool StackAliasEscapes(Instruction instruction, IReadOnlyDictionary<Register, long> aliases, long? assigned)
    {
        if (instruction.MemoryIndex != Register.None && aliases.ContainsKey(instruction.MemoryIndex.GetFullRegister())) return true;
        for (var operand = 0; operand < instruction.OpCount; operand++)
        {
            if (instruction.GetOpKind(operand) != OpKind.Register
                || !aliases.ContainsKey(instruction.GetOpRegister(operand).GetFullRegister())) continue;
            if (operand == 0 && instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Lea) continue;
            if (operand == 0 && instruction.Mnemonic == Mnemonic.Pop && instruction.Op0Register != Register.RSP) continue;
            if (instruction.Op0Register == Register.RSP && instruction.Mnemonic is Mnemonic.Add or Mnemonic.Sub) continue;
            if (operand == 1 && instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register && assigned != null) continue;
            return true;
        }
        return instruction.FlowControl == FlowControl.Return && aliases.ContainsKey(Register.RAX);
    }

    internal static bool HasUnsupportedStackWrite(Instruction instruction, InstructionInfoFactory info)
        => info.GetInfo(instruction).GetUsedRegisters().Any(register => register.Register.GetFullRegister() == Register.RSP
                && register.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
            && instruction.FlowControl is not (FlowControl.Call or FlowControl.Return)
            && !(instruction.Mnemonic is Mnemonic.Push or Mnemonic.Pop && instruction.Op0Kind == OpKind.Register && instruction.Op0Register != Register.RSP)
            && !(instruction.Op0Kind == OpKind.Register && instruction.Op0Register == Register.RSP);

    private static StackAccess?[]? Trace(IReadOnlyList<Instruction> body)
    {
        if (body[^1].Code != Code.Retnq) return null;
        var result = new StackAccess?[body.Count]; var aliases = new Dictionary<Register, long>();
        long stack = 0; var info = new InstructionInfoFactory();
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.FlowControl is not (FlowControl.Next or FlowControl.Call or FlowControl.Return)
                || instruction.FlowControl == FlowControl.Return && index != body.Count - 1
                || HasUnsupportedStackWrite(instruction, info)
                || instruction.FlowControl == FlowControl.Call && (instruction.Op0Kind != OpKind.NearBranch64 || stack > -32 || (stack & 15) != 8)) return null;
            aliases[Register.RSP] = stack;
            if (instruction.Op0Kind == OpKind.Memory || instruction.Op1Kind == OpKind.Memory)
            {
                if (aliases.TryGetValue(instruction.MemoryBase, out var start))
                {
                    if (instruction.MemoryIndex != Register.None) return null;
                    var offset = start + unchecked((long)instruction.MemoryDisplacement64);
                    var width = instruction.MemorySize.GetSize();
                    var address = instruction.Mnemonic == Mnemonic.Lea;
                    if (address && offset >= 8) return null;
                    var accesses = info.GetInfo(instruction).GetUsedMemory().ToArray();
                    var read = accesses.Any(memory => memory.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite);
                    var write = accesses.Any(memory => memory.Access is OpAccess.Write or OpAccess.ReadWrite);
                    if (width <= 0 && !address || offset is < -16384 or > 16384) return null;
                    result[index] = new StackAccess(offset, address ? 1 : width, read, write, address);
                }
            }
            long? assigned = null;
            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 8
                && instruction.Op1Kind == OpKind.Register && aliases.TryGetValue(instruction.Op1Register, out var copied)) assigned = copied;
            if (instruction.Mnemonic == Mnemonic.Lea && result[index] is { Offset: var addressed }) assigned = addressed;
            if (StackAliasEscapes(instruction, aliases, assigned)) return null;
            var changesStack = instruction.Op0Register == Register.RSP && instruction.Op0Kind == OpKind.Register;
            if (instruction.Mnemonic == Mnemonic.Push && instruction.Op0Kind == OpKind.Register) stack -= 8;
            else if (instruction.Mnemonic == Mnemonic.Pop && instruction.Op0Kind == OpKind.Register) stack += 8;
            else if (changesStack && instruction.Mnemonic is Mnemonic.Add or Mnemonic.Sub && instruction.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64)
            {
                var amount = unchecked((long)instruction.GetImmediate(1));
                if (amount < 0 || amount > 4096) return null;
                stack += instruction.Mnemonic == Mnemonic.Add ? amount : -amount;
            }
            else if (changesStack && assigned != null) stack = assigned.Value;
            else if (changesStack) return null;
            foreach (var register in info.GetInfo(instruction).GetUsedRegisters())
                if (register.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    aliases.Remove(register.Register.GetFullRegister());
            if (assigned != null && instruction.Op0Kind == OpKind.Register) aliases[instruction.Op0Register] = assigned.Value;
            if (stack is > 0 or < -16384) return null;
            if (instruction.FlowControl == FlowControl.Call)
                foreach (var register in new[] { Register.RAX, Register.RCX, Register.RDX, Register.R8, Register.R9, Register.R10, Register.R11 }) aliases.Remove(register);
        }
        return stack == 0 ? result : null;
    }
}
