using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// LOCK OR of zero on a private stack word leaves its bits unchanged. Only
// its fence remains when no instruction observes that word or its flags.
internal static class X86StackBarrierRecovery
{
    internal static HashSet<int> Find(IReadOnlyList<Instruction> body)
    {
        var result = new HashSet<int>();
        if (!body.Any(IsFence) || !Frame(body, out var size)) return result;
        var byAddress = body.Select((instruction, index) => (instruction.IP, index)).ToDictionary(x => x.IP, x => x.index);
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (!IsFence(instruction) || instruction.MemoryDisplacement64 > (ulong)size
                || (ulong)instruction.MemorySize.GetSize() > (ulong)size - instruction.MemoryDisplacement64) continue;
            var start = instruction.MemoryDisplacement64;
            var end = start + (ulong)instruction.MemorySize.GetSize();
            var observed = body.Where((_, other) => other != index).Any(other => Overlaps(other, start, end));
            if (!observed && FlagsUnobserved(body, index, byAddress)) result.Add(index);
        }
        return result;
    }

    private static bool Overlaps(Instruction instruction, ulong start, ulong end)
    {
        if (instruction.MemoryBase != Register.RSP) return false;
        var width = instruction.MemorySize.GetSize();
        if (instruction.MemoryIndex != Register.None || width == 0) return true;
        var offset = unchecked((long)instruction.MemoryDisplacement64);
        // Avoid unsigned wrapping for accesses that start below RSP and extend
        // into the candidate slot. Negative offsets cannot overflow here.
        return offset < (long)end && (offset >= (long)start || offset + width > (long)start);
    }

    private static bool IsFence(Instruction instruction) => instruction.Mnemonic == Mnemonic.Or && instruction.HasLockPrefix
        && instruction.Op0Kind == OpKind.Memory && instruction.MemoryBase == Register.RSP && instruction.MemoryIndex == Register.None
        && instruction.MemorySize.GetSize() is 4 or 8 && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 0
        && instruction.SegmentPrefix is not (Register.FS or Register.GS);

    private static bool Frame(IReadOnlyList<Instruction> body, out int size)
    {
        size = 0;
        var first = 0;
        while (first < body.Count && body[first].Mnemonic == Mnemonic.Nop) first++;
        if (first == body.Count || body[first].Mnemonic != Mnemonic.Sub || body[first].Op0Kind != OpKind.Register
            || body[first].Op0Register != Register.RSP || !body[first].Op1Kind.IsImmediate()
            || body[first].GetImmediate(1) is 0 or > 4096) return false;
        size = (int)body[first].GetImmediate(1);
        var factory = new InstructionInfoFactory();
        var addresses = new HashSet<ulong>(body.Select(instruction => instruction.IP));
        var returns = new HashSet<ulong>(body.Where(instruction => instruction.Mnemonic == Mnemonic.Ret).Select(instruction => instruction.IP));
        var sawReturn = false;
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS) return false;
            if (instruction.FlowControl is FlowControl.IndirectBranch or FlowControl.Interrupt or FlowControl.Exception) return false;
            if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
                if (instruction.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                    || instruction.NearBranchTarget <= body[first].IP
                    || !addresses.Contains(instruction.NearBranchTarget)
                    || returns.Contains(instruction.NearBranchTarget)) return false;
            if (instruction.Mnemonic == Mnemonic.Ret)
            {
                var previous = index - 1;
                while (previous >= 0 && body[previous].Mnemonic == Mnemonic.Nop) previous--;
                if (previous < 0 || !Restore(body[previous], size)) return false;
                sawReturn = true;
                continue;
            }
            if (index == first) continue;
            if (Restore(instruction, size))
            {
                var next = index + 1;
                while (next < body.Count && body[next].Mnemonic == Mnemonic.Nop) next++;
                if (next == body.Count || body[next].Mnemonic != Mnemonic.Ret) return false;
                continue;
            }
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (instruction.FlowControl == FlowControl.Call && instruction.NearBranchTarget >= body[0].IP
                    && instruction.NearBranchTarget < body[^1].NextIP) return false;
                continue;
            }
            if (instruction.Mnemonic == Mnemonic.Lea && instruction.MemoryBase == Register.RSP) return false;
            foreach (var register in factory.GetInfo(instruction).GetUsedRegisters())
                if (register.Register.GetFullRegister() == Register.RSP
                    && (register.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite
                        || instruction.MemoryBase != Register.RSP || instruction.MemoryIndex != Register.None
                        || Enumerable.Range(0, instruction.OpCount).Any(operand => instruction.GetOpKind(operand) == OpKind.Register
                            && instruction.GetOpRegister(operand).GetFullRegister() == Register.RSP))) return false;
        }
        return sawReturn;
    }

    private static bool Restore(Instruction instruction, int size) => instruction.Mnemonic == Mnemonic.Add
        && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == Register.RSP
        && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == (ulong)size;

    private static bool FlagsUnobserved(IReadOnlyList<Instruction> body, int fence, Dictionary<ulong, int> byAddress)
    {
        var pending = new Stack<(int Index, RflagsBits Flags)>();
        pending.Push((fence + 1, body[fence].RflagsModified));
        var seen = new HashSet<(int, RflagsBits)>();
        while (pending.Count != 0)
        {
            var (index, flags) = pending.Pop();
            if (flags == 0) continue;
            if (index >= body.Count) return false;
            if (!seen.Add((index, flags))) continue;
            var instruction = body[index];
            if ((instruction.RflagsRead & flags) != 0) return false;
            flags &= ~(instruction.RflagsWritten | instruction.RflagsCleared | instruction.RflagsSet);
            if (flags == 0) continue;
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return
                or FlowControl.IndirectBranch or FlowControl.Interrupt or FlowControl.Exception) return false;
            if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            {
                if (!byAddress.TryGetValue(instruction.NearBranchTarget, out var target)) return false;
                pending.Push((target, flags));
                if (instruction.FlowControl == FlowControl.UnconditionalBranch) continue;
            }
            pending.Push((index + 1, flags));
        }
        return true;
    }
}
