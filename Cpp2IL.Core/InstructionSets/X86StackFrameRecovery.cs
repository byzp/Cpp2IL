using System.Collections.Generic;
using System.Linq;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86StackFrameRecovery
{
    internal sealed record Recovery(List<Instruction> Native, Dictionary<int, long> StackAssignments);

    internal static Recovery Normalize(IReadOnlyList<Instruction> body, IEnumerable<ulong> additionalEntries, IEnumerable<int> recoveredIndirectJumps,
        ISet<int>? nonReturningCalls = null, bool windowsAbi = true)
    {
        Recovery Unchanged() => new(body as List<Instruction> ?? body.ToList(), []);
        if (!body.Any(i => i.Mnemonic == Mnemonic.Mov && i.Op1Kind == OpKind.Register && i.Op1Register == Register.RSP
            || i.Op0Kind == OpKind.Register && i.Op0Register == Register.RSP && i.Mnemonic is Mnemonic.Mov or Mnemonic.Lea
            || i.Mnemonic == Mnemonic.Lea && i.MemoryBase == Register.RSP)) return Unchanged();
        var switches = new HashSet<int>(recoveredIndirectJumps);
        var extraEntries = additionalEntries.ToArray();
        var addresses = body.Select((i, n) => (i.IP, n)).ToDictionary(p => p.IP, p => p.n);
        var reachable = new HashSet<int>(); var pending = new Stack<int>(); pending.Push(0);
        while (pending.Count != 0)
        {
            var index = pending.Pop();
            if (index >= body.Count || !reachable.Add(index)) continue;
            var instruction = body[index];
            if (nonReturningCalls?.Contains(index) == true) continue;
            if (switches.Contains(index))
            {
                foreach (var target in extraEntries) if (addresses.TryGetValue(target, out var destination)) pending.Push(destination);
                continue;
            }
            if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            {
                if (instruction.Op0Kind == OpKind.NearBranch64 && addresses.TryGetValue(instruction.NearBranchTarget, out var destination)) pending.Push(destination);
                if (instruction.FlowControl == FlowControl.ConditionalBranch) pending.Push(index + 1);
                continue;
            }
            // A debugger/interrupt handler can resume after INT. Only a proven
            // non-returning call can cut that path before its trap padding.
            if (instruction.FlowControl is FlowControl.Next or FlowControl.Call or FlowControl.IndirectCall or FlowControl.Interrupt) pending.Push(index + 1);
        }
        // Unknown indirect branches could enter after an alias definition.
        for (var i = 0; i < body.Count; i++)
            if (reachable.Contains(i) && body[i].Mnemonic == Mnemonic.Jmp && body[i].Op0Kind is OpKind.Register or OpKind.Memory && !switches.Contains(i)) return Unchanged();
        var entries = new HashSet<ulong>(extraEntries);
        foreach (var instruction in body.Where((_, i) => reachable.Contains(i)))
            if (instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && instruction.Op0Kind == OpKind.NearBranch64) entries.Add(instruction.NearBranchTarget);

        var native = body.ToList();
        var assignments = new Dictionary<int, long>();
        var aliases = new Dictionary<Register, long>();
        var factory = new InstructionInfoFactory();
        long stack = 0;
        for (var index = 0; index < body.Count; index++)
        {
            if (!reachable.Contains(index)) { aliases.Clear(); stack = 0; continue; }
            var original = body[index];
            if (entries.Contains(original.IP)) { aliases.Clear(); stack = 0; }
            var info = factory.GetInfo(original);
            var writes = info.GetUsedRegisters().Where(r => r.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite).ToArray();
            long? address = null;
            if (original.Op0Kind == OpKind.Register && original.Op0Register.GetSize() == 8)
            {
                if (original.Mnemonic == Mnemonic.Mov && original.Op1Kind == OpKind.Register && original.Op1Register.GetSize() == 8)
                {
                    if (original.Op1Register == Register.RSP) address = stack;
                    else if (aliases.TryGetValue(original.Op1Register, out var source)) address = source;
                }
                else if (original.Mnemonic == Mnemonic.Lea && original.MemoryIndex == Register.None)
                {
                    if (original.MemoryBase == Register.RSP) address = unchecked(stack + (long)original.MemoryDisplacement64);
                    else if (aliases.TryGetValue(original.MemoryBase, out var source)) address = unchecked(source + (long)original.MemoryDisplacement64);
                }
            }

            // Rewrite only fixed-width moves and addresses. Their address is
            // evaluated before any destination register is overwritten.
            if ((original.Mnemonic == Mnemonic.Lea || IsFullWidthMove(original)) && original.MemoryIndex == Register.None
                && aliases.TryGetValue(original.MemoryBase, out var baseAddress))
            {
                if (original.Mnemonic != Mnemonic.Lea && original.SegmentPrefix is Register.FS or Register.GS) return Unchanged();
                var displacement = unchecked(baseAddress - stack + (long)original.MemoryDisplacement64);
                if (!FitsOffset(displacement)) return Unchanged();
                var normalized = original;
                normalized.MemoryBase = Register.RSP;
                normalized.MemoryDisplacement64 = unchecked((ulong)displacement);
                normalized.MemoryDisplSize = 4;
                native[index] = normalized;
            }

            var writesStack = writes.Any(r => r.Register.GetFullRegister() == Register.RSP);
            if (writesStack && original.FlowControl is not (FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return))
            {
                if (original.Op0Kind == OpKind.Register && original.Op0Register == Register.RSP
                    && original.Mnemonic is Mnemonic.Mov or Mnemonic.Lea && address is { } assigned)
                {
                    var adjustment = unchecked(assigned - stack);
                    if (!FitsOffset(adjustment)) return Unchanged();
                    assignments[index] = adjustment;
                    stack = assigned;
                }
                else if (original.Op0Kind == OpKind.Register && original.Op0Register == Register.RSP
                    && original.Mnemonic is Mnemonic.Add or Mnemonic.Sub && original.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64)
                {
                    var amount = unchecked((long)original.GetImmediate(1));
                    if (!FitsOffset(amount)) return Unchanged();
                    stack = unchecked(stack + (original.Mnemonic == Mnemonic.Sub ? -amount : amount));
                }
                else if (original.Mnemonic is Mnemonic.Push or Mnemonic.Pop && original.Op0Kind == OpKind.Register
                    && original.Op0Register.GetSize() == 8 && original.Op0Register != Register.RSP)
                    stack += original.Mnemonic == Mnemonic.Push ? -8 : 8;
                else return Unchanged(); // alignment, pivots and partial stack writes need a separate proof
                if (!FitsOffset(stack)) return Unchanged();
            }

            foreach (var written in writes) aliases.Remove(written.Register.GetFullRegister());
            if (address is { } value && original.Op0Register != Register.RSP) aliases[original.Op0Register] = value;
            if (original.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // A returning call leaves the caller's SP unchanged and keeps
                // the ABI's saved registers. Volatile address aliases cannot
                // survive an unknown callee's register writes.
                foreach (var register in aliases.Keys.ToArray())
                    if (!SavedRegister(register, windowsAbi)) aliases.Remove(register);
            }
            else if (original.FlowControl != FlowControl.Next) { aliases.Clear(); stack = 0; }
        }
        return new(native, assignments);
    }

    private static bool FitsOffset(long offset) => offset is >= int.MinValue and <= int.MaxValue;
    private static bool SavedRegister(Register register, bool windowsAbi) => register is Register.RBX or Register.RBP
        or Register.R12 or Register.R13 or Register.R14 or Register.R15 || windowsAbi && register is Register.RSI or Register.RDI;
    private static bool IsFullWidthMove(Instruction instruction) => instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups
        or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Movq or Mnemonic.Movsd
        && instruction.MemorySize.GetSize() is 8 or 16;
}
