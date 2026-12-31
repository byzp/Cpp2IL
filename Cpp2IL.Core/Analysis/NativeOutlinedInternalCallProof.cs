using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Iced.Intel;

namespace Cpp2IL.Core.Analysis;

// A Win64 cache/resolver/tail wrapper may preserve only the declared low bits
// of an integer parameter. Prove both paths and all register/stack effects.
internal static class NativeOutlinedInternalCallProof
{
    internal sealed record Result(ulong NameAddress, ulong ThrowAddress, int ForwardedSlots,
        IReadOnlyDictionary<int, long> ConstantSlots);
    private sealed record SavedArgument(int Slot, int Bits);

    internal static Result? Prove(IReadOnlyList<Instruction> body, ulong resolver,
        Func<ulong, IReadOnlyList<int>?> parameterWidths)
    {
        if (resolver == 0 || body.Count < 11 || body.Count > 48
            || body.Any(i => i.IsInvalid || i.HasLockPrefix || i.HasRepPrefix || i.HasRepnePrefix || i.SegmentPrefix != Register.None))
            return null;
        var resolveIndex = -1;
        for (var i = 0; i < body.Count; i++)
            if (body[i].Mnemonic == Mnemonic.Call && body[i].Op0Kind == OpKind.NearBranch64 && body[i].NearBranchTarget == resolver)
            {
                if (resolveIndex >= 0) return null;
                resolveIndex = i;
            }
        if (resolveIndex < 4 || resolveIndex + 4 >= body.Count) return null;
        var fastTest = body[resolveIndex - 3];
        var fastBranch = body[resolveIndex - 2];
        var name = body[resolveIndex - 1];
        var slowTest = body[resolveIndex + 1];
        var slowBranch = body[resolveIndex + 2];
        var cacheStore = body[resolveIndex + 3];
        if (!TestsRax(fastTest) || fastBranch.Mnemonic != Mnemonic.Jne || fastBranch.Op0Kind != OpKind.NearBranch64
            || fastBranch.NearBranchTarget != body[resolveIndex + 4].IP
            || name.Mnemonic != Mnemonic.Lea || name.Op0Register != Register.RCX || !name.IsIPRelativeMemoryOperand
            || !TestsRax(slowTest) || slowBranch.Mnemonic != Mnemonic.Je || slowBranch.Op0Kind != OpKind.NearBranch64
            || body.Any(i => i.IP == slowBranch.NearBranchTarget)
            || cacheStore.Mnemonic != Mnemonic.Mov || cacheStore.Op0Kind != OpKind.Memory || !cacheStore.IsIPRelativeMemoryOperand
            || cacheStore.MemorySize.GetSize() != 8 || cacheStore.Op1Kind != OpKind.Register || cacheStore.Op1Register != Register.RAX)
            return null;
        var widths = parameterWidths(name.IPRelativeMemoryAddress);
        if (widths == null || widths.Count > 4 || widths.Any(w => w is not (8 or 16 or 32 or 64))) return null;

        var saved = new Dictionary<Register, SavedArgument>();
        var modified = new HashSet<Register>();
        var stack = new Dictionary<long, Register>();
        long stackDelta = 0;
        ulong cacheAddress = 0;
        for (var i = 0; i < resolveIndex - 3; i++)
        {
            var instruction = body[i];
            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Register == Register.RAX
                && instruction.Op1Kind == OpKind.Memory && instruction.IsIPRelativeMemoryOperand && instruction.MemorySize.GetSize() == 8)
            {
                if (cacheAddress != 0) return null;
                cacheAddress = instruction.IPRelativeMemoryAddress;
                continue;
            }
            if (TryCopy(instruction, out var destination, out var source, out var bits)
                && IsNonvolatile(destination) && Slot(source) is >= 0 and var slot)
            {
                if (slot >= widths.Count || bits < widths[slot]) return null;
                saved[destination] = new(slot, bits);
                modified.Add(destination);
                continue;
            }
            if (!StackInstruction(instruction, false, ref stackDelta, stack, modified, saved)) return null;
        }
        // Both the cached pointer and the resolver return feed exactly this store/dispatch.
        // The resolver call also needs Win64 shadow space and 16-byte alignment.
        if (cacheAddress == 0 || cacheAddress != cacheStore.IPRelativeMemoryAddress
            || stackDelta > -32 || (stackDelta & 15) != 8) return null;

        var forwarded = new HashSet<int>();
        var constants = new Dictionary<int, long>();
        for (var i = resolveIndex + 4; i < body.Count; i++)
        {
            var instruction = body[i];
            if (instruction.Mnemonic == Mnemonic.Jmp && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == Register.RAX)
            {
                if (i != body.Count - 1 || stackDelta != 0 || modified.Count != 0) return null;
                var count = 0;
                while (count < widths.Count && forwarded.Contains(count)) count++;
                for (var remaining = count; remaining < widths.Count; remaining++)
                    if (!constants.ContainsKey(remaining)) return null;
                return new(name.IPRelativeMemoryAddress, slowBranch.NearBranchTarget, count, constants);
            }
            if (instruction.FlowControl != FlowControl.Next) return null;
            if (TryCopy(instruction, out var destination, out var source, out var bits) && Slot(destination) is >= 0 and var slot)
            {
                if (slot >= widths.Count || !saved.TryGetValue(source, out var argument) || argument.Slot != slot
                    || Math.Min(bits, argument.Bits) < widths[slot] || !forwarded.Add(slot) || constants.ContainsKey(slot)) return null;
                continue;
            }
            if (instruction.Op0Kind == OpKind.Register && Slot(instruction.Op0Register.GetFullRegister()) is >= 0 and var constantSlot
                && (instruction.Mnemonic == Mnemonic.Mov && instruction.Op1Kind.IsImmediate()
                    || instruction.Mnemonic == Mnemonic.Xor && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register))
            {
                if (constantSlot >= widths.Count || instruction.Op0Register.GetSize() * 8 < widths[constantSlot]
                    || forwarded.Contains(constantSlot) || constants.ContainsKey(constantSlot)) return null;
                var constant = instruction.Mnemonic == Mnemonic.Xor ? 0 : unchecked((long)instruction.GetImmediate(1));
                constants[constantSlot] = widths[constantSlot] == 64 ? constant : constant & ((1L << widths[constantSlot]) - 1);
                continue;
            }
            if (!StackInstruction(instruction, true, ref stackDelta, stack, modified, saved)) return null;
        }
        return null;
    }

    private static bool TestsRax(Instruction instruction) => instruction.Mnemonic == Mnemonic.Test
        && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
        && instruction.Op0Register == Register.RAX && instruction.Op1Register == Register.RAX;

    private static int Slot(Register register) => register switch
    {
        Register.RCX => 0, Register.RDX => 1, Register.R8 => 2, Register.R9 => 3, _ => -1,
    };

    private static bool IsNonvolatile(Register register) => register is Register.RBX or Register.RBP or Register.RSI
        or Register.RDI or Register.R12 or Register.R13 or Register.R14 or Register.R15;

    private static bool TryCopy(Instruction instruction, out Register destination, out Register source, out int bits)
    {
        destination = source = Register.None;
        bits = 0;
        if (instruction.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movzx)
            || instruction.Op0Kind != OpKind.Register || instruction.Op1Kind != OpKind.Register
            || instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH
            || instruction.Op1Register is Register.AH or Register.BH or Register.CH or Register.DH) return false;
        var destinationSize = instruction.Op0Register.GetSize();
        var sourceSize = instruction.Op1Register.GetSize();
        if (destinationSize is not (1 or 2 or 4 or 8) || sourceSize is not (1 or 2 or 4 or 8)
            || instruction.Mnemonic == Mnemonic.Mov && destinationSize != sourceSize
            || instruction.Mnemonic == Mnemonic.Movzx && destinationSize <= sourceSize) return false;
        destination = instruction.Op0Register.GetFullRegister();
        source = instruction.Op1Register.GetFullRegister();
        bits = Math.Min(sourceSize, destinationSize) * 8;
        return true;
    }

    private static bool StackInstruction(Instruction instruction, bool restoring, ref long delta,
        Dictionary<long, Register> stack, HashSet<Register> modified, Dictionary<Register, SavedArgument> saved)
    {
        if (instruction.Mnemonic is Mnemonic.Sub or Mnemonic.Add && instruction.Op0Register == Register.RSP
            && instruction.Op1Kind.IsImmediate())
        {
            var amount = unchecked((long)instruction.GetImmediate(1));
            if (amount <= 0 || amount > 128 || (amount & 7) != 0
                || instruction.Mnemonic != (restoring ? Mnemonic.Add : Mnemonic.Sub)) return false;
            var next = delta + (restoring ? amount : -amount);
            if (next > 0 || next < -256) return false;
            delta = next;
            return true;
        }
        if (!restoring && instruction.Mnemonic == Mnemonic.Push && instruction.Op0Kind == OpKind.Register
            && IsNonvolatile(instruction.Op0Register) && !modified.Contains(instruction.Op0Register))
        {
            delta -= 8;
            return Save(delta, instruction.Op0Register, stack);
        }
        if (restoring && instruction.Mnemonic == Mnemonic.Pop && instruction.Op0Kind == OpKind.Register
            && IsNonvolatile(instruction.Op0Register) && Restore(delta, instruction.Op0Register, stack, modified, saved))
        {
            delta += 8;
            return delta <= 0;
        }
        if (instruction.Mnemonic != Mnemonic.Mov || instruction.MemoryBase != Register.RSP
            || instruction.MemoryIndex != Register.None || instruction.MemorySize.GetSize() != 8) return false;
        var address = delta + unchecked((long)instruction.MemoryDisplacement64);
        if (!restoring && instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register
            && IsNonvolatile(instruction.Op1Register) && !modified.Contains(instruction.Op1Register))
            return address != 0 && address >= delta && address <= 32 && Save(address, instruction.Op1Register, stack);
        return restoring && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Memory
            && IsNonvolatile(instruction.Op0Register) && Restore(address, instruction.Op0Register, stack, modified, saved);
    }

    private static bool Save(long address, Register register, Dictionary<long, Register> stack)
    {
        if (stack.Keys.Any(existing => Math.Abs(existing - address) < 8)) return false;
        stack.Add(address, register);
        return true;
    }

    private static bool Restore(long address, Register register, Dictionary<long, Register> stack,
        HashSet<Register> modified, Dictionary<Register, SavedArgument> saved)
    {
        if (!stack.TryGetValue(address, out var original) || original != register) return false;
        stack.Remove(address);
        modified.Remove(register);
        saved.Remove(register);
        return true;
    }
}
