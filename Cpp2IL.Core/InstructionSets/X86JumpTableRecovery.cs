using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86JumpTableRecovery
{
    internal sealed record Dispatch(int Lookup, int GuardStart, Register Selector, Register Destination,
        ulong ImageBase, ulong DefaultTarget, uint[] Rvas, ulong[] Targets);
    internal delegate bool TableReader(ulong address, int size, out byte[] bytes);

    internal static List<Dispatch> Find(IReadOnlyList<Instruction> body, TableReader readTable)
    {
        var result = new List<Dispatch>();
        var boundaries = new HashSet<ulong>(body.Select(i => i.IP));
        for (var lookup = 2; lookup + 2 < body.Count; lookup++)
        {
            var load = body[lookup]; var add = body[lookup + 1]; var jump = body[lookup + 2]; var image = body[lookup - 1];
            if (load.Mnemonic != Mnemonic.Mov || load.Op0Kind != OpKind.Register || load.Op0Register.GetSize() != 4
                || load.Op1Kind != OpKind.Memory || load.MemorySize.GetSize() != 4 || load.MemoryIndexScale != 4
                || load.MemoryIndex == Register.None || load.MemoryBase == Register.None
                || image.Mnemonic != Mnemonic.Lea || image.Op0Register != load.MemoryBase || image.Op0Register.GetSize() != 8
                || !image.IsIPRelativeMemoryOperand || image.MemoryIndex != Register.None
                || add.Mnemonic != Mnemonic.Add || add.Op0Register != load.Op0Register.GetFullRegister() || add.Op1Register != load.MemoryBase
                || jump.Mnemonic != Mnemonic.Jmp || jump.Op0Kind != OpKind.Register || jump.Op0Register != add.Op0Register
                || load.MemoryBase == add.Op0Register || load.MemoryBase == load.MemoryIndex)
                continue;
            var branch = lookup - 2;
            var extendedAfterGuard = body[branch].Mnemonic == Mnemonic.Cdqe && load.MemoryIndex == Register.RAX;
            if (extendedAfterGuard) branch--;
            if (branch < 1 || body[branch].Mnemonic != Mnemonic.Ja || body[branch].Op0Kind != OpKind.NearBranch64) continue;
            var compare = body[branch - 1];
            if (compare.Mnemonic != Mnemonic.Cmp || compare.Op0Kind != OpKind.Register || compare.Op0Register.GetSize() != 4
                || compare.Op0Register.GetFullRegister() != load.MemoryIndex || !compare.Op1Kind.IsImmediate()
                || compare.GetImmediate(1) >= int.MaxValue / 4 || !boundaries.Contains(body[branch].NearBranchTarget)) continue;
            var guardStart = branch - 1;
            if (!extendedAfterGuard)
            {
                var definition = guardStart - 1;
                while (definition >= 0 && guardStart - definition <= 4 && !Writes(body[definition], load.MemoryIndex)) definition--;
                if (definition < 0 || guardStart - definition > 4 || !Normalizes32(body[definition], load.MemoryIndex)) continue;
                // Intervening instructions cannot branch/call or modify the index.
                if (body.Skip(definition + 1).Take(guardStart - definition - 1).Any(i => i.FlowControl != FlowControl.Next)) continue;
                guardStart = definition;
            }
            // No alternate entry may bypass the index normalization or its range check.
            if (body.Any(i => i.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && i.NearBranchTarget > body[guardStart].IP && i.NearBranchTarget <= jump.IP)) continue;
            var count = checked((int)compare.GetImmediate(1) + 1);
            var imageBase = image.IPRelativeMemoryAddress;
            var tableAddress = unchecked(imageBase + load.MemoryDisplacement64);
            if (!readTable(tableAddress, count * 4, out var table) || table.Length != count * 4) continue;
            var rvas = new uint[count]; var targets = new ulong[count];
            var valid = true;
            for (var index = 0; index < count; index++)
            {
                var offset = index * 4;
                var rva = (uint)table[offset] | (uint)table[offset + 1] << 8 | (uint)table[offset + 2] << 16 | (uint)table[offset + 3] << 24;
                rvas[index] = rva; targets[index] = unchecked(imageBase + rva);
                if (!boundaries.Contains(targets[index]) || targets[index] > body[guardStart].IP && targets[index] <= jump.IP) valid = false;
            }
            if (!valid) continue;
            result.Add(new(lookup, guardStart, load.MemoryIndex, load.Op0Register, imageBase, body[branch].NearBranchTarget, rvas, targets));
        }
        // Other proven switches are also incoming CFG edges. They must not
        // enter the middle of a dispatch and bypass its range/width proof.
        var tableTargets = result.SelectMany(d => d.Targets).ToArray();
        return result.Where(d => !tableTargets.Any(target => target > body[d.GuardStart].IP && target <= body[d.Lookup + 2].IP)).ToList();
    }

    private static bool Writes(Instruction instruction, Register register) => instruction.Op0Kind == OpKind.Register
        && instruction.Op0Register.GetFullRegister() == register && instruction.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Push);

    private static bool Normalizes32(Instruction instruction, Register register) =>
        instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register
        && (instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx && instruction.Op0Register.GetSize() == 4
            || instruction.Mnemonic == Mnemonic.Movsxd && instruction.Op0Register.GetSize() == 8);

    internal static IEnumerable<(string Name, long Value)> AddFlags(ulong left, uint right)
    {
        var sum = unchecked(left + right);
        yield return ("ZF", sum == 0 ? 1 : 0);
        yield return ("SF", (sum & (1UL << 63)) != 0 ? 1 : 0);
        yield return ("CF", sum < left ? 1 : 0);
        yield return ("OF", ((~(left ^ right) & (left ^ sum)) & (1UL << 63)) != 0 ? 1 : 0);
        var low = (byte)sum; var parity = 0;
        for (var bit = 0; bit < 8; bit++) parity ^= low >> bit & 1;
        yield return ("PF", parity == 0 ? 1 : 0);
    }
}
