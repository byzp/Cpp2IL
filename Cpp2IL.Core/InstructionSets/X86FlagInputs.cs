using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Proves that changing selected incoming flags cannot affect a callee. Return
// flags are still treated as live by the caller until its own code writes them.
internal sealed class X86FlagInputs(Func<ulong, Instruction?> read, int maximumInstructions = 1024)
{
    private static readonly ConditionalWeakTable<Il2CppBinary, X86FlagInputs> Cache = new();
    private readonly Dictionary<ulong, Instruction?> instructions = [];
    private readonly Dictionary<(ulong, RflagsBits), bool> results = [];
    private readonly object gate = new();

    internal static X86FlagInputs? ForBinary(Il2CppBinary binary)
    {
        if (binary is not PE { is32Bit: false } pe) return null;
        return Cache.GetValue(pe, image => new X86FlagInputs(address =>
        {
            if (!pe.TryReadReadOnlyBytes(address, 15, out var bytes)) return null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
            var instruction = decoder.Decode();
            return instruction.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(address, instruction.Length, out _) ? null : instruction;
        }));
    }

    internal bool DoesNotRead(ulong address, RflagsBits flags)
    {
        lock (gate)
        {
            var remaining = maximumInstructions;
            return Prove(address, flags, new HashSet<(ulong, RflagsBits)>(), 0, ref remaining) == Result.Proven;
        }
    }

    private Result Prove(ulong address, RflagsBits flags, HashSet<(ulong, RflagsBits)> active, int depth, ref int remaining)
    {
        if (flags == 0) return Result.Proven;
        var key = (address, flags);
        if (results.TryGetValue(key, out var cached)) return cached ? Result.Proven : Result.Unknown;
        if (depth >= 16 || !active.Add(key)) return Result.Limit;
        var result = Walk(address, flags, active, depth, ref remaining);
        active.Remove(key);
        if (result != Result.Limit) results[key] = result == Result.Proven;
        return result;
    }

    private Result Walk(ulong address, RflagsBits flags, HashSet<(ulong, RflagsBits)> active, int depth, ref int remaining)
    {
        var pending = new Stack<(ulong Address, RflagsBits Flags)>();
        var seen = new HashSet<(ulong, RflagsBits)>();
        pending.Push((address, flags));
        while (pending.Count != 0)
        {
            var (current, live) = pending.Pop();
            if (live == 0 || !seen.Add((current, live))) continue;
            if (remaining-- <= 0) return Result.Limit;
            if (!instructions.TryGetValue(current, out var decoded)) instructions[current] = decoded = read(current);
            if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != current
                || instruction.NextIP <= current || instruction.SegmentPrefix is Register.FS or Register.GS
                || (instruction.RflagsRead & live) != 0) return Result.Unknown;
            // Undefined flags are not evidence of a write independent of their
            // old value. Keep those bits live until a defined write or return.
            live &= ~(instruction.RflagsWritten | instruction.RflagsCleared | instruction.RflagsSet);
            if (live == 0) continue;
            switch (instruction.FlowControl)
            {
                case FlowControl.Return:
                    break;
                case FlowControl.Call:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    var called = Prove(instruction.NearBranchTarget, live, active, depth + 1, ref remaining);
                    if (called != Result.Proven) return called;
                    pending.Push((instruction.NextIP, live));
                    break;
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    pending.Push((instruction.NearBranchTarget, live));
                    pending.Push((instruction.NextIP, live));
                    break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    pending.Push((instruction.NearBranchTarget, live));
                    break;
                case FlowControl.Next:
                    pending.Push((instruction.NextIP, live));
                    break;
                default:
                    return Result.Unknown;
            }
        }
        return Result.Proven;
    }

    private enum Result { Proven, Unknown, Limit }
}
