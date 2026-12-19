using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal sealed class X86NativeSwitchTargets(PE pe)
{
    private static readonly ConditionalWeakTable<PE, X86NativeSwitchTargets> Cache = new();
    private readonly Dictionary<ulong, Dictionary<ulong, ulong[]>> functions = [];
    private readonly Dictionary<ulong, X86LeafSwitchTargets.Graph> leaves = [];
    private readonly object gate = new();

    internal static X86NativeSwitchTargets ForBinary(PE pe) => Cache.GetValue(pe, binary => new(binary));

    internal IReadOnlyList<ulong>? Targets(ulong address)
    {
        if (pe.is32Bit || pe.GetRuntimeFunctionRange(address) is not { } range) return null;
        lock (gate)
        {
            if (!functions.TryGetValue(range.Start, out var targets)) functions[range.Start] = targets = Read(range.Start, range.End);
            return targets.TryGetValue(address, out var branch) ? branch : null;
        }
    }

    internal IReadOnlyList<ulong>? TargetsForFunction(ulong entry, ulong address)
    {
        if (pe.GetRuntimeFunctionRange(address) is { } range) return entry == range.Start ? Targets(address) : null;
        if (address < entry || address - entry >= 32768) return null;
        lock (gate)
        {
            var graph = Leaf(entry);
            return graph.Targets.TryGetValue(address, out var branch) ? branch : null;
        }
    }

    internal ulong EntryForBranch(ulong entry, ulong destination)
    {
        if (pe.GetRuntimeFunctionRange(entry) is { } range)
            return destination >= range.Start && destination < range.End ? entry : destination;
        lock (gate) return Leaf(entry).Addresses.Contains(destination) ? entry : destination;
    }

    private X86LeafSwitchTargets.Graph Leaf(ulong entry)
    {
        if (!leaves.TryGetValue(entry, out var graph)) leaves[entry] = graph = X86LeafSwitchTargets.ReadGraph(pe, entry);
        return graph;
    }

    private Dictionary<ulong, ulong[]> Read(ulong start, ulong end)
    {
        var result = new Dictionary<ulong, ulong[]>();
        if (end <= start || end - start > 32768 || !pe.IsExceptionHandlerFree(start)
            || !pe.TryReadReadOnlyExecutableBytes(start, (int)(end - start), out var bytes)) return result;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = start;
        var body = new List<Instruction>();
        while (decoder.IP < end && body.Count < 4096)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid || instruction.NextIP > end) return result;
            body.Add(instruction);
        }
        if (decoder.IP != end) return result;
        foreach (var dispatch in X86JumpTableRecovery.Find(body, pe.TryReadReadOnlyUnrelocatedBytes, windows64HoistedImage: true))
            result.Add(body[dispatch.Lookup + 2].IP, dispatch.Targets);
        return result;
    }
}
