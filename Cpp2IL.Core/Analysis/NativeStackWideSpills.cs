using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Binds non-escaping 16-byte overlapping stack spill regions (e.g. a 128-bit
// store of KeyValuePair<K,V> read back at +0/+8, or field writes into a 16-byte
// ValueTuple read back as a 128-bit vector) to one typed IsStorage register
// with IsLocalStorage = false so SSA preserves byte identity and MetadataResolver
// resolves managed fields (including GC references) cleanly.
internal static class NativeStackWideSpills
{
    private readonly record struct Access(Instruction Instruction, int OperandIndex, StackOffset Slot)
    {
        internal long End => (long)Slot.Offset + Math.Max(1, Slot.WidthBits / 8);
    }

    internal static void Bind(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }) return;
        var graph = method.ControlFlowGraph!;

        var accesses = new List<Access>();
        var escapedOffsets = new List<int>();
        foreach (var ins in graph.Instructions)
        {
            for (var i = 0; i < ins.Operands.Count; i++)
            {
                var op = ins.Operands[i];
                if (op is AddressOf { Target: StackOffset addrSlot })
                    escapedOffsets.Add(addrSlot.Offset);
                else if (op is StackOffset { Offset: < 0, WidthBits: > 0 } slot)
                    accesses.Add(new Access(ins, i, slot));
            }
        }
        if (accesses.Count < 2) return;

        // Also check for any register-aliased stack addresses overlapping a candidate region.
        var stackStates = NativeStackReturnBuffers.StackAddresses(graph, true);
        var aliasedOffsets = new HashSet<int>();
        foreach (var ins in graph.Instructions)
        {
            var state = stackStates[ins];
            if (state.Count == 0) continue;
            foreach (var op in ins.Operands)
            {
                if (op is MemoryOperand { Base: Register br } mem && state.TryGetValue(br.Number, out var baseOff))
                    aliasedOffsets.Add(checked((int)(baseOff + mem.Addend)));
            }
        }

        accesses.Sort((a, b) => a.Slot.Offset != b.Slot.Offset ? a.Slot.Offset.CompareTo(b.Slot.Offset) : a.End.CompareTo(b.End));

        // Step 1: Group strictly overlapping accesses into intervals.
        var intervals = new List<(int Start, long End, List<Access> Group)>();
        for (var index = 0; index < accesses.Count;)
        {
            var start = accesses[index].Slot.Offset;
            var end = accesses[index].End;
            var group = new List<Access> { accesses[index++] };
            while (index < accesses.Count && accesses[index].Slot.Offset < end)
            {
                end = Math.Max(end, accesses[index].End);
                group.Add(accesses[index++]);
            }
            intervals.Add((start, end, group));
        }

        // Step 2: Merge contiguous runs of adjacent non-escaping intervals (e.g. 32B/48B/64B struct spills)
        // when a single call-free basic block contains non-zero-init stores (including at least one 128-bit store)
        // whose byte union exactly covers [runStart .. runEnd).
        var blockOfIns = new Dictionary<Instruction, Graphs.Block>();
        foreach (var blk in graph.Blocks)
            foreach (var ins in blk.Instructions)
                blockOfIns[ins] = blk;

        for (var i = 0; i < intervals.Count;)
        {
            var start = intervals[i].Start;
            var end = intervals[i].End;
            var group = intervals[i].Group;
            var nextI = i + 1;

            // Try extending across adjacent intervals to form a >16B contiguous struct spill (up to 256B).
            var bestJ = i;
            var runEnd = end;
            for (var j = i + 1; j < intervals.Count; j++)
            {
                if (intervals[j].Start != runEnd) break;
                runEnd = intervals[j].End;
                if (runEnd > 0 || runEnd - start > 256) break;
                if (HasContiguousWideStoreCovering(graph, blockOfIns, intervals, i, j, start, runEnd))
                    bestJ = j;
            }
            if (bestJ > i)
            {
                group = new List<Access>();
                for (var k = i; k <= bestJ; k++) group.AddRange(intervals[k].Group);
                end = intervals[bestJ].End;
                nextI = bestJ + 1;
            }
            i = nextI;

            var totalBytes = end - start;
            if (totalBytes < 16 || totalBytes > 256 || end > 0) continue;
            // Require at least one non-zero-init 128-bit register Move (storing/loading a struct chunk)
            // AND at least one narrower scalar access strictly inside. Exclude `movdqu [slot], zeroReg` zero-init
            // stores so scalar stack slots zeroed by `xorps` are not hijacked into untyped wide spills.
            var hasWide128 = group.Any(a => (totalBytes > 16 || a.Slot.Offset == start) && a.Slot.WidthBits == 128
                && a.Instruction is { OpCode: OpCode.Move, Operands: [StackOffset, Register] or [Register, StackOffset] }
                && !(a.OperandIndex == 0 && a.Instruction.Operands[1] is Register zeroCand && IsZeroVectorReg(graph, a.Instruction, zeroCand)));
            var hasNarrow = group.Any(a => a.Slot.WidthBits is 8 or 16 or 32 or 64);
            if (!hasWide128 || !hasNarrow) continue;
            if (group.Any(a => a.Slot.WidthBits is not (8 or 16 or 32 or 64 or 128))) continue;
            if (group.Any(a => a.Slot.Offset < start || a.End > end)) continue;
            if (escapedOffsets.Any(eo => eo >= start && eo < end)) continue;
            if (aliasedOffsets.Any(ao => ao >= start && ao < end)) continue;

            var storage = new Register(null, "native_stack_wide_" + (-(long)start).ToString("X")) { IsStorage = true };
            foreach (var access in group)
            {
                var slot = access.Slot;
                var clearedAlign = slot.RequiredAlignment != 0 && slot.WidthBits == 128
                    && slot.RequiredAlignment == 16 && ((long)slot.Offset + 8) % 16 == 0
                    ? 0 : slot.RequiredAlignment;
                access.Instruction.SetOperand(access.OperandIndex, new MemoryOperand(storage, addend: slot.Offset - start)
                {
                    IsLocalStorage = false,
                    WidthBits = slot.WidthBits,
                    RequiredAlignment = clearedAlign,
                    IsFloatingPoint = slot.IsFloatingPoint,
                    SignExtend = slot.SignExtend,
                    ClearUpper32 = slot.ClearUpper32,
                });
            }
        }
    }

    private static bool HasContiguousWideStoreCovering(
        Graphs.ISILControlFlowGraph graph,
        Dictionary<Instruction, Graphs.Block> blockOfIns,
        List<(int Start, long End, List<Access> Group)> intervals,
        int firstInterval, int lastInterval, int runStart, long runEnd)
    {
        var size = (int)(runEnd - runStart);
        var byBlock = new Dictionary<Graphs.Block, List<Access>>();
        for (var k = firstInterval; k <= lastInterval; k++)
        {
            foreach (var a in intervals[k].Group)
            {
                if (a.OperandIndex != 0 || a.Instruction.OpCode != OpCode.Move) continue;
                if (a.Slot.WidthBits is not (8 or 16 or 32 or 64 or 128)) continue;
                if (a.Slot.WidthBits == 128 && a.Instruction.Operands[1] is Register zc && IsZeroVectorReg(graph, a.Instruction, zc))
                    continue;
                if (!blockOfIns.TryGetValue(a.Instruction, out var blk)) continue;
                if (!byBlock.TryGetValue(blk, out var list)) byBlock[blk] = list = [];
                list.Add(a);
            }
        }
        foreach (var kv in byBlock)
        {
            var blk = kv.Key;
            var stores = kv.Value;
            if (stores.Count < 2 || !stores.Any(s => s.Slot.WidthBits == 128)) continue;
            var indices = stores.Select(s => blk.Instructions.IndexOf(s.Instruction)).ToArray();
            var minIdx = indices.Min();
            var maxIdx = indices.Max();
            var hasCallBetween = false;
            for (var p = minIdx; p <= maxIdx; p++)
            {
                if (blk.Instructions[p].IsCall || blk.Instructions[p].OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier)
                { hasCallBetween = true; break; }
            }
            if (hasCallBetween) continue;
            var covered = new bool[size];
            foreach (var s in stores)
            {
                var lo = s.Slot.Offset - runStart;
                var hi = (int)(s.End - runStart);
                if (lo < 0 || hi > size) continue;
                for (var b = lo; b < hi; b++) covered[b] = true;
            }
            if (covered.All(c => c)) return true;
        }
        return false;
    }

    private static bool IsZeroVectorReg(Graphs.ISILControlFlowGraph graph, Instruction storeIns, Register reg)
    {
        var blk = graph.FindBlockByInstruction(storeIns);
        if (blk == null) return false;
        var idx = blk.Instructions.IndexOf(storeIns);
        for (var k = idx - 1; k >= 0; k--)
        {
            var prev = blk.Instructions[k];
            if (prev.IsCall || prev.OpCode == OpCode.IndirectCall) return false;
            if (prev.Destination is Register dr && dr.Number == reg.Number)
                return prev is { OpCode: OpCode.Move, Operands: [_, VectorZeroLiteral] };
        }
        return false;
    }
}
