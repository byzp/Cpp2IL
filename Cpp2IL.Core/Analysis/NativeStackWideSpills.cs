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
    internal const string SizesKey = "NativeStackWideSpillSizes";

    private readonly record struct Access(Instruction Instruction, int OperandIndex, StackOffset Slot)
    {
        internal long End => (long)Slot.Offset + Math.Max(1, Slot.WidthBits / 8);
    }

    internal static void Bind(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, int>? stackDepths = null)
    {
        method.RemoveExtraData(SizesKey);
        if (method.AppContext.Binary is not PE { is32Bit: false }) return;
        var graph = method.ControlFlowGraph!;

        var accesses = new List<Access>();
        var escapedOffsets = new List<int>();
        foreach (var blk in graph.Blocks)
        {
            for (var ii = 0; ii < blk.Instructions.Count; ii++)
            {
                var ins = blk.Instructions[ii];
                for (var i = 0; i < ins.Operands.Count; i++)
                {
                    var op = ins.Operands[i];
                    if (op is AddressOf { Target: StackOffset addrSlot })
                    {
                        if (!IsCardTableOnlyAddress(blk, ii, ins, i))
                            escapedOffsets.Add(addrSlot.Offset);
                    }
                    else if (op is StackOffset { Offset: < 0, WidthBits: > 0 } slot)
                    {
                        accesses.Add(new Access(ins, i, slot));
                    }
                }
            }
        }
        if (accesses.Count < 2) return;

        // Collect all registers that are ever defined before use (or anywhere in the method)
        // so we can identify pure shrink-wrapped callee-saved register save/restore slots
        // (e.g. `mov [rsp+0D0h], r14; movaps [rsp+0C0h], xmm6` ... `movaps xmm6, [rsp+0C0h]; mov r14, [rsp+0D0h]`)
        // and never falsely merge unrelated callee-saved spill slots into a wide struct region.
        var definedBeforeSave = new HashSet<int>();
        var calleeSavedIntervals = new HashSet<int>();
        var firstDefIndex = new Dictionary<int, (Graphs.Block Block, int Index)>();
        foreach (var blk in graph.Blocks)
            for (var ii = 0; ii < blk.Instructions.Count; ii++)
                if (blk.Instructions[ii].Destination is Register d && !firstDefIndex.ContainsKey(d.Number))
                    firstDefIndex[d.Number] = (blk, ii);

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

        // Mark intervals that are purely callee-saved register save/restore slots (all accesses share
        // one (Offset, WidthBits) and every store/load targets the same Win64 callee-saved register
        // that is live-in at the save point, never defined earlier in the same block).
        for (var k = 0; k < intervals.Count; k++)
        {
            if (IsPureCalleeSavedSpillInterval(intervals[k].Group, blockOfIns))
                calleeSavedIntervals.Add(k);
        }

        for (var i = 0; i < intervals.Count;)
        {
            var start = intervals[i].Start;
            var end = intervals[i].End;
            var group = intervals[i].Group;
            var nextI = i + 1;

            // Try extending across adjacent intervals to form a >16B contiguous struct spill (up to 256B),
            // never merging pure shrink-wrapped callee-saved register save/restore slots.
            var bestJ = i;
            var runEnd = end;
            if (!calleeSavedIntervals.Contains(i))
            {
                for (var j = i + 1; j < intervals.Count; j++)
                {
                    if (calleeSavedIntervals.Contains(j)) break;
                    if (intervals[j].Start != runEnd) break;
                    runEnd = intervals[j].End;
                    if (runEnd > 0 || runEnd - start > 256) break;
                    if (HasContiguousWideStoreCovering(graph, blockOfIns, intervals, i, j, start, runEnd))
                        bestJ = j;
                }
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
            // Only record bounds for accesses inside the allocated frame.
            // The late unused-read proof must not suppress native stack faults.
            if (stackDepths != null && escapedOffsets.Count == 0 && aliasedOffsets.Count == 0
                && group.All(access => stackDepths.TryGetValue(access.Instruction, out var depth)
                    && access.Slot.Offset >= depth))
            {
                var sizes = method.GetExtraData<Dictionary<string, int>>(SizesKey);
                if (sizes == null) method.PutExtraData(SizesKey, sizes = new Dictionary<string, int>());
                sizes.Add(storage.Name, checked((int)totalBytes));
            }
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
            // Rewrite any card-table-only `AddressOf(StackOffset)` overlapping [start..end) to reference `storage`
            // so WriteBarrierRecovery still sees the barrier cleanly on the bound storage local.
            foreach (var blk in graph.Blocks)
            {
                for (var ii = 0; ii < blk.Instructions.Count; ii++)
                {
                    var ins = blk.Instructions[ii];
                    if (ins is { OpCode: OpCode.Move, Operands: [Register, AddressOf { Target: StackOffset ao }] }
                        && ao.Offset >= start && ao.Offset < end
                        && IsCardTableOnlyAddress(blk, ii, ins, 1))
                    {
                        ins.SetOperand(1, new AddressOf(new MemoryOperand(storage, addend: ao.Offset - start)
                        {
                            IsLocalStorage = false,
                            WidthBits = ao.WidthBits,
                        }));
                    }
                }
            }
        }
    }

    private static readonly HashSet<string> Win64CalleeSavedRegs =
    [
        "rbx", "rbp", "rsi", "rdi", "r12", "r13", "r14", "r15",
        "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
    ];

    private static bool IsPureCalleeSavedSpillInterval(List<Access> group, Dictionary<Instruction, Graphs.Block> blockOfIns)
    {
        if (group.Count < 2) return false;
        var firstOff = group[0].Slot.Offset;
        var firstWidth = group[0].Slot.WidthBits;
        if (firstWidth is not (64 or 128)) return false;

        string? savedRegName = null;
        var hasSave = false;
        var hasRestore = false;
        foreach (var a in group)
        {
            if (a.Slot.Offset != firstOff || a.Slot.WidthBits != firstWidth) return false;
            if (a.Instruction.OpCode != OpCode.Move) return false;
            if (a.OperandIndex == 0 && a.Instruction.Operands[1] is Register saveReg)
            {
                if (!Win64CalleeSavedRegs.Contains(saveReg.Name)) return false;
                if (savedRegName != null && savedRegName != saveReg.Name) return false;
                // Ensure `saveReg` is not defined earlier in the same block (live-in shrink-wrapped save).
                if (blockOfIns.TryGetValue(a.Instruction, out var blk))
                {
                    var idx = blk.Instructions.IndexOf(a.Instruction);
                    for (var k = idx - 1; k >= 0; k--)
                    {
                        if (blk.Instructions[k].Destination is Register d && d.Number == saveReg.Number)
                            return false;
                    }
                }
                savedRegName = saveReg.Name;
                hasSave = true;
            }
            else if (a.OperandIndex == 1 && a.Instruction.Operands[0] is Register restoreReg)
            {
                if (!Win64CalleeSavedRegs.Contains(restoreReg.Name)) return false;
                if (savedRegName != null && savedRegName != restoreReg.Name) return false;
                savedRegName = restoreReg.Name;
                hasRestore = true;
            }
            else
            {
                return false;
            }
        }
        return hasSave && hasRestore && savedRegName != null;
    }

    private static bool IsCardTableOnlyAddress(Graphs.Block block, int insIdx, Instruction ins, int opIdx)
    {
        if (opIdx != 1 || ins is not { OpCode: OpCode.Move, Operands: [Register addrReg, AddressOf { Target: StackOffset }] })
            return false;
        for (var k = insIdx + 1; k < block.Instructions.Count; k++)
        {
            var next = block.Instructions[k];
            if (next.OpCode == OpCode.Nop) continue;
            if (next is { OpCode: OpCode.IntegerExtract, Operands: [Register extDst, Register extSrc, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }
                && extSrc.Number == addrReg.Number)
            {
                addrReg = extDst;
                continue;
            }
            if (next is { OpCode: OpCode.ShiftRightUnsigned, Operands: [Register, Register shrSrc, Immediate { Value: 12 }] }
                && shrSrc.Number == addrReg.Number)
                return true;
            return false;
        }
        return false;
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
