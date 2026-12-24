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

        var index = 0;
        while (index < accesses.Count)
        {
            var start = accesses[index].Slot.Offset;
            var end = accesses[index].End;
            var group = new List<Access> { accesses[index++] };
            while (index < accesses.Count && accesses[index].Slot.Offset < end)
            {
                end = Math.Max(end, accesses[index].End);
                group.Add(accesses[index++]);
            }

            if (end - start != 16 || end > 0) continue;
            // Require at least one non-zero-init 128-bit register Move at `start` (storing/loading a 16B struct value)
            // AND at least one narrower scalar access strictly inside. Exclude `movdqu [slot], zeroReg` zero-init
            // stores so scalar stack slots zeroed by `xorps` are not hijacked into untyped wide spills.
            var hasWide128 = group.Any(a => a.Slot.Offset == start && a.Slot.WidthBits == 128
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
