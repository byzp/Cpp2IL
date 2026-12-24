using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Preserve actual outgoing values before SSA/DCE can discard their stores.
// Reading arbitrary guessed stack slots would manufacture uninitialized inputs.
internal static class NativeStackCallArguments
{
    internal static void Capture(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, int> stackStates)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.AppContext.InstructionSet is not X86InstructionSet) return;
        var graph = method.ControlFlowGraph!;
        var instructions = graph.Instructions.ToArray();
        if (!instructions.Any(IsCapturableCall)
            || instructions.Any(instruction => instruction.OpCode == OpCode.Invalid
                || (instruction.OpCode == OpCode.NotImplemented && NotImplementedMayTouchStack(instruction)))) return;
        foreach (var block in graph.Blocks)
        {
            for (var idx = 0; idx < block.Instructions.Count; idx++)
            {
                var ins = block.Instructions[idx];
                if (ins.Operands.Any(EscapesRsp) && !IsSafeEpilogueRspRestore(block, idx))
                    return;
            }
        }

        // Collect all addressed stack-frame offsets (from AddressOf(StackOffset)).
        // An outgoing stack argument slot [absolute, absolute + 8) can be captured safely
        // as long as no taken stack address points at or below absolute + 7 (disjoint from
        // local variables) and no indirect memory store intervenes between the slot write and call.
        var addressedOffsets = new HashSet<long>();
        foreach (var ins in instructions)
        {
            foreach (var op in ins.Operands)
            {
                if (op is AddressOf { Target: StackOffset addrSlot })
                {
                    if (!stackStates.TryGetValue(ins, out var st)) return;
                    addressedOffsets.Add((long)addrSlot.Offset + st);
                }
            }
        }

        var convention = method.AppContext.InstructionSet.CallingConventionResolver!;
        var homes = new Dictionary<Instruction, (Block Block, int Index)>();
        foreach (var block in graph.Blocks)
            for (var idx = 0; idx < block.Instructions.Count; idx++)
                homes[block.Instructions[idx]] = (block, idx);

        foreach (var call in instructions)
        {
            if (!IsCapturableCall(call) || call.IsNonReturning || call.HasNativeReturnBuffer || call.NativeStackArgumentOffsets != null
                || !stackStates.TryGetValue(call, out var atCall) || !convention.HasRawArgumentLayout(call, method.AppContext)) continue;

            // Collect candidate outgoing stack offsets ONLY from call-free backward-reachable writes
            // (avoiding O(calls * allWrites) blowup on giant methods like Protobuf reflection .cctors).
            var candidateOffsets = CollectLocalWriteOffsets(call, atCall);
            if (candidateOffsets.Count == 0) continue;

            var provenSlots = new List<(int Offset, StackOffset Slot)>();
            var max64Offset = -1;
            foreach (var offset in candidateOffsets.OrderBy(o => o))
            {
                var absolute = atCall + offset;
                if (addressedOffsets.Any(addr => addr <= absolute + 7)) continue;
                if (Proven(call, absolute) is { } slot)
                {
                    slot.Offset = (int)offset;
                    provenSlots.Add(((int)offset, slot));
                    if (slot.WidthBits == 64 && (int)offset > max64Offset)
                        max64Offset = (int)offset;
                }
            }
            var captured = new List<int>(); var capturedWidths = new List<int>(); var values = new List<IOperand>();
            foreach (var (off, slot) in provenSlots)
            {
                // Only capture narrow (8/16/32-bit) outgoing stack slots when a higher-offset 64-bit
                // stack slot (e.g. trailing hidden MethodInfo*) is also proven at the same call site.
                if (slot.WidthBits < 64 && off >= max64Offset) continue;
                captured.Add(off);
                capturedWidths.Add(slot.WidthBits);
                values.Add(slot);
            }
            if (captured.Count == 0) continue;
            call.NativeStackArgumentOffsets = captured;
            call.NativeStackArgumentWidths = capturedWidths;
            call.AddOperands(values);
        }

        HashSet<long> CollectLocalWriteOffsets(Instruction call, int atCall)
        {
            var foundOffsets = new HashSet<long>();
            var (startBlock, startIdx) = homes[call];
            var pending = new Stack<(Block Block, int End)>();
            pending.Push((startBlock, startIdx));
            var visited = new HashSet<(Block, int)>();
            while (pending.Count != 0 && visited.Count < 128)
            {
                var (block, end) = pending.Pop();
                if (!visited.Add((block, end))) continue;
                var hitBarrier = false;
                for (var index = end - 1; index >= 0; index--)
                {
                    var ins = block.Instructions[index];
                    if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.NotImplemented)
                    { hitBarrier = true; break; }
                    if (addressedOffsets.Count > 0 && (ins.Destination is MemoryOperand
                        || ins.OpCode is OpCode.CompareExchange or OpCode.AtomicOr))
                    { hitBarrier = true; break; }
                    if (ins is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 8 or 16 or 32 or 64 } ws, _] }
                        && stackStates.TryGetValue(ins, out var st))
                    {
                        var off = (long)ws.Offset + st - atCall;
                        if (off >= 0x20 && off <= int.MaxValue && off % 8 == 0 && atCall + off >= atCall && atCall + off + 8 <= 0)
                            foundOffsets.Add(off);
                    }
                }
                if (hitBarrier) continue;
                foreach (var pred in block.Predecessors)
                    pending.Push((pred, pred.Instructions.Count));
            }
            return foundOffsets;
        }

        StackOffset? Proven(Instruction call, long absolute)
        {
            StackOffset? result = null;
            var (startBlock, startIdx) = homes[call];
            var pending = new Stack<(Block Block, int End)>();
            pending.Push((startBlock, startIdx));
            var visited = new HashSet<(Block, int)>();
            while (pending.Count != 0)
            {
                if (visited.Count > 256) return null;
                var (block, end) = pending.Pop();
                if (!visited.Add((block, end))) continue;
                var found = false;
                for (var index = end - 1; index >= 0; index--)
                {
                    var instruction = block.Instructions[index];
                    // A previous native callee can overwrite its incoming stack
                    // arguments. A later call needs a fresh proven definition.
                    if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.NotImplemented) return null;
                    // When stack addresses exist in the method, an intervening indirect memory
                    // store could write through a stack alias, so stop conservatively.
                    if (addressedOffsets.Count > 0 && (instruction.Destination is MemoryOperand
                        || instruction.OpCode is OpCode.CompareExchange or OpCode.AtomicOr)) return null;
                    if (instruction.Destination is not StackOffset written) continue;
                    if (!stackStates.TryGetValue(instruction, out var state) || written.WidthBits <= 0) return null;
                    var start = (long)written.Offset + state;
                    if (start >= absolute + 8 || start + (written.WidthBits + 7) / 8 <= absolute) continue;
                    if (instruction.OpCode != OpCode.Move || start != absolute
                        || written.WidthBits is not (8 or 16 or 32 or 64)
                        || written.SignExtend || written.ClearUpper32 || written.RequiredAlignment != 0) return null;
                    if (result is { } existing && (existing.IsFloatingPoint != written.IsFloatingPoint || existing.WidthBits != written.WidthBits)) return null;
                    result = written; found = true; break;
                }
                if (found) continue;
                if (block.Predecessors.Count == 0) return null;
                foreach (var predecessor in block.Predecessors) pending.Push((predecessor, predecessor.Instructions.Count));
            }
            return result;
        }
    }

    private static bool IsCapturableCall(Instruction instruction) => instruction.OpCode == OpCode.IndirectCall
        || instruction.OpCode is OpCode.Call or OpCode.CallVoid && instruction.Operands is [Immediate { UnsignedValue: not 0 }, ..];

    private static bool NotImplementedMayTouchStack(Instruction instruction)
    {
        if (instruction.Operands.Count == 0 || instruction.Operands[0] is not StringLiteral { Value: { } text })
            return true;
        return text.IndexOf("rsp", System.StringComparison.OrdinalIgnoreCase) >= 0
            || text.IndexOf("esp", System.StringComparison.OrdinalIgnoreCase) >= 0
            || text.IndexOf("push", System.StringComparison.OrdinalIgnoreCase) >= 0
            || text.IndexOf("pop", System.StringComparison.OrdinalIgnoreCase) >= 0
            || text.IndexOf("leave", System.StringComparison.OrdinalIgnoreCase) >= 0
            || text.IndexOf("enter", System.StringComparison.OrdinalIgnoreCase) >= 0;
    }

    // Win64 MSVC epilogue `lea r11, [rsp+N]; ...; mov rsp, r11; pop ...; ret/jmp`.
    private static bool IsSafeEpilogueRspRestore(Block block, int idx)
    {
        var ins = block.Instructions[idx];
        if (ins is not { OpCode: OpCode.Move, Operands: [Register { Name: "rsp" }, Register src] })
            return false;
        // Verify `src` was loaded from `AddressOf(StackOffset)` earlier in the same block with no intervening calls.
        var foundBase = false;
        for (var k = idx - 1; k >= 0; k--)
        {
            var prev = block.Instructions[k];
            if (prev.IsCall || prev.OpCode == OpCode.IndirectCall) return false;
            if (prev.Destination is Register d && d.Number == src.Number)
            {
                foundBase = prev is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: StackOffset }] };
                break;
            }
        }
        if (!foundBase) return false;
        // Verify only epilogue unwind instructions (no calls, no memory stores) follow before exiting the block.
        for (var k = idx + 1; k < block.Instructions.Count; k++)
        {
            var post = block.Instructions[k];
            if (post.OpCode is OpCode.Nop or OpCode.ShiftStack or OpCode.Return or OpCode.IndirectJump) continue;
            if (post.OpCode == OpCode.Move && post.Operands is [Register, StackOffset or Register]) continue;
            if (post.OpCode is OpCode.CallVoid or OpCode.Call && k == block.Instructions.Count - 1) continue;
            return false;
        }
        return true;
    }

    private static bool EscapesRsp(IOperand operand) => operand switch
    {
        Register { Name: "rsp" } => true,
        AddressOf { Target: StackOffset } => false,
        AddressOf address => EscapesRsp(address.Target),
        MemoryOperand memory => memory.Base != null && EscapesRsp(memory.Base) || memory.Index != null && EscapesRsp(memory.Index),
        _ => false,
    };
}
