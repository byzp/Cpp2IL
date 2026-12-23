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
            || instructions.Any(instruction => instruction.OpCode is OpCode.NotImplemented or OpCode.Invalid
                || instruction.Operands.Any(EscapesRsp))) return;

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
        var homes = graph.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var writes = instructions.Where(instruction => instruction is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 64 }, _] }
            && stackStates.ContainsKey(instruction)).ToArray();
        foreach (var call in instructions)
        {
            if (!IsCapturableCall(call) || call.IsNonReturning || call.HasNativeReturnBuffer || call.NativeStackArgumentOffsets != null
                || !stackStates.TryGetValue(call, out var atCall) || !convention.HasRawArgumentLayout(call, method.AppContext)) continue;
            var offsets = writes.Select(write => (long)((StackOffset)write.Operands[0]).Offset + stackStates[write] - atCall)
                .Where(offset => offset >= 0x20 && offset <= int.MaxValue && offset % 8 == 0 && atCall + offset >= atCall && atCall + offset + 8 <= 0)
                .Distinct().OrderBy(offset => offset).ToArray();
            var captured = new List<int>(); var values = new List<IOperand>();
            foreach (var offset in offsets)
            {
                var absolute = atCall + offset;
                if (addressedOffsets.Any(addr => addr <= absolute + 7)) continue;
                if (Proven(call, absolute) is { } slot)
                {
                    slot.Offset = (int)offset;
                    captured.Add((int)offset); values.Add(slot);
                }
            }
            if (captured.Count == 0) continue;
            call.NativeStackArgumentOffsets = captured;
            call.AddOperands(values);
        }

        StackOffset? Proven(Instruction call, long absolute)
        {
            StackOffset? result = null;
            var pending = new Stack<(Block Block, int End)>();
            pending.Push((homes[call], homes[call].Instructions.IndexOf(call)));
            var visited = new HashSet<(Block, int)>();
            while (pending.Count != 0)
            {
                var (block, end) = pending.Pop();
                if (!visited.Add((block, end))) continue;
                var found = false;
                for (var index = end - 1; index >= 0; index--)
                {
                    var instruction = block.Instructions[index];
                    // A previous native callee can overwrite its incoming stack
                    // arguments. A later call needs a fresh proven definition.
                    if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.IndirectJump) return null;
                    // When stack addresses exist in the method, an intervening indirect memory
                    // store could write through a stack alias, so stop conservatively.
                    if (addressedOffsets.Count > 0 && (instruction.Destination is MemoryOperand
                        || instruction.OpCode is OpCode.CompareExchange or OpCode.AtomicOr)) return null;
                    if (instruction.Destination is not StackOffset written) continue;
                    if (!stackStates.TryGetValue(instruction, out var state) || written.WidthBits <= 0) return null;
                    var start = (long)written.Offset + state;
                    if (start >= absolute + 8 || start + (written.WidthBits + 7) / 8 <= absolute) continue;
                    if (instruction.OpCode != OpCode.Move || start != absolute || written.WidthBits != 64
                        || written.SignExtend || written.ClearUpper32 || written.RequiredAlignment != 0) return null;
                    if (result is { } existing && existing.IsFloatingPoint != written.IsFloatingPoint) return null;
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

    private static bool EscapesRsp(IOperand operand) => operand switch
    {
        Register { Name: "rsp" } => true,
        AddressOf { Target: StackOffset } => false,
        AddressOf address => EscapesRsp(address.Target),
        MemoryOperand memory => memory.Base != null && EscapesRsp(memory.Base) || memory.Index != null && EscapesRsp(memory.Index),
        _ => false,
    };
}
