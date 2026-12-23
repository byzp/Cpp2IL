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
                || instruction.Operands.Any(Escapes))) return;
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
                if (Proven(call, atCall + offset) is { } slot)
                {
                    slot.Offset = (int)offset;
                    captured.Add((int)offset); values.Add(slot);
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

    private static bool Escapes(IOperand operand) => operand switch
    {
        Register { Name: "rsp" } => true,
        AddressOf { Target: StackOffset } => true,
        AddressOf address => Escapes(address.Target),
        MemoryOperand memory => memory.Base != null && Escapes(memory.Base) || memory.Index != null && Escapes(memory.Index),
        _ => false,
    };
}
