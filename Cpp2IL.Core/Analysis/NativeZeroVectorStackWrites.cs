using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A complete zero-vector store writes both scalar stack words. Keep both
// definitions before SSA assigns different identities to their byte offsets.
internal static class NativeZeroVectorStackWrites
{
    internal static void Bind(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, int> depths)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.AppContext.InstructionSet is not X86InstructionSet) return;
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions.ToArray();
        if (!instructions.Any(instruction => instruction is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 128 }, _] })
            || instructions.Any(instruction => instruction.OpCode is OpCode.NotImplemented or OpCode.Invalid)) return;
        // Collect per-slot escaped offsets instead of aborting the whole method when an unrelated stack slot escapes.
        var escapedOffsets = new HashSet<int>();
        foreach (var op in instructions.SelectMany(instruction => instruction.Operands))
        {
            if (op is AddressOf { Target: StackOffset ao })
                escapedOffsets.Add(ao.Offset);
            else if (Escapes(op))
                return;
        }

        // A previous callee could have retained a pointer into its stack
        // arguments. Admit only an acyclic path with no earlier call.
        var indegrees = cfg.Blocks.ToDictionary(block => block, block => block.Predecessors.Count);
        var pending = new Queue<Block>(cfg.Blocks.Where(block => indegrees[block] == 0));
        var order = new List<Block>();
        while (pending.Count != 0)
        {
            var block = pending.Dequeue(); order.Add(block);
            foreach (var successor in block.Successors)
                if (--indegrees[successor] == 0) pending.Enqueue(successor);
        }
        if (order.Count != cfg.Blocks.Count) return;
        var outputs = new Dictionary<Block, HashSet<int>>();
        var words = new HashSet<int>();
        foreach (var block in order)
        {
            var state = block.Predecessors.Count == 0 ? new HashSet<int>() : new HashSet<int>(outputs[block.Predecessors[0]]);
            foreach (var predecessor in block.Predecessors.Skip(1)) state.IntersectWith(outputs[predecessor]);
            foreach (var instruction in block.Instructions.ToArray())
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 128, RequiredAlignment: 0,
                            SignExtend: false, ClearUpper32: false } slot, var source] }
                    && (source is VectorZeroLiteral || source is Register register && state.Contains(register.Number))
                    && depths.TryGetValue(instruction, out var depth) && slot.Offset < 0 && slot.Offset >= depth
                    && (long)slot.Offset + 16 <= 0
                    && !escapedOffsets.Any(esc => esc >= slot.Offset && esc < (long)slot.Offset + 16)
                    // A native callee can change its incoming stack arguments.
                    // Splitting the store must not make later reads reuse old values, and no earlier call
                    // may have received a pointer into this slot (already ruled out by escapedOffsets).
                    && !instructions.Any(call => call.Index > instruction.Index
                        && (call.IsCall || call.OpCode is OpCode.IndirectCall or OpCode.IndirectJump)
                        && instructions.Any(later => later.Index > call.Index && later.Operands.OfType<StackOffset>().Any(access =>
                            access.Offset < (long)slot.Offset + 16 && (long)access.Offset + System.Math.Max(1, (access.WidthBits + 7) / 8) > slot.Offset))))
                {
                    var index = block.Instructions.IndexOf(instruction);
                    for (var word = 0; word < 2; word++)
                    {
                        words.Add(slot.Offset + word * 8);
                        var writtenWord = new StackOffset(slot.Offset + word * 8) { WidthBits = 64, IsFloatingPoint = true };
                        if (word == 0) instruction.SetOperands(writtenWord, new DoubleLiteral(0));
                        else block.Instructions.Insert(index + word, new Instruction(instruction.Index, OpCode.Move,
                            writtenWord, new DoubleLiteral(0)));
                    }
                }
                // A scalar MOVSS/MOVSD copy is not a full-vector definition.
                // Only the explicit complete zero literal establishes this fact.
                if (instruction.Destination is Register destination)
                {
                    state.Remove(destination.Number);
                    if (instruction is { OpCode: OpCode.Move, Operands: [_, VectorZeroLiteral] }) state.Add(destination.Number);
                }
                if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall) state.Clear();
            }
            outputs[block] = state;
        }
        // The calling convention supplies offsets before types are resolved.
        // A known Double parameter also supplies the exact eight-byte read.
        foreach (var instruction in cfg.Instructions)
        {
            if (!instruction.IsCall) continue;
            var target = instruction.Operands[0] switch
            {
                MethodAnalysisContext resolved => resolved,
                Immediate address when method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var targets)
                    && targets.Count == 1 => targets[0],
                _ => null,
            };
            if (target == null || instruction.HasNativeReturnBuffer || instruction.NativeArgumentRegisters != null) continue;
            var first = (instruction.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            for (var index = 0; index < target.Parameters.Count && first + index < instruction.Operands.Count; index++)
                if (target.Parameters[index].ParameterType.FullName == "System.Double"
                    && instruction.Operands[first + index] is StackOffset { WidthBits: 0 } slot && words.Contains(slot.Offset))
                {
                    slot.WidthBits = 64; slot.IsFloatingPoint = true;
                    instruction.SetOperand(first + index, slot);
                }
        }
    }

    private static bool Escapes(IOperand operand) => operand switch
    {
        Register { Name: "rsp" } => true,
        AddressOf { Target: StackOffset } => true,
        AddressOf address => Escapes(address.Target),
        MemoryOperand memory => memory.Base != null && Escapes(memory.Base) || memory.Index != null && Escapes(memory.Index),
        _ => false,
    };
}
