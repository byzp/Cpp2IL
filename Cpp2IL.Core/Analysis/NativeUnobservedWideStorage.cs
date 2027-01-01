using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A spare ABI register can retain a read of a private stack region after its
// last call argument disappears. Remove the region only when all reads are
// unused, every read byte is initialized, and no address or reference escapes.
internal static class NativeUnobservedWideStorage
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.ControlFlowGraph is not { } graph
            || method.GetExtraData<Dictionary<string, int>>(NativeStackWideSpills.SizesKey) is not { Count: > 0 } sizes)
            return false;
        var body = graph.Instructions.ToArray();
        var homes = graph.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var dominators = new DominatorInfo(graph);
        bool Before(Instruction first, Instruction second) => homes[first] == homes[second]
            ? homes[first].Instructions.IndexOf(first) < homes[second].Instructions.IndexOf(second)
            : dominators.Dominates(homes[first], homes[second]);
        var changed = false;
        foreach (var storage in method.Locals.Where(local => local.Register.IsStorage && local.ParameterIndex == null
                     && local.Type == null && sizes.ContainsKey(local.Register.Name)))
        {
            var size = sizes[storage.Register.Name];
            if (size is < 16 or > 256) continue;
            var writes = new List<(Instruction Instruction, MemoryOperand Memory)>();
            var reads = new List<(Instruction Instruction, MemoryOperand Memory)>();
            var valid = true;
            foreach (var instruction in body)
            {
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    var operand = instruction.Operands[index];
                    if (!Instruction.EnumerateOperandLocals(operand).Contains(storage)) continue;
                    if (operand is not MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0,
                            RequiredAlignment: 0, IsLocalStorage: false, IsWholeValue: false, ValueViewType: null,
                            IsFloatingPoint: false, WidthBits: 8 or 16 or 32 or 64 or 128 } memory
                        || !ReferenceEquals(receiver, storage) || memory.Addend < 0
                        || memory.Addend > size - memory.WidthBits / 8
                        || instruction.OpCode != OpCode.Move || instruction.Operands.Count != 2
                        || instruction.IsNonReturning || instruction.NativeValueProducer != null || instruction.ImplicitDefinition != null)
                    { valid = false; break; }
                    if (index == 0)
                    {
                        if (!DefinedScalar(instruction.Operands[1], memory.WidthBits)) { valid = false; break; }
                        writes.Add((instruction, memory));
                    }
                    else
                    {
                        if (memory.WidthBits != 128 || instruction.Operands[0] is not LocalVariable result
                            || result.ParameterIndex != null || result.Register.IsStorage
                            || body.Count(other => ReferenceEquals(other.Destination, result)) != 1
                            || body.Any(other => !ReferenceEquals(other, instruction) && DeadCodeEliminator.UsedLocals(other).Contains(result)))
                        { valid = false; break; }
                        reads.Add((instruction, memory));
                    }
                }
                if (!valid) break;
            }
            if (!valid || reads.Count == 0 || writes.Count == 0) continue;
            foreach (var (read, memory) in reads)
            {
                for (var offset = memory.Addend; offset < memory.Addend + memory.WidthBits / 8; offset++)
                    if (!writes.Any(write => write.Memory.Addend <= offset
                            && offset < write.Memory.Addend + write.Memory.WidthBits / 8 && Before(write.Instruction, read)))
                    { valid = false; break; }
                if (!valid) break;
            }
            if (!valid) continue;
            foreach (var instruction in writes.Select(write => write.Instruction).Concat(reads.Select(read => read.Instruction)))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }
            changed = true;
        }
        return changed;
    }

    private static bool DefinedScalar(IOperand value, int width)
    {
        if (width is not (8 or 16 or 32 or 64)) return false;
        if (value is Immediate) return true;
        if (value is not LocalVariable { Type: { IsValueType: true } type }
            || type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext) return false;
        if (NativeScalarValueLayout.Width(type) is { } scalar) return scalar * 8 >= width;
        return NativeScalarValueLayout.TryProveDefinedRange(type, 0, width / 8, out _);
    }
}
