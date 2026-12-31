using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Native inlining can initialize a readonly reference field without a .ctor
// call. Preserve that store only while its allocated object has not escaped.
internal static class NativeFreshObjectInitialization
{
    internal static bool IsUnescaped(MethodAnalysisContext method, Instruction store, FieldReference field)
    {
        var graph = method.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(graph.Instructions);
        var root = field.Local;
        var seen = new HashSet<LocalVariable>();
        Instruction? allocation = null;
        while (seen.Add(root) && definitions.TryGetValue(root, out var definition))
        {
            if (definition is { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext { IsValueType: false } allocated] }
                && NativeMethodInfoDispatchRecovery.IsReferenceAssignableTo(allocated, field.Field.DeclaringType))
            { allocation = definition; break; }
            if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) return false;
            root = copied;
        }
        if (allocation == null) return false;
        var aliases = new HashSet<LocalVariable> { root };
        bool changed;
        do
        {
            changed = false;
            foreach (var definition in definitions.Values)
                if (definition is { OpCode: OpCode.Move, Operands: [LocalVariable alias, LocalVariable source] }
                    && !alias.IsThis && alias.ParameterIndex == null && !alias.Register.IsStorage && aliases.Contains(source))
                    changed |= aliases.Add(alias);
        } while (changed);
        if (!aliases.Contains(field.Local)) return false;

        var allocationBlock = graph.FindBlockByInstruction(allocation)!;
        var storeBlock = graph.FindBlockByInstruction(store)!;
        var allocationIndex = allocationBlock.Instructions.IndexOf(allocation);
        var storeIndex = storeBlock.Instructions.IndexOf(store);
        var dominance = new DominatorInfo(graph);
        if (allocationBlock == storeBlock ? allocationIndex >= storeIndex : !dominance.Dominates(allocationBlock, storeBlock))
            return false;
        var pending = new Queue<(Block Block, int End)>();
        var visited = new HashSet<(Block Block, int End)>();
        pending.Enqueue((storeBlock, storeIndex));
        while (pending.Count != 0)
        {
            var (block, end) = pending.Dequeue();
            if (!visited.Add((block, end))) continue;
            var begin = block == allocationBlock ? allocationIndex + 1 : 0;
            for (var index = begin; index < end; index++)
            {
                var instruction = block.Instructions[index];
                if (!instruction.Operands.SelectMany(operand => Instruction.EnumerateOperandLocals(operand)).Any(aliases.Contains)) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable alias, LocalVariable source] }
                    && aliases.Contains(alias) && aliases.Contains(source)) continue;
                if (instruction is { OpCode: OpCode.NullCheck, Operands: [LocalVariable checkedValue] }
                    && aliases.Contains(checkedValue)) continue;
                if (instruction is { OpCode: OpCode.IntegerTestFlag, Operands: [_, LocalVariable left, LocalVariable right,
                        Immediate { Value: 64 }, _] } && aliases.Contains(left) && left == right) continue;
                if (instruction is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, LocalVariable compared, Immediate { Value: 0 },
                        Immediate { Value: 64 }, _] } && aliases.Contains(compared)) continue;
                return false;
            }
            if (block == allocationBlock) continue;
            foreach (var predecessor in block.Predecessors)
                pending.Enqueue((predecessor, predecessor.Instructions.Count));
        }
        return true;
    }
}
