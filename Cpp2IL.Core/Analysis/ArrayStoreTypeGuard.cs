using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// A native unchecked reference store may become stelem.ref only when every
// incoming path proves null or a successful test of this array's actual element type.
internal static class ArrayStoreTypeGuard
{
    internal static bool IsProven(MethodAnalysisContext method, Instruction store, LocalVariable array, IOperand value)
    {
        if (array.Type is not SzArrayTypeAnalysisContext { ElementType: var elementType } || !ManagedReference(elementType)
            || value is not StringLiteral && (value is not LocalVariable { Type: { } valueType } || !ManagedReference(valueType))) return false;
        var graph = method.ControlFlowGraph!;
        var locations = graph.Blocks.SelectMany(block => block.Instructions.Select((instruction, index) => (instruction, block, index)))
            .ToDictionary(entry => entry.instruction, entry => (entry.block, entry.index));
        if (!locations.TryGetValue(store, out var destination)) return false;
        var dominators = new DominatorInfo(graph);
        if (!dominators.Dominates(graph.EntryBlock, destination.block)) return false;
        var definitions = graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single());
        var multiple = new HashSet<LocalVariable>(graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).Where(group => group.Count() != 1).Select(group => group.Key));
        var addressed = new HashSet<LocalVariable>(graph.Instructions.SelectMany(instruction => instruction.Operands).OfType<AddressOf>()
            .Select(address => address.Target).OfType<LocalVariable>());
        bool Before(Instruction definition, Instruction use) => locations.TryGetValue(definition, out var from)
            && locations.TryGetValue(use, out var to) && dominators.Dominates(from.block, to.block)
            && (from.block != to.block || from.index < to.index);
        IOperand? Root(IOperand operand, Instruction use)
        {
            var seen = new HashSet<LocalVariable>();
            while (operand is LocalVariable local)
            {
                if (!seen.Add(local) || multiple.Contains(local) || addressed.Contains(local)) return null;
                if (!definitions.TryGetValue(local, out var definition))
                    return local.ParameterIndex >= 0 || local.IsThis ? local : null;
                if (!Before(definition, use)) return null;
                if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable or Immediate or StringLiteral] }) return local;
                operand = definition.Operands[1]; use = definition;
            }
            return operand is Immediate or StringLiteral ? operand : null;
        }
        var arrayRoot = Root(array, store);
        var valueRoot = Root(value, store);
        if (arrayRoot == null || valueRoot == null) return false;
        bool Same(IOperand? first, IOperand? second) => first != null && second != null
            && (ReferenceEquals(first, second) || first is Immediate a && second is Immediate b && a.Value == b.Value
                || first is StringLiteral x && second is StringLiteral y && x.Value == y.Value);
        bool ActualElementTest(IOperand operand, Instruction use)
        {
            if (Root(operand, use) is not LocalVariable result || !definitions.TryGetValue(result, out var test)
                || test is not { OpCode: OpCode.DynamicIsInst, Operands: [_, var target, var tested] }
                || !Same(Root(tested, test), valueRoot)) return false;
            if (Root(target, test) is not LocalVariable element || !definitions.TryGetValue(element, out var elementRead)
                || elementRead is not { OpCode: OpCode.GetElementType, Operands: [_, var type] }) return false;
            if (Root(type, elementRead) is not LocalVariable runtime || !definitions.TryGetValue(runtime, out var typeRead)
                || typeRead is not { OpCode: OpCode.GetType, Operands: [_, LocalVariable source] }) return false;
            return Same(Root(source, typeRead), arrayRoot);
        }
        bool Predicate(IOperand operand, Instruction use, out IOperand tested, out bool nullWhenTrue, int depth = 0)
        {
            tested = operand; nullWhenTrue = false;
            if (depth > 8 || Root(operand, use) is not LocalVariable flag || !definitions.TryGetValue(flag, out var definition)) return false;
            if (definition is { OpCode: OpCode.Not, Operands: [LocalVariable { Type.FullName: "System.Boolean" }, LocalVariable { Type.FullName: "System.Boolean" } source] })
            {
                if (!Predicate(source, definition, out tested, out nullWhenTrue, depth + 1)) return false;
                nullWhenTrue = !nullWhenTrue; return true;
            }
            if (definition is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var first, var second] })
            {
                tested = first; if (first is Immediate { Value: 0 }) tested = second;
                else if (second is not Immediate { Value: 0 }) return false;
                nullWhenTrue = definition.OpCode == OpCode.CheckEqual; return true;
            }
            if (definition is { OpCode: OpCode.IntegerTestFlag, Operands: [_, var left, var right, Immediate width, Immediate { Value: 0 }] }
                && width.Value == method.AppContext.Binary.PointerSizeBytes * 8 && Same(Root(left, definition), Root(right, definition)))
            { tested = left; nullWhenTrue = true; return true; }
            return false;
        }
        bool ProvenEdge(Block from, Block to)
        {
            if (from.Successors.Count != 2 || from.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [var target, var condition] } branch)
                return false;
            var trueBlock = target is Block block ? block : target is Instruction instruction ? graph.FindBlockByInstruction(instruction) : null;
            if (trueBlock == null || !from.Successors.Contains(trueBlock) || !Predicate(condition, branch, out var tested, out var nullWhenTrue)) return false;
            var isNull = ReferenceEquals(to, trueBlock) == nullWhenTrue;
            return isNull && Same(Root(tested, branch), valueRoot) || !isNull && ActualElementTest(tested, branch);
        }
        // Any route that can reach the store without a qualifying edge is a counterexample.
        // This also rejects unguarded loop entries and handles separately guarded joins.
        var visited = new HashSet<Block>(); var pending = new Queue<Block>(); pending.Enqueue(graph.EntryBlock);
        while (pending.Count != 0)
        {
            var block = pending.Dequeue(); if (!visited.Add(block)) continue;
            if (ReferenceEquals(block, destination.block)) return false;
            foreach (var successor in block.Successors)
                if (!ProvenEdge(block, successor)) pending.Enqueue(successor);
        }
        return true;
    }

    private static bool ManagedReference(TypeAnalysisContext type) => !type.IsValueType
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext)
        && type.FullName is not ("System.IntPtr" or "System.UIntPtr");
}
