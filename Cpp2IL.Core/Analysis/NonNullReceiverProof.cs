using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Preserve null-fault timing and prove zero reference bits on guarded paths.
// Facts refer to the current value of a local, including
// the parallel copies left by SSA destruction, rather than a global origin.
internal static class NonNullReceiverProof
{
    private sealed record Predicate(LocalVariable Value, bool IsNull);

    private sealed class State
    {
        internal readonly HashSet<LocalVariable> NonNull = [];
        internal readonly HashSet<LocalVariable> Null = [];
        internal readonly Dictionary<LocalVariable, Predicate> Predicates = [];
        internal State Copy()
        {
            var result = new State(); result.NonNull.UnionWith(NonNull);
            result.Null.UnionWith(Null);
            foreach (var pair in Predicates) result.Predicates.Add(pair.Key, pair.Value);
            return result;
        }
        internal bool Same(State other) => NonNull.SetEquals(other.NonNull) && Null.SetEquals(other.Null) && Predicates.Count == other.Predicates.Count
            && Predicates.All(pair => other.Predicates.TryGetValue(pair.Key, out var predicate) && pair.Value == predicate);
        internal void Intersect(State other)
        {
            NonNull.IntersectWith(other.NonNull);
            Null.IntersectWith(other.Null);
            foreach (var pair in Predicates.ToArray())
                if (!other.Predicates.TryGetValue(pair.Key, out var predicate) || pair.Value != predicate) Predicates.Remove(pair.Key);
        }
    }

    internal static bool Prove(MethodAnalysisContext context, Instruction call, LocalVariable receiver)
        => ProveValue(context, call, receiver, false);

    internal static bool ProveNull(MethodAnalysisContext context, Instruction instruction, LocalVariable value)
        => ProveValue(context, instruction, value, true);

    private static bool ProveValue(MethodAnalysisContext context, Instruction call, LocalVariable receiver, bool proveNull)
    {
        var graph = context.ControlFlowGraph!;
        if (!IsReference(receiver)) return false;
        var escaped = new HashSet<LocalVariable>(graph.Instructions.SelectMany(instruction => instruction.Operands)
            .OfType<AddressOf>().Select(address => address.Target).OfType<LocalVariable>());
        if (escaped.Contains(receiver)) return false;
        var outputs = new Dictionary<Block, State>();
        var queue = new Queue<Block>(); queue.Enqueue(graph.EntryBlock);
        var queued = new HashSet<Block> { graph.EntryBlock };
        var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) return false;
            var block = queue.Dequeue(); queued.Remove(block);
            var state = Input(block);
            foreach (var instruction in block.Instructions) Transfer(instruction, state);
            if (outputs.TryGetValue(block, out var old) && state.Same(old)) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        var at = graph.FindBlockByInstruction(call);
        if (at == null || !outputs.ContainsKey(at)) return false;
        var before = Input(at);
        foreach (var instruction in at.Instructions)
        {
            if (ReferenceEquals(instruction, call)) return (proveNull ? before.Null : before.NonNull).Contains(receiver);
            Transfer(instruction, before);
        }
        return false;

        State Input(Block block)
        {
            if (block == graph.EntryBlock) return new State();
            State? merged = null;
            foreach (var predecessor in block.Predecessors)
            {
                if (!outputs.TryGetValue(predecessor, out var output)) continue;
                var edge = output.Copy();
                if (predecessor.Successors.Count == 2
                    && predecessor.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump, Operands: [var destination, LocalVariable condition] }
                    && edge.Predicates.TryGetValue(condition, out var predicate))
                {
                    var target = destination is Block direct ? direct : destination is Instruction instruction ? graph.FindBlockByInstruction(instruction) : null;
                    if (target != null && predecessor.Successors.Contains(target))
                    {
                        if ((target == block) != predicate.IsNull)
                        {
                            edge.NonNull.Add(predicate.Value); edge.Null.Remove(predicate.Value);
                        }
                        else
                        {
                            edge.Null.Add(predicate.Value); edge.NonNull.Remove(predicate.Value);
                        }
                    }
                }
                if (merged == null) merged = edge;
                else merged.Intersect(edge);
            }
            return merged ?? new State();
        }

        void Transfer(Instruction instruction, State state)
        {
            var destination = instruction.Destination as LocalVariable;
            var nonNull = instruction switch
            {
                { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } => state.NonNull.Contains(source),
                { OpCode: OpCode.Move, Operands: [_, StringLiteral] } => true,
                { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext allocated] }
                    when ObjectAllocationRecovery.CanAllocate(allocated, context) => true,
                { OpCode: OpCode.CastClass, Operands: [_, _, LocalVariable source] } => state.NonNull.Contains(source),
                _ => false,
            };
            var predicate = PredicateFor(instruction, state);
            var isNull = instruction switch
            {
                { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] } => true,
                { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } => state.Null.Contains(source),
                { OpCode: OpCode.CastClass, Operands: [_, _, LocalVariable source] } => state.Null.Contains(source),
                _ => false,
            };
            if (destination != null)
            {
                state.NonNull.Remove(destination); state.Null.Remove(destination); state.Predicates.Remove(destination);
                // A saved comparison describes the old receiver value. It
                // cannot establish a fact after that local is overwritten.
                foreach (var pair in state.Predicates.Where(pair => ReferenceEquals(pair.Value.Value, destination)).ToArray())
                    state.Predicates.Remove(pair.Key);
                if (!escaped.Contains(destination))
                {
                    if (nonNull && IsReference(destination)) state.NonNull.Add(destination);
                    if (isNull && IsReference(destination)) state.Null.Add(destination);
                    if (predicate != null && !ReferenceEquals(predicate.Value, destination)) state.Predicates[destination] = predicate;
                }
            }
            if (instruction is { OpCode: OpCode.NullCheck, Operands: [LocalVariable checkedValue] }
                && IsReference(checkedValue) && !escaped.Contains(checkedValue))
            {
                state.NonNull.Add(checkedValue); state.Null.Remove(checkedValue);
            }
            if (instruction is { OpCode: OpCode.Move, Operands: [_, FieldReference { Field.IsStatic: false, Local: LocalVariable owner }] }
                && !ReferenceEquals(destination, owner) && IsReference(owner) && !escaped.Contains(owner))
            {
                state.NonNull.Add(owner); state.Null.Remove(owner);
            }
        }

        Predicate? PredicateFor(Instruction instruction, State state)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }
                && state.Predicates.TryGetValue(copied, out var copy)) return copy;
            if (instruction is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] }
                && state.Predicates.TryGetValue(inner, out var inverted)) return inverted with { IsNull = !inverted.IsNull };
            if (instruction is { OpCode: OpCode.IntegerTestFlag, Operands: [_, LocalVariable left, LocalVariable right, Immediate width, Immediate { Value: (int)IntegerFlag.Zero }] }
                && width.Value == context.AppContext.Binary.PointerSizeBytes * 8 && ReferenceEquals(left, right)
                && IsReference(left) && !escaped.Contains(left)) return new Predicate(left, true);
            if (instruction is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var a, var b, Immediate comparisonWidth, Immediate { Value: (int)IntegerFlag.Zero }] }
                && comparisonWidth.Value == context.AppContext.Binary.PointerSizeBytes * 8) return ZeroComparison(a, b, true);
            if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var comparedLeft, var comparedRight] })
            {
                var equal = instruction.OpCode == OpCode.CheckEqual;
                var compared = comparedLeft is Immediate ? comparedRight : comparedLeft;
                var constant = comparedLeft is Immediate ? comparedLeft : comparedRight;
                if (compared is LocalVariable { Type.FullName: "System.Boolean" } flag
                    && constant is Immediate { Value: 0 or 1 } boolean && state.Predicates.TryGetValue(flag, out var saved))
                    return (boolean.Value == 1) == equal ? saved : saved with { IsNull = !saved.IsNull };
                return ZeroComparison(comparedLeft, comparedRight, equal);
            }
            return null;
        }

        Predicate? ZeroComparison(IOperand left, IOperand right, bool isNull)
        {
            var value = right is Immediate { Value: 0 } ? left as LocalVariable : left is Immediate { Value: 0 } ? right as LocalVariable : null;
            return value != null && IsReference(value) && !escaped.Contains(value) ? new Predicate(value, isNull) : null;
        }
    }

    private static bool IsReference(LocalVariable value) => value.Type is GenericParameterTypeAnalysisContext parameter
        ? IsReferenceParameter(parameter, []) : value.Type is { IsValueType: false }
        and not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);

    private static bool IsReferenceParameter(GenericParameterTypeAnalysisContext parameter, HashSet<GenericParameterTypeAnalysisContext> visited)
    {
        if ((parameter.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0 || !visited.Add(parameter)) return false;
        if ((parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0) return true;
        return parameter.ConstraintTypes.Any(constraint => constraint is GenericParameterTypeAnalysisContext parent
            ? IsReferenceParameter(parent, visited) : IsReferenceClass(constraint));
    }

    private static bool IsReferenceClass(TypeAnalysisContext type) => type is GenericInstanceTypeAnalysisContext generic
        ? IsReferenceClass(generic.GenericType)
        : type is not ReferencedTypeAnalysisContext && !type.IsValueType && !type.IsInterface
            && !(type.Namespace == "System" && type.Name is "Object" or "ValueType" or "Enum");
}
