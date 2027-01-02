using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Facts describe current values after SSA destruction. In particular, the
// signed and unsigned copies of a loop index can share its low 32 bits.
internal sealed class ArrayIndexProof
{
    private sealed record Predicate(LocalVariable Array, LocalVariable Index, bool InBounds);
    private sealed class State
    {
        internal readonly HashSet<(LocalVariable Array, LocalVariable Index)> Bounds = [];
        internal readonly HashSet<(LocalVariable Left, LocalVariable Right)> Equal = [];
        internal readonly HashSet<LocalVariable> Narrow = [];
        internal readonly Dictionary<LocalVariable, uint> Constants = [];
        internal readonly Dictionary<LocalVariable, LocalVariable> Lengths = [];
        internal readonly Dictionary<LocalVariable, Predicate> Predicates = [];
        internal readonly Dictionary<LocalVariable, uint> MinimumLengths = [];

        internal State Copy()
        {
            var copy = new State(); copy.Bounds.UnionWith(Bounds); copy.Equal.UnionWith(Equal); copy.Narrow.UnionWith(Narrow);
            foreach (var pair in Constants) copy.Constants.Add(pair.Key, pair.Value);
            foreach (var pair in Lengths) copy.Lengths.Add(pair.Key, pair.Value);
            foreach (var pair in Predicates) copy.Predicates.Add(pair.Key, pair.Value);
            foreach (var pair in MinimumLengths) copy.MinimumLengths.Add(pair.Key, pair.Value);
            return copy;
        }
        internal bool Same(State other) => Bounds.SetEquals(other.Bounds) && Equal.SetEquals(other.Equal) && Narrow.SetEquals(other.Narrow)
            && SameMap(Constants, other.Constants) && SameMap(Lengths, other.Lengths) && SameMap(Predicates, other.Predicates)
            && SameMap(MinimumLengths, other.MinimumLengths);
        private static bool SameMap<T>(Dictionary<LocalVariable, T> first, Dictionary<LocalVariable, T> second) =>
            first.Count == second.Count && first.All(pair => second.TryGetValue(pair.Key, out var value) && EqualityComparer<T>.Default.Equals(pair.Value, value));
        internal void Intersect(State other)
        {
            Bounds.IntersectWith(other.Bounds); Equal.IntersectWith(other.Equal); Narrow.IntersectWith(other.Narrow);
            IntersectMap(Constants, other.Constants); IntersectMap(Lengths, other.Lengths); IntersectMap(Predicates, other.Predicates);
            foreach (var pair in MinimumLengths.ToArray())
                if (other.MinimumLengths.TryGetValue(pair.Key, out var length)) MinimumLengths[pair.Key] = System.Math.Min(pair.Value, length);
                else MinimumLengths.Remove(pair.Key);
        }
        private static void IntersectMap<T>(Dictionary<LocalVariable, T> first, Dictionary<LocalVariable, T> second)
        {
            foreach (var pair in first.ToArray())
                if (!second.TryGetValue(pair.Key, out var value) || !EqualityComparer<T>.Default.Equals(pair.Value, value)) first.Remove(pair.Key);
        }
        internal LocalVariable[] Aliases(LocalVariable local) => Equal.Where(pair => ReferenceEquals(pair.Left, local)).Select(pair => pair.Right).Append(local).ToArray();
        internal void AddBound(LocalVariable array, LocalVariable index)
        {
            foreach (var a in Aliases(array)) foreach (var i in Aliases(index)) Bounds.Add((a, i));
        }
        internal void Forget(LocalVariable destination)
        {
            Bounds.RemoveWhere(pair => ReferenceEquals(pair.Array, destination) || ReferenceEquals(pair.Index, destination));
            Equal.RemoveWhere(pair => ReferenceEquals(pair.Left, destination) || ReferenceEquals(pair.Right, destination));
            Narrow.Remove(destination); Constants.Remove(destination); Lengths.Remove(destination); Predicates.Remove(destination); MinimumLengths.Remove(destination);
            foreach (var pair in Lengths.Where(pair => ReferenceEquals(pair.Value, destination)).ToArray()) Lengths.Remove(pair.Key);
            foreach (var pair in Predicates.Where(pair => ReferenceEquals(pair.Value.Array, destination) || ReferenceEquals(pair.Value.Index, destination)).ToArray()) Predicates.Remove(pair.Key);
        }
    }

    private readonly ISILControlFlowGraph graph;
    private readonly Dictionary<Block, State> outputs = [];
    private readonly HashSet<LocalVariable> addressed;
    private bool complete;

    internal ArrayIndexProof(MethodAnalysisContext method)
    {
        graph = method.ControlFlowGraph!;
        addressed = new HashSet<LocalVariable>(graph.Instructions.SelectMany(instruction => instruction.Operands)
            .OfType<AddressOf>().Select(address => address.Target).OfType<LocalVariable>());
        var pending = new Queue<Block>(); pending.Enqueue(graph.EntryBlock);
        var queued = new HashSet<Block> { graph.EntryBlock };
        var visits = 0;
        while (pending.Count != 0)
        {
            if (++visits > 50000) return;
            var block = pending.Dequeue(); queued.Remove(block);
            var state = Input(block);
            foreach (var instruction in block.Instructions) Transfer(instruction, state);
            if (outputs.TryGetValue(block, out var previous) && state.Same(previous)) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) pending.Enqueue(successor);
        }
        complete = true;
    }

    internal bool At(Instruction use, LocalVariable array, IOperand index)
    {
        if (!complete || addressed.Contains(array) || graph.FindBlockByInstruction(use) is not { } block || !outputs.ContainsKey(block)) return false;
        var state = Input(block);
        foreach (var instruction in block.Instructions)
        {
            if (ReferenceEquals(instruction, use))
            {
                if (index is LocalVariable local) return Numeric(local) && !addressed.Contains(local) && state.Narrow.Contains(local) && state.Bounds.Contains((array, local));
                if (index is Immediate { Value: >= 0 and <= int.MaxValue } constant)
                    return state.MinimumLengths.TryGetValue(array, out var length) && length > constant.Value
                        || state.Constants.Any(pair => pair.Value == constant.Value && state.Bounds.Contains((array, pair.Key)));
                return false;
            }
            Transfer(instruction, state);
        }
        return false;
    }

    internal bool IsNarrowAt(Instruction use, LocalVariable index)
    {
        if (!complete || !Numeric(index) || addressed.Contains(index)
            || graph.FindBlockByInstruction(use) is not { } block || !outputs.ContainsKey(block)) return false;
        var state = Input(block);
        foreach (var instruction in block.Instructions)
        {
            if (ReferenceEquals(instruction, use)) return state.Narrow.Contains(index);
            Transfer(instruction, state);
        }
        return false;
    }

    // MinimumLengths is introduced only by an allocation of this exact vector
    // type and copied only through matching vector types. Its presence also
    // proves that a reference store cannot encounter a covariant array.
    internal bool IsExactAllocationAt(Instruction use, LocalVariable array, uint? index = null)
    {
        if (!complete || addressed.Contains(array) || graph.FindBlockByInstruction(use) is not { } block || !outputs.ContainsKey(block)) return false;
        var state = Input(block);
        foreach (var instruction in block.Instructions)
        {
            if (ReferenceEquals(instruction, use)) return state.MinimumLengths.TryGetValue(array, out var length) && (index == null || length > index.Value);
            Transfer(instruction, state);
        }
        return false;
    }

    private State Input(Block block)
    {
        if (block == graph.EntryBlock) return new State();
        State? merged = null;
        foreach (var predecessor in block.Predecessors)
        {
            if (!outputs.TryGetValue(predecessor, out var previous)) continue;
            var edge = previous.Copy();
            if (predecessor.Successors.Count == 2 && predecessor.Instructions.LastOrDefault() is
                { OpCode: OpCode.ConditionalJump, Operands: [var destination, LocalVariable condition] }
                && edge.Predicates.TryGetValue(condition, out var predicate))
            {
                var target = destination is Block direct ? direct : destination is Instruction instruction ? graph.FindBlockByInstruction(instruction) : null;
                if (target != null && predecessor.Successors.Contains(target) && (target == block) == predicate.InBounds)
                    edge.AddBound(predicate.Array, predicate.Index);
            }
            if (merged == null) merged = edge; else merged.Intersect(edge);
        }
        return merged ?? new State();
    }

    private void Transfer(Instruction instruction, State state)
    {
        if (instruction.Destination is not LocalVariable destination) return;
        IOperand? source = instruction switch
        {
            { OpCode: OpCode.Move, Operands: [_, var value] } => value,
            { OpCode: OpCode.IntegerExtract, Operands: [_, var value, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }, Immediate] } => value,
            { OpCode: OpCode.IntegerInsert, Operands: [_, _, var value, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] } => value,
            { OpCode: OpCode.And, Operands: [_, var value, Immediate mask] } when (unchecked((ulong)mask.Value) & uint.MaxValue) == uint.MaxValue => value,
            _ => null,
        };
        var copy = source as LocalVariable;
        var arrayCopy = instruction.OpCode == OpCode.Move
            || instruction is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate] }
            or { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 64 }, Immediate { Value: 0 }] };
        var aliases = copy != null && (Numeric(copy) && Numeric(destination)
            || arrayCopy && copy.Type is SzArrayTypeAnalysisContext && destination.Type is SzArrayTypeAnalysisContext)
            ? state.Aliases(copy).Where(alias => !ReferenceEquals(alias, destination)).ToArray() : [];
        var copiedBounds = copy == null ? [] : state.Bounds.Where(pair => ReferenceEquals(pair.Array, copy) || ReferenceEquals(pair.Index, copy)).ToArray();
        // Native length loads can still be wrapped in register bit operations
        // after array recovery. The recognized low/full-word copies preserve
        // the entire managed length, including the array that supplied it.
        var length = source is ArrayLength { Array: var array }
            && instruction.OpCode is OpCode.Move or OpCode.IntegerInsert or OpCode.IntegerExtract ? array
            : copy != null && state.Lengths.TryGetValue(copy, out var copiedLength) ? copiedLength : null;
        var predicate = PredicateFor(instruction, state);
        var narrow = instruction is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate { Value: 32 }, Immediate { Value: 0 }, Immediate] }
            or { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 32 }, Immediate { Value: 0 }] }
            or { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: uint.MaxValue }] }
            || instruction is { OpCode: OpCode.Move, Operands: [_, ArrayLength] }
            || source is Immediate { Value: >= int.MinValue and <= uint.MaxValue }
            || copy != null && state.Narrow.Contains(copy) && instruction.OpCode != OpCode.And;
        uint? constant = source is Immediate immediate ? unchecked((uint)immediate.Value)
            : copy != null && state.Constants.TryGetValue(copy, out var copiedConstant) ? copiedConstant : null;
        uint? minimumLength = instruction is { OpCode: OpCode.NewArr, Operands: [_, SzArrayTypeAnalysisContext allocatedType, Immediate { Value: >= 0 and <= int.MaxValue } size, ..] }
            && !addressed.Contains(destination) && destination.Type is SzArrayTypeAnalysisContext && NativeMethodInfoDispatchRecovery.SameType(destination.Type, allocatedType)
            ? (uint)size.Value : arrayCopy && copy?.Type is SzArrayTypeAnalysisContext && destination.Type is SzArrayTypeAnalysisContext
                && !addressed.Contains(copy) && !addressed.Contains(destination)
                && NativeMethodInfoDispatchRecovery.SameType(copy.Type, destination.Type)
                && state.MinimumLengths.TryGetValue(copy, out var copiedSize) ? copiedSize : null;
        state.Forget(destination);
        if (minimumLength != null && destination.Type is SzArrayTypeAnalysisContext) state.MinimumLengths[destination] = minimumLength.Value;
        if (narrow && Numeric(destination)) state.Narrow.Add(destination);
        if (constant != null && Numeric(destination))
        {
            foreach (var other in state.Constants.Where(pair => pair.Value == constant.Value).Select(pair => pair.Key).ToArray())
            { state.Equal.Add((destination, other)); state.Equal.Add((other, destination)); }
            state.Constants[destination] = constant.Value;
        }
        foreach (var alias in aliases)
        { state.Equal.Add((destination, alias)); state.Equal.Add((alias, destination)); }
        foreach (var bound in copiedBounds)
        {
            if (arrayCopy && ReferenceEquals(bound.Array, copy) && destination.Type is SzArrayTypeAnalysisContext) state.Bounds.Add((destination, bound.Index));
            if (ReferenceEquals(bound.Index, copy) && Numeric(destination)) state.Bounds.Add((bound.Array, destination));
        }
        if (length != null && !ReferenceEquals(length, destination)) state.Lengths[destination] = length;
        if (predicate != null && !ReferenceEquals(predicate.Array, destination) && !ReferenceEquals(predicate.Index, destination)) state.Predicates[destination] = predicate;
    }

    private static Predicate? PredicateFor(Instruction instruction, State state)
    {
        if (instruction is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, LocalVariable index, LocalVariable length, Immediate { Value: 32 }, Immediate flag] }
            && flag.Value == (int)IntegerFlag.Carry && Numeric(index) && state.Lengths.TryGetValue(length, out var array)) return new(array, index, true);
        if (instruction is { OpCode: OpCode.Move or OpCode.Not, Operands: [_, LocalVariable condition] }
            && state.Predicates.TryGetValue(condition, out var predicate)) return predicate with { InBounds = instruction.OpCode == OpCode.Not ? !predicate.InBounds : predicate.InBounds };
        if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] }
            && state.Predicates.TryGetValue(tested, out var compared)) return compared with { InBounds = instruction.OpCode == OpCode.CheckEqual ? !compared.InBounds : compared.InBounds };
        return null;
    }

    private static bool Numeric(LocalVariable local) => local.Type?.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
}
