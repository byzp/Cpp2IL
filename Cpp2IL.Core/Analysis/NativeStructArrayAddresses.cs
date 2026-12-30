using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Native LEA chains produce an address, even when a later call made type
// propagation infer the element's value type. Preserve the array's storage.
internal static class NativeStructArrayAddresses
{
    private sealed record Address(LocalVariable? Array, LocalVariable? Index, long Scale, long Offset);

    internal static void Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        if (method.AppContext.Binary.PointerSizeBytes != 8) return;
        if (!graph.Instructions.SelectMany(instruction => instruction.Operands.SelectMany(operand => Instruction.EnumerateOperandLocals(operand)))
            .Any(local => local.Type is SzArrayTypeAnalysisContext { ElementType.IsValueType: true })) return;
        if (graph.Instructions.Any(instruction => instruction.Destination is ArrayLength)) return;
        var allDefinitions = graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!)
            .ToDictionary(group => group.Key, group => group.ToArray());
        var definitions = allDefinitions.Where(pair => pair.Value.Length == 1).ToDictionary(pair => pair.Key, pair => pair.Value[0]);
        var reaching = new Dictionary<(LocalVariable Value, Instruction Use), Instruction[]?>();
        var addressed = new HashSet<LocalVariable>(graph.Instructions.SelectMany(instruction => instruction.Operands)
            .OfType<AddressOf>().Select(address => address.Target).OfType<LocalVariable>());
        ArrayIndexProof? proof = null;
        DominatorInfo? dominators = null;
        foreach (var call in graph.Instructions.Where(instruction => instruction.IsCall).ToArray())
        {
            if (call.Operands[0] is not MethodAnalysisContext target) continue;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            for (var position = first; position < call.Operands.Count; position++)
            {
                var type = !target.IsStatic && position == first ? target.DeclaringType
                    : position - first - (target.IsStatic ? 0 : 1) is var index && index >= 0 && index < target.Parameters.Count
                        && target.Parameters[index].ParameterType is ByRefTypeAnalysisContext reference ? reference.ElementType : null;
                if (type is not { IsValueType: true, IsEnumType: false }) continue;
                var reads = new List<(Instruction Site, LocalVariable Value)>();
                var address = Resolve(call.Operands[position], call, reads, 0);
                if (address?.Array is not { Type: SzArrayTypeAnalysisContext arrayType } array
                    || !NativeMethodInfoDispatchRecovery.SameType(arrayType.ElementType, type)) continue;
                var size = TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes);
                if (size <= 0 || address.Offset != 4L * method.AppContext.Binary.PointerSizeBytes) continue;
                IOperand? element = address.Index == null && address.Scale == 0 ? new Immediate(0)
                    : address.Index != null && address.Scale == size ? address.Index : null;
                if (element == null || !(proof ??= new ArrayIndexProof(method)).At(call, array, element) || reads.Any(read => !Stable(read.Site, call, read.Value))) continue;
                call.SetOperand(position, new AddressOf(new ArrayAccess(array, element)));
            }
        }

        Address? Resolve(IOperand operand, Instruction use, List<(Instruction, LocalVariable)> reads, int depth)
        {
            if (depth > 32) return null;
            if (operand is Immediate constant) return new(null, null, 0, constant.Value);
            if (operand is not LocalVariable local || addressed.Contains(local)) return null;
            if (local.Type is SzArrayTypeAnalysisContext)
            { reads.Add((use, local)); return new(local, null, 0, 0); }
            if (!definitions.TryGetValue(local, out var definition))
            {
                // SSA destruction can merge equal byte-offset calculations
                // from different predecessors into one storage local. Resolve
                // every reaching write, not an arbitrary global definition.
                if (allDefinitions.TryGetValue(local, out var writes)
                    && writes.All(write => write.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.ShiftLeft
                        || write is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 64 }, Immediate { Value: 0 }] }
                            or { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] })
                    && local.Type?.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr")
                {
                    var incoming = Reaching(local, use);
                    if (incoming is not { Length: > 0 }) return null;
                    Address? common = null;
                    foreach (var write in incoming)
                    {
                        var branch = ResolveDefinition(local, write, use, reads, depth + 1);
                        if (branch == null || common != null && (!ReferenceEquals(common.Array, branch.Array)
                            || !ReferenceEquals(common.Index, branch.Index) || common.Scale != branch.Scale || common.Offset != branch.Offset)) return null;
                        common = branch;
                    }
                    return common;
                }
                reads.Add((use, local)); return new(null, local, 1, 0);
            }
            var from = graph.FindBlockByInstruction(definition); var to = graph.FindBlockByInstruction(use);
            if (from == null || to == null || !(dominators ??= new DominatorInfo(graph)).Dominates(from, to)
                || from == to && from.Instructions.IndexOf(definition) >= from.Instructions.IndexOf(use)) return null;
            return ResolveDefinition(local, definition, use, reads, depth);
        }

        Address? ResolveDefinition(LocalVariable local, Instruction definition, Instruction use, List<(Instruction, LocalVariable)> reads, int depth)
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] } && source is LocalVariable or Immediate)
                return Resolve(source, definition, reads, depth + 1);
            if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var source64, Immediate { Value: 64 }, Immediate { Value: 0 }] })
                return Resolve(source64, definition, reads, depth + 1);
            if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var extracted64, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] })
                return Resolve(extracted64, definition, reads, depth + 1);
            if (definition is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var left, var right] })
            {
                var a = Resolve(left, definition, reads, depth + 1); var b = Resolve(right, definition, reads, depth + 1);
                if (a == null || b == null || a.Array != null && b.Array != null
                    || a.Index != null && b.Index != null && !ReferenceEquals(a.Index, b.Index)) return null;
                if (a.Array == null && b.Array == null && local.Type?.FullName is not ("System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"))
                { reads.Add((use, local)); return new(null, local, 1, 0); }
                if (definition.OpCode == OpCode.Subtract && b.Array != null) return null;
                var sign = definition.OpCode == OpCode.Subtract ? -1 : 1;
                return new(a.Array ?? b.Array, a.Index ?? b.Index, unchecked(a.Scale + sign * b.Scale), unchecked(a.Offset + sign * b.Offset));
            }
            if (definition is { OpCode: OpCode.Multiply or OpCode.ShiftLeft, Operands: [_, var value, Immediate factor] }
                && local.Type?.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr")
            {
                if (definition.OpCode == OpCode.ShiftLeft && factor.Value is < 0 or >= 64) return null;
                var a = Resolve(value, definition, reads, depth + 1);
                if (a == null || a.Array != null) return null;
                var scale = definition.OpCode == OpCode.ShiftLeft ? 1L << (int)factor.Value : factor.Value;
                return new(null, a.Index, unchecked(a.Scale * scale), unchecked(a.Offset * scale));
            }
            if (definition.OpCode is not (OpCode.IntegerExtract or OpCode.IntegerInsert or OpCode.And or OpCode.Phi)
                || definition.Operands.Any(value => value is MemoryOperand)) return null;
            reads.Add((use, local)); return new(null, local, 1, 0);
        }

        Instruction[]? Reaching(LocalVariable value, Instruction use)
        {
            if (reaching.TryGetValue((value, use), out var cached)) return cached;
            if (graph.FindBlockByInstruction(use) is not { } start) return null;
            var pending = new Stack<(Block Block, int Before)>();
            pending.Push((start, start.Instructions.IndexOf(use)));
            var seen = new HashSet<(Block Block, int Before)>(); var found = new HashSet<Instruction>(); var steps = 0;
            while (pending.Count != 0)
            {
                var cursor = pending.Pop();
                if (!seen.Add(cursor)) continue;
                var assigned = false;
                for (var index = cursor.Before - 1; index >= 0; index--)
                {
                    if (++steps > 10000) return reaching[(value, use)] = null;
                    var instruction = cursor.Block.Instructions[index];
                    if (!ReferenceEquals(instruction.Destination, value)) continue;
                    found.Add(instruction); assigned = true; break;
                }
                if (assigned) continue;
                if (cursor.Block == graph.EntryBlock || cursor.Block.Predecessors.Count == 0)
                    return reaching[(value, use)] = null;
                foreach (var predecessor in cursor.Block.Predecessors) pending.Push((predecessor, predecessor.Instructions.Count));
            }
            return reaching[(value, use)] = found.ToArray();
        }

        bool Stable(Instruction read, Instruction call, LocalVariable value)
        {
            var start = graph.FindBlockByInstruction(read); var end = graph.FindBlockByInstruction(call);
            if (start == null || end == null) return false;
            if (start == end && start.Instructions.IndexOf(read) >= start.Instructions.IndexOf(call)) return false;
            // A reaching predecessor write need not dominate the merged call.
            // Resolve proved that every path supplies the same expression;
            // each of its captured roots must remain unchanged until the call.
            var pending = new Stack<(Block Block, int Start)>(); pending.Push((start, start.Instructions.IndexOf(read) + 1));
            var seen = new HashSet<Block>(); var steps = 0;
            while (pending.Count != 0)
            {
                var (block, first) = pending.Pop();
                for (var index = first; index < block.Instructions.Count; index++)
                {
                    var instruction = block.Instructions[index];
                    if (++steps > 10000) return false;
                    if (ReferenceEquals(instruction, call)) goto Next;
                    if (ReferenceEquals(instruction.Destination, value)) return false;
                }
                foreach (var successor in block.Successors)
                    if (successor != graph.ExitBlock && seen.Add(successor)) pending.Push((successor, 0));
                Next:;
            }
            return true;
        }
    }
}
