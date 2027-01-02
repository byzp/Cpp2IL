using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// An outlined element store can lose the array from its memory operand.
// Recover its captured address only with an exact stride and a current bounds
// proof; stelem must not add covariance failures to an unchecked native store.
internal static class NativeAffineArrayAccesses
{
    private sealed record Address(LocalVariable? Array, LocalVariable? Index, long Scale, long Offset);

    internal static void Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        if (method.AppContext.Binary.PointerSizeBytes != 8) return;
        var stores = graph.Instructions.Where(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable, Index: null, Scale: 0,
                IsLocalStorage: false, IsFloatingPoint: false, RequiredAlignment: 0 }, _] }).ToArray();
        if (stores.Length == 0) return;
        var definitions = graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single());
        var addressed = new HashSet<LocalVariable>(graph.Instructions.SelectMany(instruction => instruction.Operands)
            .OfType<AddressOf>().Select(address => address.Target).OfType<LocalVariable>());
        ArrayIndexProof? bounds = null;
        DominatorInfo? dominators = null;
        foreach (var store in stores)
        {
            var memory = (MemoryOperand)store.Operands[0];
            var reads = new List<(Instruction Site, LocalVariable Value)>();
            var address = Resolve(memory.Base!, store, reads, 0);
            if (address is not { Array.Type: SzArrayTypeAnalysisContext type, Index: { } index } || address.Array is not { } array) continue;
            var size = Size(type.ElementType);
            long offset;
            try { offset = checked(address.Offset + memory.Addend); }
            catch (OverflowException) { continue; }
            if (size == 0 || memory.WidthBits != size * 8 || address.Scale != size || offset != 32
                || !(bounds ??= new ArrayIndexProof(method)).At(store, array, index)
                || reads.Any(read => !Stable(read.Site, store, read.Value))) continue;
            var value = store.Operands[1];
            if (type.ElementType.IsValueType && !IntegerValue(value)) continue;
            if (!type.ElementType.IsValueType && !ReferenceStore(array, type.ElementType, value, store)) continue;
            store.SetOperand(0, new ArrayAccess(array, index));
        }

        bool Before(Instruction definition, Instruction use)
        {
            var from = graph.FindBlockByInstruction(definition); var to = graph.FindBlockByInstruction(use);
            return from != null && to != null && (dominators ??= new DominatorInfo(graph)).Dominates(from, to)
                && (from != to || from.Instructions.IndexOf(definition) < from.Instructions.IndexOf(use));
        }

        Address? Resolve(IOperand operand, Instruction use, List<(Instruction, LocalVariable)> reads, int depth)
        {
            if (depth > 32) return null;
            if (operand is Immediate constant) return new(null, null, 0, constant.Value);
            if (operand is not LocalVariable local || addressed.Contains(local)) return null;
            if (local.Type is SzArrayTypeAnalysisContext)
            { reads.Add((use, local)); return new(local, null, 0, 0); }
            Address? Root()
            {
                if (!Numeric(local)) return null;
                reads.Add((use, local)); return new(null, local, 1, 0);
            }
            if (!definitions.TryGetValue(local, out var definition)) return Root();
            if (!Before(definition, use)) return null;
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable or Immediate] })
                return Resolve(definition.Operands[1], definition, reads, depth + 1);
            if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var extracted, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] })
                return Resolve(extracted, definition, reads, depth + 1);
            if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var inserted, Immediate { Value: 64 }, Immediate { Value: 0 }] })
                return Resolve(inserted, definition, reads, depth + 1);
            if (definition is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var left, var right] })
            {
                var a = Resolve(left, definition, reads, depth + 1); var b = Resolve(right, definition, reads, depth + 1);
                if (a == null || b == null || a.Array != null && b.Array != null
                    || a.Index != null && b.Index != null && !ReferenceEquals(a.Index, b.Index)
                    || definition.OpCode == OpCode.Subtract && b.Array != null) return null;
                // A 32-bit sum can wrap before a subsequent 64-bit LEA. Keep
                // that current integer as the root instead of distributing it.
                if (a.Array == null && b.Array == null && !Wide(local)) return Root();
                var sign = definition.OpCode == OpCode.Subtract ? -1 : 1;
                try { return new(a.Array ?? b.Array, a.Index ?? b.Index, checked(a.Scale + sign * b.Scale), checked(a.Offset + sign * b.Offset)); }
                catch (OverflowException) { return null; }
            }
            if (definition is { OpCode: OpCode.Multiply or OpCode.ShiftLeft, Operands: [_, var source, Immediate factor] } && Wide(local))
            {
                if (definition.OpCode == OpCode.ShiftLeft && factor.Value is < 0 or >= 63) return null;
                var a = Resolve(source, definition, reads, depth + 1);
                if (a == null || a.Array != null) return null;
                var scale = definition.OpCode == OpCode.ShiftLeft ? 1L << (int)factor.Value : factor.Value;
                try { return new(null, a.Index, checked(a.Scale * scale), checked(a.Offset * scale)); }
                catch (OverflowException) { return null; }
            }
            // A load or a narrow extraction is a current integer value, never
            // an address expression to peel through.
            return Root();
        }

        bool Stable(Instruction read, Instruction use, LocalVariable value)
        {
            var end = graph.FindBlockByInstruction(use);
            if (end == null || addressed.Contains(value)) return false;
            if (ReferenceEquals(read, use)) return true;
            var pending = new Stack<(Block Block, int Before)>(); pending.Push((end, end.Instructions.IndexOf(use)));
            var seen = new HashSet<(Block Block, int Before)>(); var steps = 0;
            while (pending.Count != 0)
            {
                var cursor = pending.Pop(); if (!seen.Add(cursor)) continue;
                for (var position = cursor.Before - 1; position >= 0; position--)
                {
                    if (++steps > 10000) return false;
                    var current = cursor.Block.Instructions[position];
                    if (ReferenceEquals(current, read)) goto Next;
                    if (ReferenceEquals(current.Destination, value)) return false;
                }
                if (cursor.Block == graph.EntryBlock || cursor.Block.Predecessors.Count == 0) return false;
                foreach (var predecessor in cursor.Block.Predecessors) pending.Push((predecessor, predecessor.Instructions.Count));
                Next:;
            }
            return true;
        }

        bool ExactAllocation(LocalVariable array, Instruction use, int depth = 0)
        {
            if (depth > 32 || addressed.Contains(array) || !definitions.TryGetValue(array, out var definition)
                || !Before(definition, use) || !Stable(definition, use, array)) return false;
            if (definition is { OpCode: OpCode.NewArr, Operands: [_, SzArrayTypeAnalysisContext allocated, _, ..] })
                return NativeMethodInfoDispatchRecovery.SameType(array.Type!, allocated);
            return definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } source] }
                && NativeMethodInfoDispatchRecovery.SameType(array.Type!, source.Type!) && ExactAllocation(source, definition, depth + 1);
        }

        bool ReferenceStore(LocalVariable array, TypeAnalysisContext element, IOperand value, Instruction store)
        {
            if (value is Immediate { Value: 0 }) return true;
            var sealedElement = element is not (GenericParameterTypeAnalysisContext or SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext)
                && !element.IsInterface && (element.Attributes & System.Reflection.TypeAttributes.Sealed) != 0;
            if (sealedElement || ExactAllocation(array, store))
                return NativeArrayHelperRecovery.ReferenceStoreIsProven(method, store, array, value, exactAllocation: true);
            return ArrayStoreTypeGuard.IsProven(method, store, array, value);
        }

        int Size(TypeAnalysisContext element)
        {
            if (element is GenericParameterTypeAnalysisContext generic)
                return OpenGenericBodyResolution.IsReferenceConstrained(generic)
                    || method is OpenGenericSharedMethodAnalysisContext shared
                        && (shared.OpenDefinition.GenericParameters.Contains(generic)
                            || shared.OpenDefinition.DeclaringType!.GenericParameters.Contains(generic))
                        && OpenGenericBodyResolution.TryResolveAllReferenceSharedBody(shared.OpenDefinition, out var pointer)
                        && pointer == shared.UnderlyingPointer ? 8 : 0;
            if (element is PointerTypeAnalysisContext or ByRefTypeAnalysisContext) return 0;
            if (!element.IsValueType) return 8;
            if (element.IsEnumType && element.EnumUnderlyingType is { } underlying) element = underlying;
            return element.FullName switch
            {
                "System.Int32" or "System.UInt32" => 4,
                "System.Int64" or "System.UInt64" => 8,
                _ => 0,
            };
        }
    }

    private static bool Numeric(LocalVariable local) => local.Type?.FullName is "System.Int32" or "System.UInt32"
        or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
    private static bool Wide(LocalVariable local) => local.Type?.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
    private static bool IntegerValue(IOperand operand) => operand is Immediate || (operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null,
    })?.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
}
