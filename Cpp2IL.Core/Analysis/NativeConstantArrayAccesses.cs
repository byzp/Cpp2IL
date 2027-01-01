using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// An outlined element address may retain the array's native header offset.
// Fold it only at the original memory access, after proving its current array,
// complete element width and bounds on every arriving path.
internal static class NativeConstantArrayAccesses
{
    internal static void Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        if (pointerSize != 8 || !graph.Instructions.Any(instruction => instruction is
                { OpCode: OpCode.NewArr, Operands: [_, SzArrayTypeAnalysisContext, Immediate { Value: >= 0 and <= int.MaxValue }, ..] })) return;
        var definitions = graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single());
        var addressed = new HashSet<LocalVariable>(graph.Instructions.SelectMany(instruction => instruction.Operands).OfType<AddressOf>()
            .Select(address => address.Target).OfType<LocalVariable>());
        ArrayIndexProof? bounds = null;
        DominatorInfo? dominators = null;
        foreach (var instruction in graph.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable start, Index: null, Scale: 0,
                    IsLocalStorage: false, IsFloatingPoint: false, RequiredAlignment: 0 } memory, var value] }
                || start.Type is SzArrayTypeAnalysisContext) continue;
            var reads = new List<(Instruction Site, LocalVariable Value)>();
            var origin = Resolve(start, instruction, reads, 0);
            if (origin is not { Array.Type: SzArrayTypeAnalysisContext type } address) continue;
            long offset;
            try { offset = checked(address.Offset + memory.Addend - 4L * pointerSize); }
            catch (OverflowException) { continue; }
            var size = Size(type.ElementType);
            if (size == 0 || memory.WidthBits != size * 8 || offset < 0 || offset % size != 0
                || offset / size > int.MaxValue || reads.Any(read => !Stable(read.Site, instruction, read.Value))) continue;
            var index = new Immediate(offset / size);
            if (!(bounds ??= new ArrayIndexProof(method)).IsExactAllocationAt(instruction, address.Array, (uint)index.Value)) continue;
            if (!type.ElementType.IsValueType
                && !NativeArrayHelperRecovery.ReferenceStoreIsProven(method, instruction, address.Array, value, exactAllocation: true)) continue;
            // Integer/floating bit reinterpretation needs a separate proof.
            if (type.ElementType.FullName is "System.Single" or "System.Double"
                || type.ElementType.FullName == "System.Boolean" && value is not LocalVariable { Type.FullName: "System.Boolean" }) continue;
            instruction.SetOperand(0, new ArrayAccess(address.Array, index));
        }

        (LocalVariable Array, long Offset)? Resolve(LocalVariable value, Instruction use,
            List<(Instruction Site, LocalVariable Value)> reads, int depth)
        {
            if (depth > 32 || addressed.Contains(value)) return null;
            if (value.Type is SzArrayTypeAnalysisContext) { reads.Add((use, value)); return (value, 0); }
            if (!definitions.TryGetValue(value, out var definition)) return null;
            var from = graph.FindBlockByInstruction(definition); var to = graph.FindBlockByInstruction(use);
            if (from == null || to == null || !(dominators ??= new DominatorInfo(graph)).Dominates(from, to)
                || from == to && from.Instructions.IndexOf(definition) >= from.Instructions.IndexOf(use)) return null;
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] })
                return Resolve(copied, definition, reads, depth + 1);
            LocalVariable? source = null; long displacement = 0;
            if (definition is { OpCode: OpCode.Add, Operands: [_, LocalVariable left, Immediate right] })
            { source = left; displacement = right.Value; }
            else if (definition is { OpCode: OpCode.Add, Operands: [_, Immediate swappedOffset, LocalVariable swappedSource] })
            { source = swappedSource; displacement = swappedOffset.Value; }
            else if (definition is { OpCode: OpCode.Subtract, Operands: [_, LocalVariable subtractSource, Immediate subtractOffset] }
                && subtractOffset.Value != long.MinValue) { source = subtractSource; displacement = -subtractOffset.Value; }
            if (source == null || Resolve(source, definition, reads, depth + 1) is not { } origin) return null;
            try { return (origin.Array, checked(origin.Offset + displacement)); }
            catch (OverflowException) { return null; }
        }

        bool Stable(Instruction read, Instruction use, LocalVariable value)
        {
            var start = graph.FindBlockByInstruction(read); var end = graph.FindBlockByInstruction(use);
            if (start == null || end == null) return false;
            // Walk backwards through every arriving path. Stopping a forward
            // walk at the first use would miss a stale address on a loop's next
            // iteration after its captured array had been reassigned.
            var pending = new Stack<(Block Block, int Before)>(); pending.Push((end, end.Instructions.IndexOf(use)));
            var seen = new HashSet<(Block Block, int Before)>(); var steps = 0;
            while (pending.Count != 0)
            {
                var cursor = pending.Pop(); if (!seen.Add(cursor)) continue;
                for (var index = cursor.Before - 1; index >= 0; index--)
                {
                    if (++steps > 10000) return false;
                    var current = cursor.Block.Instructions[index];
                    if (ReferenceEquals(current, read)) goto Next;
                    if (ReferenceEquals(current.Destination, value)) return false;
                }
                if (cursor.Block == graph.EntryBlock || cursor.Block.Predecessors.Count == 0) return false;
                foreach (var predecessor in cursor.Block.Predecessors) pending.Push((predecessor, predecessor.Instructions.Count));
                Next:;
            }
            return true;
        }
    }

    private static int Size(TypeAnalysisContext element) => element.IsEnumType && element.EnumUnderlyingType is { } underlying ? Size(underlying)
        : !element.IsValueType ? element is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext ? 0 : 8
        : element.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Int16" or "System.UInt16" or "System.Char" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            _ => 0,
        };
}
