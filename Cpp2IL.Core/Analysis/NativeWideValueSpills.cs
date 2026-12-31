using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Private wide spills sometimes retain only one field of a larger value.
// Snapshot that field where the vector originally read it. References remain
// GC-tracked across calls, and no spill address may escape.
internal static class NativeWideValueSpills
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var body = graph.Instructions.ToArray();
        if (!body.Any(instruction => instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable candidate,
                Addend: 0, WidthBits: 128 }, LocalVariable] } && candidate.Register.IsStorage
            && candidate.Register.Name.StartsWith("native_stack_wide_", StringComparison.Ordinal)))
            return false;
        var definitions = MetadataValueProof.Definitions(body);
        var locations = new Dictionary<Instruction, (Block Block, int Position)>();
        foreach (var block in graph.Blocks)
            for (var index = 0; index < block.Instructions.Count; index++)
                locations[block.Instructions[index]] = (block, index);
        DominatorInfo? dominators = null;
        var changed = false;
        var ordinal = 0;
        foreach (var store in body)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable storage, Index: null, Scale: 0,
                    Addend: 0, WidthBits: 128, RequiredAlignment: 0 }, LocalVariable vector] }
                || !storage.Register.IsStorage || storage.Register.IsNativeValueStorage || storage.ParameterIndex != null
                || !storage.Register.Name.StartsWith("native_stack_wide_", StringComparison.Ordinal)
                || !definitions.TryGetValue(vector, out var load)
                || load is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable source, Index: null, Scale: 0,
                    IsLocalStorage: false, WidthBits: 128, RequiredAlignment: 0 } original] })
                continue;
            var owner = source.Type is ByRefTypeAnalysisContext byref ? byref.ElementType : source.Type;
            if (owner is not { IsValueType: true, IsEnumType: false } || original.Addend < 0
                || TypeSizes.UnboxedSize(owner, owner.AppContext.Binary.PointerSizeBytes) < original.Addend + 16)
                continue;
            var readers = new List<(Instruction Instruction, int OperandIndex, FieldReference Field)>();
            var valid = true;
            dominators ??= new DominatorInfo(graph);
            if (!Before(load, store)) continue;
            foreach (var instruction in body)
            {
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    var operand = instruction.Operands[index];
                    if (!Instruction.EnumerateOperandLocals(operand).Contains(storage)) continue;
                    if (ReferenceEquals(instruction, store) && index == 0) continue;
                    if (operand is not MemoryOperand { Base: LocalVariable memoryBase, Index: null, Scale: 0, WidthBits: 64,
                            RequiredAlignment: 0, IsFloatingPoint: false, SignExtend: false } memory || memoryBase != storage
                        || memory.Addend is not (0 or 8) || !Before(store, instruction)
                        || !(instruction.OpCode == OpCode.Move && index == 1
                            || instruction.OpCode is OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag && index is 1 or 2)
                        || MetadataResolver.FindFieldReference(source, original.Addend + memory.Addend, false) is not { } field
                        || field.Offset != field.Field.Offset || !CanReadField(field.Field.FieldType))
                    {
                        valid = false;
                        break;
                    }
                    readers.Add((instruction, index, field));
                }
                if (!valid) break;
            }
            if (!valid || readers.Count == 0) continue;
            if (owner is GenericInstanceTypeAnalysisContext || NativeStackValueArguments.HasNestedAutoOrGenericLayout(owner))
            {
                var layout = NativeSymbolicValueLayout.Require(owner);
                if (readers.Any(reader => !NativeSymbolicValueLayout.Matches(layout, reader.Field)))
                    throw new DecompilerException("Cannot prove an exact symbolic field for a native wide snapshot");
            }
            else if (NativeReferenceValueCopies.ContainsReferences(owner))
                NativeReferenceValueCopies.RequireCompleteLayout(owner);
            else
                NativeStackValueArguments.RequireStorageLayout(owner, emitted: true, allowReferences: false);
            var snapshots = new Dictionary<long, LocalVariable>();
            var loadBlock = locations[load].Block;
            foreach (var (instruction, index, field) in readers)
            {
                if (!snapshots.TryGetValue(field.Offset, out var snapshot))
                {
                    string name;
                    do name = "TEMP_WIDE_VALUE_SNAPSHOT_" + ++ordinal;
                    while (method.Locals.Any(local => local.Register.Name == name));
                    snapshot = new LocalVariable(name, new Register(null, name, 0), field.Field.FieldType);
                    method.Locals.Add(snapshot);
                    loadBlock.Instructions.Insert(loadBlock.Instructions.IndexOf(load), new Instruction(load.Index, OpCode.Move, snapshot, field));
                    snapshots.Add(field.Offset, snapshot);
                }
                instruction.SetOperand(index, snapshot);
                if (instruction.OpCode == OpCode.Move && instruction.Destination is LocalVariable destination)
                    destination.Type = snapshot.Type;
            }
            store.OpCode = OpCode.Nop;
            store.SetOperands();
            if (!graph.Instructions.Any(other => other != load && DeadCodeEliminator.UsedLocals(other).Contains(vector)))
            {
                load.OpCode = OpCode.Nop;
                load.SetOperands();
            }
            changed = true;
        }
        return changed;

        bool Before(Instruction first, Instruction second)
        {
            var a = locations[first];
            var b = locations[second];
            return a.Block == b.Block ? a.Position < b.Position : dominators!.Dominates(a.Block, b.Block);
        }
    }

    private static bool CanReadField(TypeAnalysisContext type)
        => (type.AppContext.Binary.PointerSizeBytes == 8 && NativeReferenceValueCopies.IsReference(type))
            || (NativeScalarValueLayout.Width(type) == 8 && type.FullName != "System.Double");
}
