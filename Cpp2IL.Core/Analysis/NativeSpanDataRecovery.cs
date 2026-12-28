using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// The native ByReference<T> representation is an IntPtr. Reading those bits
// into an integer would lose the CLR's tracking of the interior reference.
// Use the core-library API that returns the stored reference, including for
// an empty span. GetPinnableReference has different empty-span semantics.
internal static class NativeSpanDataRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return false;
        var instructions = graph.Instructions.ToArray();
        if (!instructions.Any(instruction => instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, FieldReference field] }
            && (field.Local.Type is ByRefTypeAnalysisContext reference ? reference.ElementType : field.Local.Type)
                is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Span`1" or "System.ReadOnlySpan`1" })) return false;
        var definitions = instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!)
            .ToDictionary(group => group.Key, group => group.ToArray());
        var homes = graph.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        DominatorInfo? dominators = null;
        var changed = false;
        foreach (var instruction in instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, FieldReference field] }
                || !TryGetProjection(field, out var api, out var data)) continue;
            if (!data)
            {
                instruction.OpCode = OpCode.Call;
                instruction.SetOperands(api, destination, field.Local);
                destination.Type = api.ReturnType;
                changed = true;
                continue;
            }
            var aliases = new HashSet<LocalVariable> { destination };
            var pending = new Queue<LocalVariable>(); pending.Enqueue(destination);
            var valid = true;
            while (pending.Count > 0 && valid)
            {
                var current = pending.Dequeue();
                if (!definitions.TryGetValue(current, out var producers) || producers.Length != 1)
                { valid = false; break; }
                foreach (var consumer in instructions)
                {
                    for (var index = 0; index < consumer.Operands.Count; index++)
                    {
                        var operand = consumer.Operands[index];
                        if (index == consumer.DestinationOperandIndex && ReferenceEquals(operand, current)) continue;
                        if (Contains(operand, current) && !Dominates(producers[0], consumer))
                        { valid = false; continue; }
                        if (ReferenceEquals(operand, current))
                        {
                            if (consumer is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable] })
                            { if (aliases.Add(copy)) pending.Enqueue(copy); }
                            else if (consumer.OpCode == OpCode.Return && method.ReturnType is ByRefTypeAnalysisContext returned
                                && api.ReturnType is ByRefTypeAnalysisContext acquired
                                && NativeMethodInfoDispatchRecovery.SameType(returned.ElementType, acquired.ElementType)) { }
                            else valid = false;
                        }
                        else if (operand is MemoryOperand memory && (ReferenceEquals(memory.Base, current) || ReferenceEquals(memory.Index, current)))
                        {
                            if (memory.IsLocalStorage || memory.WidthBits is not (8 or 16 or 32 or 64)
                                || memory.IsFloatingPoint && memory.WidthBits is not (32 or 64)
                                || ReferenceEquals(memory.Base, current) && ReferenceEquals(memory.Index, current)
                                || ReferenceEquals(memory.Index, current) && memory.Scale is not (0 or 1)) valid = false;
                        }
                        else if (Contains(operand, current)) valid = false;
                    }
                }
            }
            if (!valid) continue;
            instruction.OpCode = OpCode.Call;
            // The API accepts a span value. Its native caller may instead
            // hold a reference to that value; load the whole span once.
            IOperand spanValue = field.Local.Type is ByRefTypeAnalysisContext
                ? new MemoryOperand(field.Local) { IsWholeValue = true } : field.Local;
            instruction.SetOperands(api, destination, spanValue);
            foreach (var alias in aliases) alias.Type = api.ReturnType;
            foreach (var consumer in instructions)
            for (var index = 0; index < consumer.Operands.Count; index++)
            {
                if (consumer.Operands[index] is not MemoryOperand memory
                    || memory.Index is not LocalVariable pointer || !aliases.Contains(pointer)) continue;
                (memory.Base, memory.Index) = (memory.Index, memory.Base);
                memory.Scale = memory.Index == null ? 0 : 1;
                consumer.SetOperand(index, memory);
            }
            changed = true;
        }
        return changed;

        bool Dominates(Instruction producer, Instruction consumer)
        {
            var from = homes[producer]; var to = homes[consumer];
            return from == to ? from.Instructions.IndexOf(producer) < from.Instructions.IndexOf(consumer)
                : (dominators ??= new DominatorInfo(graph)).Dominates(from, to);
        }
    }

    private static bool Contains(IOperand operand, LocalVariable local) => Instruction.EnumerateOperandLocals(operand).Contains(local);

    private static bool TryGetProjection(FieldReference field, out MethodAnalysisContext api, out bool data)
    {
        api = null!; data = false;
        var owner = field.Local.Type is ByRefTypeAnalysisContext reference ? reference.ElementType : field.Local.Type;
        if (owner is not GenericInstanceTypeAnalysisContext { GenericArguments.Count: 1 } instance
            || instance.GenericType.FullName is not ("System.Span`1" or "System.ReadOnlySpan`1")
            || !instance.AppContext.AssembliesByName.TryGetValue("mscorlib", out var core)
            || !ReferenceEquals(instance.GenericType.DeclaringAssembly, core)
            || !instance.GenericType.IsValueType || !instance.GenericType.IsSealed
            || (instance.GenericType.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout
            || NativeScalarValueLayout.Width(instance.GenericArguments[0]) == null) return false;
        var declared = instance.GenericType.Fields.Where(candidate => !candidate.IsStatic).ToArray();
        var pointer = declared.SingleOrDefault(candidate => candidate.Name == "_pointer");
        var length = declared.SingleOrDefault(candidate => candidate.Name == "_length");
        if (declared.Length != 2 || pointer is not { FieldType: GenericInstanceTypeAnalysisContext { GenericArguments.Count: 1 } wrapper }
            || length?.FieldType != instance.AppContext.SystemTypes.SystemInt32Type
            || (pointer.Attributes & FieldAttributes.InitOnly) == 0 || (length.Attributes & FieldAttributes.InitOnly) == 0
            || wrapper.GenericType.FullName != "System.ByReference`1" || !ReferenceEquals(wrapper.GenericType.DeclaringAssembly, core)
            || !wrapper.GenericType.IsValueType || !wrapper.GenericType.IsSealed
            || (wrapper.GenericType.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout
            || wrapper.GenericArguments[0] != instance.GenericType.GenericParameters[0]
            || wrapper.GenericType.Fields.Where(candidate => !candidate.IsStatic).ToArray() is not [var value]
            || value.Name != "_value" || value.FieldType != instance.AppContext.SystemTypes.SystemIntPtrType) return false;
        var pointerSize = instance.AppContext.Binary.PointerSizeBytes;
        if (!GenericInstanceFieldLayout.TryCollectFieldsInRange(instance, 0, 2L * pointerSize, out var fields)
            || fields.Count != 2 || fields[0].Offset != 0 || fields[0].Size != pointerSize
            || fields[1].Offset != pointerSize || fields[1].Size != 4) return false;
        var storage = field.Field is NativeScalarFieldAccessAnalysisContext scalar ? scalar.Storage : field.Field;
        var definition = storage is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : storage;
        if (!NativeMethodInfoDispatchRecovery.SameType(storage.DeclaringType, instance)) return false;
        if (ReferenceEquals(definition, length) && field.Field is not NativeScalarFieldAccessAnalysisContext && field.Offset == pointerSize)
        {
            var getters = instance.GenericType.Methods.Where(candidate => candidate.Name == "get_Length"
                && !candidate.IsStatic && candidate.Visibility == MethodAttributes.Public && candidate.Parameters.Count == 0
                && (candidate.Attributes & MethodAttributes.PinvokeImpl) == 0 && (candidate.ImplAttributes & MethodImplAttributes.Synchronized) == 0
                && candidate.ReturnType == instance.AppContext.SystemTypes.SystemInt32Type).ToArray();
            if (getters.Length != 1) return false;
            api = new ConcreteGenericMethodAnalysisContext(getters[0], instance.GenericArguments, []);
            return true;
        }
        if (!ReferenceEquals(definition, pointer) || field.Offset != 0
            || field.Field is not NativeScalarFieldAccessAnalysisContext { ByteOffset: 0, FieldPath.Count: 0 } bits
            || bits.WidthBytes != pointerSize || bits.ClearUpper32
            || bits.FieldType.FullName != (pointerSize == 8 ? "System.UInt64" : "System.UInt32")
            || !NativeMethodInfoDispatchRecovery.SameType(storage.FieldType, fields[0].Field.FieldType)) return false;
        var marshal = core.GetTypeByFullName("System.Runtime.InteropServices.MemoryMarshal");
        var methods = marshal?.Methods.Where(candidate => candidate.Name == "GetReference" && candidate.IsStatic
            && candidate.Visibility == MethodAttributes.Public && candidate.GenericParameters.Count == 1
            && (candidate.Attributes & MethodAttributes.PinvokeImpl) == 0 && (candidate.ImplAttributes & MethodImplAttributes.Synchronized) == 0
            && candidate.Parameters is [{ ParameterType: GenericInstanceTypeAnalysisContext argument }]
            && ReferenceEquals(argument.GenericType, instance.GenericType)
            && argument.GenericArguments.Count == 1 && argument.GenericArguments[0] == candidate.GenericParameters[0]
            && candidate.ReturnType is ByRefTypeAnalysisContext returned && returned.ElementType == candidate.GenericParameters[0]).ToArray();
        if (methods is not { Length: 1 }) return false;
        api = new ConcreteGenericMethodAnalysisContext(methods[0], [], instance.GenericArguments);
        data = true;
        return true;
    }
}
