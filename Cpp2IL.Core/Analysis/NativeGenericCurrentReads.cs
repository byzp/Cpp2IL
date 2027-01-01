using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Recover complete current values through proven pure accessors. Private
// snapshots retain both generic references at the original vector read, even
// across calls that mutate the enumerator or trigger collection.
internal static class NativeGenericCurrentReads
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method is not OpenGenericSharedMethodAnalysisContext || method.ControlFlowGraph is not { } graph
            || method.GetExtraData<MethodDefinition>("AsmResolverMethod") is not { } caller) return false;
        var definition = method.AppContext.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.Dictionary`2+Enumerator");
        var changed = false;
        var ordinal = 0;
        foreach (var block in graph.Blocks)
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var instruction = block.Instructions[index];
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable result,
                    MemoryOperand { Base: LocalVariable storage, Index: null, Scale: 0, WidthBits: 64 or 128,
                        RequiredAlignment: 0, IsLocalStorage: false, IsFloatingPoint: false, SignExtend: false,
                        ClearUpper32: false, Addend: 16 or 24 } memory] }
                || storage.Type is not GenericInstanceTypeAnalysisContext type || !ReferenceEquals(type.GenericType, definition)
                || type.GenericArguments.Any(argument => argument.IsValueType)
                || !IsPrivateEnumerator(method, storage)
                || NativeCollectionEnumeratorInitialization.Layout(type, method) is not { Current: var current }
                || current.FieldType is not GenericInstanceTypeAnalysisContext pairType
                || NativePropertyFieldReads.FindGetterInCaller(current, caller, method) is not { } currentGetter) continue;
            var declared = pairType.GenericType.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).ToArray();
            if (declared.Length != 2) continue;
            var fields = declared.Select((field, offset) => new ConcreteGenericFieldAnalysisContext(field, pairType, offset * 8)).ToArray();
            var getters = fields.Select(field => NativePropertyFieldReads.FindGetterInCaller(field, caller, method)).ToArray();
            if (getters.Any(getter => getter == null)) continue;
            if (memory.WidthBits == 128)
            {
                if (memory.Addend != 16 || !RecoverSnapshot(method, instruction, result, pairType, getters!)) continue;
                SetCall(instruction, currentGetter, result, new AddressOf(storage));
                changed = true;
                continue;
            }
            string name;
            do name = "TEMP_CURRENT_PAIR_" + ++ordinal;
            while (method.Locals.Any(local => local.Register.Name == name));
            var pair = new LocalVariable(name, new Register(null, name), pairType);
            method.Locals.Add(pair);
            block.Instructions.Insert(index++, Call(instruction.Index, currentGetter, pair, new AddressOf(storage)));
            var fieldIndex = memory.Addend == 16 ? 0 : 1;
            SetCall(instruction, getters[fieldIndex]!, result, new AddressOf(pair));
            changed = true;
        }
        return changed;
    }

    private static bool RecoverSnapshot(MethodAnalysisContext method, Instruction load, LocalVariable vector,
        GenericInstanceTypeAnalysisContext pair, MethodAnalysisContext?[] getters)
    {
        var graph = method.ControlFlowGraph!;
        var body = graph.Instructions.ToArray();
        var definitions = MetadataValueProof.Definitions(body);
        if (!definitions.TryGetValue(vector, out var definition) || !ReferenceEquals(definition, load)
            || vector.ParameterIndex != null || vector.Register.IsStorage
            || vector.Type != null && !NativeMethodInfoDispatchRecovery.SameType(vector.Type, pair)) return false;
        var stores = body.Where(instruction => instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable,
                Index: null, Scale: 0, Addend: 0, WidthBits: 128, RequiredAlignment: 0, IsLocalStorage: false,
                IsFloatingPoint: false, SignExtend: false, ClearUpper32: false }, LocalVariable value] } && ReferenceEquals(value, vector)).ToArray();
        if (stores.Length != 1) return false;
        var store = stores[0];
        var storage = (LocalVariable)((MemoryOperand)store.Operands[0]).Base!;
        if (!storage.Register.IsStorage || storage.Register.IsNativeValueStorage || storage.ParameterIndex != null
            || !storage.Register.Name.StartsWith("native_stack_wide_", StringComparison.Ordinal)
            || storage.Type != null && !NativeMethodInfoDispatchRecovery.SameType(storage.Type, pair)) return false;
        var homes = graph.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(item => item.instruction, item => item.block);
        var dominators = new DominatorInfo(graph);
        bool Before(Instruction first, Instruction second) => homes[first] == homes[second]
            ? homes[first].Instructions.IndexOf(first) < homes[second].Instructions.IndexOf(second)
            : dominators.Dominates(homes[first], homes[second]);
        if (!Before(load, store)) return false;
        var reads = new List<(Instruction Instruction, int Component)>();
        foreach (var instruction in body)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (Instruction.EnumerateOperandLocals(operand).Contains(storage))
            {
                if (ReferenceEquals(instruction, store) && index == 0) continue;
                if (index != 1 || instruction.OpCode != OpCode.Move || instruction.Operands[0] is not LocalVariable
                    || operand is not MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0, Addend: 0 or 8,
                        WidthBits: 64, RequiredAlignment: 0, IsLocalStorage: false, IsFloatingPoint: false,
                        SignExtend: false, ClearUpper32: false } memory || !ReferenceEquals(receiver, storage)
                    || !Before(store, instruction)) return false;
                reads.Add((instruction, memory.Addend == 0 ? 0 : 1));
            }
            if (!Instruction.EnumerateOperandLocals(operand).Contains(vector) || ReferenceEquals(instruction, load)
                || ReferenceEquals(instruction, store) && index == 1) continue;
            // The lifter captures all ABI registers for unresolved calls. A
            // reference-only MethodInfo signature never consumes a SIMD slot;
            // the existing dispatch binder still must prove its entry and full
            // argument contract before that call can be emitted.
            if (!ReferenceEquals(operand, vector) || !IsUnusedSimdInput(method, instruction, index, definitions)) return false;
        }
        if (reads.Count == 0) return false;
        vector.Type = pair;
        storage.Type = pair;
        store.SetOperands(storage, vector);
        foreach (var (instruction, component) in reads)
            SetCall(instruction, getters[component]!, (LocalVariable)instruction.Operands[0], new AddressOf(storage));
        return true;
    }

    private static bool IsUnusedSimdInput(MethodAnalysisContext method, Instruction call, int index,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        if (call.OpCode != OpCode.IndirectCall || call.HasNativeReturnBuffer || call.IsVirtualCall || call.IsNonReturning
            || convention == null || !convention.HasRawArgumentLayout(call, method.AppContext)
            || call.NativeArgumentRegisters is not { } registers || index < 2 || index - 2 >= registers.Count
            || !registers[index - 2].StartsWith("xmm", StringComparison.Ordinal)) return false;
        var infos = call.Operands.Skip(2).Select(operand => MetadataValueProof.Origin(operand, definitions))
            .OfType<RuntimeMethodInfoAnalysisContext>().ToArray();
        return infos.Length == 1 && infos[0].RepresentedMethod is { IsStatic: false, IsAbstract: false,
                IsVoid: true, DeclaringType: { IsValueType: false } owner } target
            && MetadataValueProof.IsValidClassTokenInMethod(owner, method)
            && target.Parameters.All(parameter => !parameter.ParameterType.IsValueType
                && MetadataValueProof.IsValidClassTokenInMethod(parameter.ParameterType, method)
                && parameter.ParameterType is not ByRefTypeAnalysisContext)
            && convention.ResolveForManagedInCaller(target, method).All(operand => operand is Register register
                && !register.Name.StartsWith("xmm", StringComparison.Ordinal));
    }

    private static Instruction Call(int index, MethodAnalysisContext target, LocalVariable result, IOperand receiver) =>
        new(index, OpCode.Call, target, result, receiver) { ManagedCallTarget = target };

    private static void SetCall(Instruction instruction, MethodAnalysisContext target, LocalVariable result, IOperand receiver)
    {
        instruction.OpCode = OpCode.Call;
        instruction.SetOperands(target, result, receiver);
        instruction.ManagedCallTarget = target;
        result.Type = target.ReturnType;
    }

    internal static bool IsPrivateEnumerator(MethodAnalysisContext method, LocalVariable storage)
    {
        if (!storage.Register.IsStorage || storage.ParameterIndex != null
            || !storage.Register.Name.StartsWith("native_stack_copy_", StringComparison.Ordinal)
            || storage.Type is not GenericInstanceTypeAnalysisContext type) return false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        for (var operandIndex = 0; operandIndex < instruction.Operands.Count; operandIndex++)
        {
            var operand = instruction.Operands[operandIndex];
            if (!Instruction.EnumerateOperandLocals(operand).Contains(storage)) continue;
            if (operand is MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0 } && ReferenceEquals(receiver, storage)) continue;
            if (operand is FieldReference { Local: var owner, Field.IsStatic: false } && ReferenceEquals(owner, storage)) continue;
            if (operand is AddressOf { Target: LocalVariable address } && ReferenceEquals(address, storage)
                && instruction.IsCall && operandIndex == (instruction.OpCode == OpCode.Call ? 2 : 1)
                && instruction.Operands[0] is MethodAnalysisContext target
                && NativeMethodInfoDispatchRecovery.SameType(target.DeclaringType!, type)
                && !target.IsStatic && target.Parameters.Count == 0 && !target.IsAbstract
                && (target is ConcreteGenericMethodAnalysisContext generic ? generic.BaseMethodContext.Definition : target.Definition) != null
                && type.GenericType.Methods.Contains(target is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : target)
                && (target.Name == "MoveNext" && target.ReturnType.FullName == "System.Boolean"
                    || target.Name == "Dispose" && target.IsVoid
                    || target.Name == "get_Current" && target.ReturnType is GenericInstanceTypeAnalysisContext)
                && target.Visibility == MethodAttributes.Public && (target.Attributes & MethodAttributes.PinvokeImpl) == 0
                && (target.ImplAttributes & (MethodImplAttributes.Native | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) == 0) continue;
            // Initialization from a complete value is safe. Copies out of this
            // storage can create aliases and require a separate escape proof.
            if (ReferenceEquals(operand, storage) && instruction.OpCode == OpCode.Move
                && instruction.Operands is [LocalVariable destination, LocalVariable source]
                && ReferenceEquals(destination, storage) && !ReferenceEquals(source, storage)
                && NativeMethodInfoDispatchRecovery.SameType(source.Type!, type)) continue;
            return false;
        }
        return true;
    }
}
