using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public static class KeyFunctionRecovery
{
    private static readonly HashSet<string> ObjectNewFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_object_new),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_new),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_object_new),
    ];

    private static readonly HashSet<string> RaiseExceptionFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_raise_exception),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_exception_raise),
        nameof(BaseKeyFunctionAddresses.il2cpp_codegen_raise_exception),
    ];

    private static readonly HashSet<string> BoxFunctions =
    [
        nameof(BaseKeyFunctionAddresses.il2cpp_value_box),
        nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_box),
    ];

    private static readonly HashSet<string> ClassInitFunctions =
    [
        "il2cpp_runtime_class_init_export",
        "il2cpp_runtime_class_init_actual",
        "il2cpp_codegen_runtime_class_init",
    ];

    public static void Run(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions))
        {
            if (instruction.Operands is not [StringLiteral { Value: var keyFunction }, ..])
                continue;

            if (ObjectNewFunctions.Contains(keyFunction))
                RewriteObjectNew(instruction, method, keyFunction);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.il2cpp_codegen_write_barrier))
                RemoveWriteBarrier(instruction);
            else if (RaiseExceptionFunctions.Contains(keyFunction))
                RewriteRaiseException(instruction);
            else if (BoxFunctions.Contains(keyFunction))
                RewriteBox(instruction);
            else if (keyFunction is nameof(BaseKeyFunctionAddresses.il2cpp_vm_reflection_get_type_object) or nameof(BaseKeyFunctionAddresses.il2cpp_type_get_object))
                RewriteTypeObject(instruction);
            else if (keyFunction == nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst))
                RewriteIsInst(instruction, method);
            else if (ClassInitFunctions.Contains(keyFunction))
                RewriteClassInit(instruction, method);
        }
    }

    private static void RewriteIsInst(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, var value, var argument, ..]) return;
        IOperand target = argument;
        if (target is LocalVariable)
        {
            var definitions = method.ControlFlowGraph!.Instructions.Where(i => i.Destination is LocalVariable)
                .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
            var seen = new HashSet<LocalVariable>();
            while (target is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] }) target = source;
        }
        // A resolved TypeInfo global is a known native class, not an instance
        // of that class. The runtime helper tests against the represented type.
        if (target is RuntimeClassTypeAnalysisContext knownClass) target = knownClass.RepresentedType;
        if (target is not TypeAnalysisContext type || !IsInstTarget(type)) return;
        var inputType = value switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null,
        };
        if (inputType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext
            || inputType?.FullName is "System.IntPtr" or "System.UIntPtr" || inputType is { IsValueType: true }
            || value is TypeAnalysisContext or AddressOf || value is Immediate { Value: not 0 }) return;
        instruction.OpCode = OpCode.IsInst;
        instruction.SetOperands(result, type, value);
        if (result is LocalVariable localResult) localResult.Type = IsInstResultType(type, method.AppContext);
    }

    internal static bool IsInstTarget(TypeAnalysisContext type) => type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext
        or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
        or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext)
        && type.FullName != "System.Void" && (type.GenericParameters.Count == 0 || type is GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext);

    internal static TypeAnalysisContext IsInstResultType(TypeAnalysisContext target, ApplicationAnalysisContext app) =>
        target.IsValueType || target is GenericParameterTypeAnalysisContext ? app.SystemTypes.SystemObjectType : target;

    private static void RewriteClassInit(Instruction instruction, MethodAnalysisContext method)
    {
        if (!instruction.IsCall)
            return;
        var argumentIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
        if (instruction.Operands.Count <= argumentIndex)
            return;
        var instructions = method.ControlFlowGraph!.Instructions;
        var definitions = MetadataValueProof.Definitions(instructions);
        var type = MetadataValueProof.ExactType(instruction.Operands[argumentIndex], definitions, method);

        // Post-SSA fallback: if local has multiple definitions all moving the same exact class token.
        if (type == null && instruction.Operands[argumentIndex] is LocalVariable multiDefLocal)
        {
            var defs = instructions.Where(i => ReferenceEquals(i.Destination, multiDefLocal)).ToArray();
            if (defs.Length > 1 && defs.All(d => d is { OpCode: OpCode.Move, Operands: [_, var src] }
                && MetadataValueProof.ExactType(src, definitions, method) is { } t && ReferenceEquals(t, MetadataValueProof.ExactType(defs[0].Operands[1], definitions, method))))
                type = MetadataValueProof.ExactType(defs[0].Operands[1], definitions, method);
        }

        // A class read from an object's header can be a derived runtime type.
        // Only a real constant metadata type establishes this exact target.
        if (type == null || !MetadataValueProof.IsValidClassTokenInMethod(type, method))
            return;
        if (instruction.Destination is LocalVariable result && instructions.Any(reader => !ReferenceEquals(reader, instruction)
            && reader.Operands.Any(o => !(o is LocalVariable destination && ReferenceEquals(destination, reader.Destination))
                && ReadLocals(o).Any(read => ReferenceEquals(read, result)))))
            return;

        instruction.OpCode = OpCode.RunClassConstructor;
        instruction.SetOperands(type);
    }

    internal static void RecoverClassInitializers(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Operands is [StringLiteral { Value: var name }, ..] && ClassInitFunctions.Contains(name))
                RewriteClassInit(instruction, method);
    }

    private static void RemoveWriteBarrier(Instruction instruction)
    {
        instruction.OpCode = OpCode.Nop;
        instruction.SetOperands();
    }
    
    private static void RewriteRaiseException(Instruction instruction)
    {
        // A void call has no return value operand, so the exception is one slot earlier
        var exceptionIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

        if (!instruction.IsCall || instruction.Operands.Count <= exceptionIndex)
            return;

        var exception = instruction.Operands[exceptionIndex];

        instruction.OpCode = OpCode.Throw;
        instruction.SetOperands(exception);
    }

    private static void RewriteBox(Instruction instruction)
    {
        // function name, result, class, address of value.
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, TypeAnalysisContext rawType, var value, ..])
            return;

        var boxedType = rawType is RuntimeClassTypeAnalysisContext rc ? rc.RepresentedType : rawType;
        if (result is LocalVariable resultLocal)
            resultLocal.Type ??= boxedType.AppContext.SystemTypes.SystemObjectType;

        instruction.OpCode = OpCode.Box;
        instruction.SetOperands(result, boxedType, value);
    }

    private static void RewriteTypeObject(Instruction instruction)
    {
        if (instruction.OpCode != OpCode.Call || instruction.Operands is not [_, var result, TypeAnalysisContext rawType, ..])
            return;

        instruction.OpCode = OpCode.GetType;
        var resolvedType = rawType switch
        {
            RuntimeTypeMetadataAnalysisContext nativeType => nativeType.RepresentedType,
            RuntimeClassTypeAnalysisContext rc => rc.RepresentedType,
            _ => rawType,
        };
        instruction.SetOperands(result, resolvedType);
    }

    internal static bool RecoverDynamicTypeObjects(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var calls = graph.Instructions.Where(i => i is
        {
            OpCode: OpCode.Call,
            Operands: [StringLiteral { Value: nameof(BaseKeyFunctionAddresses.il2cpp_vm_reflection_get_type_object) }, _, LocalVariable, ..]
        }).ToList();
        if (calls.Count == 0)
            return false;

        // Only single-definition values qualify. This pass also runs late in
        // recovery, when an out-of-SSA local may have several definitions.
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var multipleDefinitions = new HashSet<LocalVariable>();
        var uses = new Dictionary<LocalVariable, HashSet<Instruction>>();
        foreach (var instruction in graph.Instructions)
        {
            if (instruction.Destination is LocalVariable destination)
            {
                if (definitions.ContainsKey(destination))
                    multipleDefinitions.Add(destination);
                definitions[destination] = instruction;
            }
            foreach (var operand in instruction.Operands)
            {
                if (operand is LocalVariable local && ReferenceEquals(local, instruction.Destination))
                    continue;
                foreach (var used in ReadLocals(operand))
                {
                    if (!uses.TryGetValue(used, out var readers))
                        uses[used] = readers = [];
                    readers.Add(instruction);
                }
            }
        }

        var changed = false;
        foreach (var call in calls)
        {
            var chain = new List<Instruction>();
            var seen = new HashSet<LocalVariable>();
            IOperand current = call.Operands[2];
            var foundByvalArg = false;
            LocalVariable? receiver = null;
            while (current is LocalVariable local && seen.Add(local)
                && !multipleDefinitions.Contains(local) && definitions.TryGetValue(local, out var definition))
            {
                chain.Add(definition);
                if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] })
                    current = copied;
                else if (!foundByvalArg && definition is
                    { OpCode: OpCode.Add, Operands: [_, LocalVariable klass, Immediate offset] }
                    && offset.Value == 4L * method.AppContext.Binary.PointerSizeBytes)
                {
                    foundByvalArg = true;
                    current = klass;
                }
                else if (foundByvalArg && definition is
                    { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable obj, Addend: 0, Index: null, Scale: 0 }] }
                    && IsManagedObject(obj.Type))
                {
                    receiver = obj;
                    break;
                }
                else
                    break;
            }
            if (receiver == null)
                continue;

            var chainSet = new HashSet<Instruction>(chain) { call };
            // Changing native pointers into Type values is safe only if every
            // use belongs to this exact chain. Do not break other klass reads.
            if (seen.Any(local => uses.TryGetValue(local, out var readers) && readers.Any(i => !chainSet.Contains(i))))
                continue;
            var block = graph.Blocks.FirstOrDefault(b => b.Instructions.Contains(call));
            if (block == null || chain.Any(i => !block.Instructions.Contains(i)))
                continue;
            var first = chain[^1];
            var firstIndex = block.Instructions.IndexOf(first);
            var callIndex = block.Instructions.IndexOf(call);
            if (firstIndex >= callIndex || block.Instructions.Skip(firstIndex).Take(callIndex - firstIndex + 1)
                .Any(i => i.OpCode != OpCode.Nop && !chainSet.Contains(i)))
                continue;

            // Keep GetType at the original faulting object-header read. The
            // intervening chain contains only pointer copies and one addition.
            first.OpCode = OpCode.GetType;
            first.SetOperands(first.Operands[0], receiver);
            foreach (var intermediate in chain.Take(chain.Count - 1))
            {
                intermediate.OpCode = OpCode.Move;
                intermediate.SetOperands(intermediate.Operands[0], intermediate.Operands[1]);
            }
            call.OpCode = OpCode.Move;
            call.SetOperands(call.Operands[1], call.Operands[2]);
            foreach (var definition in chain.Append(call))
                if (definition.Destination is LocalVariable reflected)
                    reflected.Type = method.AppContext.SystemTypes.SystemTypeType;
            changed = true;
        }
        return changed;
    }

    private static bool IsManagedObject(TypeAnalysisContext? type) => type != null && !type.IsValueType
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);

    internal static IEnumerable<LocalVariable> ReadLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable local:
                yield return local;
                break;
            case MemoryOperand memory:
                if (memory.Base != null)
                    foreach (var local in ReadLocals(memory.Base)) yield return local;
                if (memory.Index != null)
                    foreach (var local in ReadLocals(memory.Index)) yield return local;
                break;
            case AddressOf address:
                foreach (var local in ReadLocals(address.Target)) yield return local;
                break;
            case FieldReference { Local: { } owner }:
                yield return owner;
                break;
            case ArrayAccess array:
                yield return array.Array;
                foreach (var local in ReadLocals(array.Index)) yield return local;
                break;
            case ArrayLength length:
                yield return length.Array;
                break;
        }
    }

    internal static MethodAnalysisContext? ResolveInternalCallName(ApplicationAnalysisContext appContext, string name)
    {
        var separator = name.IndexOf("::", StringComparison.Ordinal);

        if (separator < 0)
            return null;

        var typeName = name[..separator];
        var signature = name[(separator + 2)..];
        var parenthesis = signature.IndexOf('(');
        var methodName = parenthesis < 0 ? signature : signature[..parenthesis];

        var typeDefinition = appContext.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(typeName)
            ?? (typeName.Contains('/') ? appContext.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(typeName.Replace('/', '+')) : null)
            ?? (typeName.Contains('+') ? appContext.LibCpp2IlContext.ReflectionCache.GetTypeByFullName(typeName.Replace('+', '/')) : null);
        if (typeDefinition == null || appContext.ResolveContextForType(typeDefinition) is not { } type)
            return null;

        var candidates = type.Methods.Where(m => m.Name == methodName).ToList();

        if (candidates.Count <= 1)
            return candidates.FirstOrDefault();

        // Overloaded, so fall back on the parameter list in the name
        var parameters = parenthesis < 0 ? "" : signature[(parenthesis + 1)..].TrimEnd(')');
        var parts = parameters.Length == 0 ? [] : parameters.Split(',').Select(p => p.Trim()).ToArray();
        var byParameterCount = candidates.Where(m => m.Parameters.Count == parts.Length).ToList();

        if (byParameterCount.Count == 1)
            return byParameterCount[0];
        if (byParameterCount.Count == 0 || parts.Length == 0)
            return null;

        // Disambiguate overloads with the same arity by exact parameter type full names.
        var byParameterTypes = byParameterCount.Where(m =>
        {
            for (var i = 0; i < parts.Length; i++)
            {
                var expected = parts[i].Replace('/', '+');
                var actual = m.Parameters[i].ParameterType.FullName.Replace('/', '+');
                if (!string.Equals(actual, expected, StringComparison.Ordinal))
                    return false;
            }
            return true;
        }).ToList();

        return byParameterTypes.Count == 1 ? byParameterTypes[0] : null;
    }

    private static void RewriteObjectNew(Instruction instruction, MethodAnalysisContext method, string name)
    {
        // Needs the function name, the result, and the class argument.
        if (instruction.OpCode != OpCode.Call || instruction.Operands.Count < 3)
            return;

        var result = instruction.Operands[1];
        var klass = instruction.Operands[2] is RuntimeClassTypeAnalysisContext rc ? rc.RepresentedType : instruction.Operands[2];

        var address = method.AppContext.GetOrCreateKeyFunctionAddresses().Pairs.FirstOrDefault(pair => pair.Key == name).Value;
        instruction.NativeAllocatorInitializesClass = X86ObjectAllocatorInitialization.Prove(method.AppContext, address);

        instruction.OpCode = OpCode.Newobj;
        instruction.SetOperands(result, klass);
        if (result is LocalVariable resultLocal && klass is TypeAnalysisContext klassType
            && ObjectAllocationRecovery.CanAllocate(klassType))
            resultLocal.Type = klassType;
    }
}
