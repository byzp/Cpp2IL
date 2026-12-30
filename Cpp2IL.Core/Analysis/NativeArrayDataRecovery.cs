using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// An empty array still has a data address. ldelema 0 would add a bounds
// exception; a span's stored reference preserves that address without a load.
internal static class NativeArrayDataRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || method.ControlFlowGraph is not { } graph) return false;
        var instructions = graph.Instructions.ToArray();
        var definitions = instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!)
            .ToDictionary(group => group.Key, group => group.ToArray());
        var changed = false;
        DominatorInfo? dominators = null;
        HashSet<LocalVariable>? aliases = null;
        foreach (var instruction in instructions)
        {
            if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable destination, LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array, Immediate { Value: 32 }] }
                || !arrayType.ElementType.IsValueType || NativeScalarValueLayout.Width(arrayType.ElementType) == null || arrayType.ElementType.IsEnumType
                || destination.ParameterIndex != null || destination.IsThis || destination.IsMethodInfo
                || !definitions.TryGetValue(destination, out var writes) || writes.Length != 1
                || !NonNullReceiverProof.Prove(method, instruction, array)
                || instructions.Any(consumer => consumer.EnumerateReadLocals().Contains(destination) && !After(instruction, consumer))
                || !ReferencesOnly(destination, arrayType.ElementType)
                || !TryGetApis(arrayType, out var span, out var constructor, out var reference)) continue;
            var block = graph.FindBlockByInstruction(instruction)!;
            var value = new LocalVariable("arraySpan" + method.Locals.Count, new Register(null, "arraySpan"), span);
            method.Locals.Add(value);
            var position = block.Instructions.IndexOf(instruction);
            block.Instructions.Insert(position, new Instruction(-1, OpCode.CallVoid, constructor, value, array));
            instruction.OpCode = OpCode.Call;
            instruction.SetOperands(reference, destination, value);
            instruction.ManagedCallTarget = reference;
            foreach (var alias in aliases!) alias.Type = reference.ReturnType;
            changed = true;
        }
        return changed;

        bool After(Instruction producer, Instruction consumer)
        {
            var from = graph.FindBlockByInstruction(producer); var to = graph.FindBlockByInstruction(consumer);
            return from != null && to != null && (from == to ? from.Instructions.IndexOf(producer) < from.Instructions.IndexOf(consumer)
                : (dominators ??= new DominatorInfo(graph)).Dominates(from, to));
        }

        bool ReferencesOnly(LocalVariable value, TypeAnalysisContext element)
        {
            var pending = new Queue<LocalVariable>(); pending.Enqueue(value);
            var seen = new HashSet<LocalVariable> { value }; var used = false;
            while (pending.Count != 0)
            {
                var current = pending.Dequeue();
                if (!definitions.TryGetValue(current, out var producers) || producers.Length != 1
                    || current.ParameterIndex != null || current.IsThis || current.IsMethodInfo) return false;
                foreach (var consumer in instructions)
                for (var index = 0; index < consumer.Operands.Count; index++)
                {
                    var operand = consumer.Operands[index];
                    if (index == consumer.DestinationOperandIndex && operand is LocalVariable
                        || !Instruction.EnumerateOperandLocals(operand).Contains(current)) continue;
                    used = true;
                    if (!After(producers[0], consumer)) return false;
                    if (consumer is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable source] }
                        && ReferenceEquals(source, current) && (Compatible(copy.Type, element)
                            || copy.Type is PointerTypeAnalysisContext aliasPointer && NativeScalarValueLayout.Width(aliasPointer.ElementType) is { } width
                            && width == NativeScalarValueLayout.Width(element)))
                    { if (seen.Add(copy)) pending.Enqueue(copy); continue; }
                    if (operand is MemoryOperand { Base: LocalVariable origin, Index: null } memory
                        && ReferenceEquals(origin, current) && !memory.IsLocalStorage && memory.WidthBits is 8 or 16 or 32 or 64) continue;
                    if (ReferenceEquals(operand, current) && consumer.OpCode == OpCode.Return && Compatible(method.ReturnType, element)) continue;
                    if (ReferenceEquals(operand, current) && consumer.IsCall && consumer.Operands[0] is MethodAnalysisContext target)
                    {
                        var argument = index - (consumer.OpCode == OpCode.Call ? 2 : 1) - (target.IsStatic ? 0 : 1);
                        if (argument >= 0 && argument < target.Parameters.Count
                            && (Compatible(target.Parameters[argument].ParameterType, element)
                                || target.Parameters[argument].ParameterType is PointerTypeAnalysisContext argumentPointer
                                && NativeMethodInfoDispatchRecovery.SameType(argumentPointer.ElementType, element))) continue;
                    }
                    return false;
                }
            }
            aliases = seen;
            return used;
        }
    }

    private static bool Compatible(TypeAnalysisContext? type, TypeAnalysisContext element) => type is ByRefTypeAnalysisContext reference
        && NativeMethodInfoDispatchRecovery.SameType(reference.ElementType, element);

    private static bool TryGetApis(SzArrayTypeAnalysisContext array, out GenericInstanceTypeAnalysisContext span,
        out MethodAnalysisContext constructor, out MethodAnalysisContext reference)
    {
        span = null!; constructor = reference = null!;
        if (!array.AppContext.AssembliesByName.TryGetValue("mscorlib", out var core)
            || core.GetTypeByFullName("System.Span`1") is not { IsValueType: true, IsSealed: true, GenericParameters.Count: 1 } type
            || type.Methods.Any(method => method.Name == ".cctor")) return false;
        var constructors = type.Methods.Where(method => method.Name == ".ctor" && !method.IsStatic && method.IsVoid
            && method.Visibility == MethodAttributes.Public && method.GenericParameters.Count == 0
            && (method.Attributes & MethodAttributes.PinvokeImpl) == 0 && (method.ImplAttributes & MethodImplAttributes.Synchronized) == 0
            && method.Parameters is [{ ParameterType: SzArrayTypeAnalysisContext parameter }]
            && parameter.ElementType == type.GenericParameters[0]).ToArray();
        var marshal = core.GetTypeByFullName("System.Runtime.InteropServices.MemoryMarshal");
        if (marshal == null || marshal.Methods.Any(method => method.Name == ".cctor")) return false;
        var references = marshal.Methods.Where(method => method.Name == "GetReference"
            && method.IsStatic && method.Visibility == MethodAttributes.Public && method.GenericParameters.Count == 1
            && (method.Attributes & MethodAttributes.PinvokeImpl) == 0 && (method.ImplAttributes & MethodImplAttributes.Synchronized) == 0
            && method.Parameters is [{ ParameterType: GenericInstanceTypeAnalysisContext parameter }]
            && ReferenceEquals(parameter.GenericType, type) && parameter.GenericArguments.Count == 1
            && parameter.GenericArguments[0] == method.GenericParameters[0]
            && method.ReturnType is ByRefTypeAnalysisContext returned && returned.ElementType == method.GenericParameters[0]).ToArray();
        if (constructors.Length != 1 || references is not { Length: 1 }) return false;
        span = new GenericInstanceTypeAnalysisContext(type, [array.ElementType]);
        constructor = new ConcreteGenericMethodAnalysisContext(constructors[0], [array.ElementType], []);
        reference = new ConcreteGenericMethodAnalysisContext(references[0], [], [array.ElementType]);
        return true;
    }
}
