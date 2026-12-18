using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class ObjectAllocationRecovery
{
    internal static void ResolveKnownTypes(MethodAnalysisContext context)
    {
        var instructions = context.ControlFlowGraph!.Instructions;
        var definitions = MetadataValueProof.Definitions(instructions);
        foreach (var instruction in instructions)
        {
            if (instruction is not { OpCode: OpCode.Newobj, Operands: [LocalVariable result, LocalVariable klass] }
                || MetadataValueProof.ExactType(klass, definitions) is not { } type || !CanAllocate(type)) continue;
            // Consume the proven token while SSA still describes every input.
            // This does not load or manufacture an Il2CppClass* in managed code.
            // The original metadata initializer and any other use remain live.
            instruction.SetOperand(1, type);
            result.Type = type;
        }
    }

    internal static TypeAnalysisContext ResolveType(MethodAnalysisContext context, Instruction allocation)
    {
        if (allocation.Operands is not [LocalVariable, var type])
            throw new DecompilerException("Object allocation requires an exact managed destination and type");
        if (type is LocalVariable)
        {
            var definitions = context.ControlFlowGraph!.Instructions.Where(i => i.Destination is LocalVariable)
                .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
            var seen = new HashSet<LocalVariable>();
            while (type is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] }) type = source;
        }
        if (type is not TypeAnalysisContext exact || !CanAllocate(exact))
            throw new DecompilerException("Cannot prove an ordinary concrete reference type for object allocation");
        return exact;
    }

    private static bool CanAllocate(TypeAnalysisContext type) => KeyFunctionRecovery.IsInstTarget(type) && !ContainsGenericVariable(type)
        && !type.IsValueType && !type.IsAbstract && !type.IsInterface && !type.IsDelegate
        && type is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext) && type.FullName != "System.String";

    internal static void RequireInitializedHierarchy(MethodAnalysisContext context, Instruction allocation, TypeAnalysisContext type)
    {
        var cfg = context.ControlFlowGraph!;
        var block = cfg.FindBlockByInstruction(allocation) ?? throw new DecompilerException("Object allocation is outside the control-flow graph");
        var hierarchy = new HashSet<TypeAnalysisContext>();
        for (var current = type; current != null; current = current.BaseType)
        {
            if (!hierarchy.Add(current)) throw new DecompilerException("Cyclic object allocation type hierarchy");
            if ((current.Attributes & TypeAttributes.Import) != 0 || current.FullName == "System.__ComObject")
                throw new DecompilerException("Cannot recover native COM object allocation as managed uninitialized allocation");
            var definition = current is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : current;
            if (definition.Methods.Any(m => m.Name == ".cctor")
                && !(allocation.NativeAllocatorInitializesClass && SameType(current, type))
                && !IsExecutingOwnInitializer(context, current)
                && !InitializedOnEveryPath(block, block.Instructions.IndexOf(allocation), current))
                throw new DecompilerException("Object allocation class initialization order is not proven");
        }
    }

    private static bool InitializedOnEveryPath(Block block, int end, TypeAnalysisContext type)
    {
        // Walk backwards until an initializer cuts each incoming path. An
        // uncut path to entry disproves initialization; cycles don't recurse.
        var pending = new Stack<(Block Block, int End)>(); pending.Push((block, end));
        var visited = new HashSet<Block>();
        while (pending.Count != 0)
        {
            var (current, before) = pending.Pop();
            if (!visited.Add(current)) continue;
            if (current.Instructions.Take(before).Any(i => i is { OpCode: OpCode.RunClassConstructor, Operands: [TypeAnalysisContext initialized] }
                && SameType(initialized, type))) continue;
            if (current.Predecessors.Count == 0) return false;
            foreach (var predecessor in current.Predecessors) pending.Push((predecessor, predecessor.Instructions.Count));
        }
        return true;
    }

    internal static bool IsInitializedBefore(MethodAnalysisContext context, Instruction before, TypeAnalysisContext type)
    {
        if (context.Name == ".cctor" && ReferenceEquals(context.DeclaringType, type)) return true;
        var definition = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : type;
        if (!definition.Methods.Any(m => m.Name == ".cctor")) return true;
        var block = context.ControlFlowGraph!.FindBlockByInstruction(before);
        return block != null && InitializedOnEveryPath(block, block.Instructions.IndexOf(before), type);
    }

    // The current thread is already inside this exact initializer. A CLR
    // uninitialized allocation can reenter it without running it again.
    // Other types and base types still require proof on every incoming path.
    private static bool IsExecutingOwnInitializer(MethodAnalysisContext context, TypeAnalysisContext type) =>
        context.Name == ".cctor" && context.IsStatic && context.IsVoid && context.Parameters.Count == 0
        && context.DeclaringType is { } declaring && SameType(declaring, type);

    internal static Instruction? FindConstructorCall(MethodAnalysisContext context, Instruction allocation, TypeAnalysisContext type)
    {
        var cfg = context.ControlFlowGraph!;
        var block = cfg.FindBlockByInstruction(allocation);
        if (block == null) return null;
        var index = block.Instructions.IndexOf(allocation) + 1;
        var visited = new HashSet<Block>();
        var definitions = new HashSet<LocalVariable>();
        while (visited.Add(block))
        {
            for (; index < block.Instructions.Count; index++)
            {
                var candidate = block.Instructions[index];
                if (candidate is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true } ctor, ..] })
                {
                    var receiver = candidate.OpCode == OpCode.CallVoid ? 1 : 2;
                    if (candidate.IsVirtualCall || !SameType(ctor.DeclaringType!, type) || candidate.Operands.Count < receiver + 1 + ctor.Parameters.Count
                        || !ReferenceEquals(candidate.Operands[receiver], allocation.Operands[0])) return null;
                    // A constructor can write through a ref/out argument. Hoisting
                    // it before a local copy could change the copied old value,
                    // including when the argument is an alias to that storage.
                    if (definitions.Count != 0 && ctor.Parameters.Any(p => p.ParameterType is ByRefTypeAnalysisContext)) return null;
                    foreach (var argument in candidate.Operands.Skip(receiver + 1).Take(ctor.Parameters.Count))
                        if (!PureValue(argument) || argument is LocalVariable local && definitions.Contains(local)
                            || ReferenceEquals(argument, allocation.Operands[0])
                            || argument is AddressOf { Target: LocalVariable addressed }
                                && (definitions.Contains(addressed) || ReferenceEquals(addressed, allocation.Operands[0]))) return null;
                    if (candidate.OpCode == OpCode.Call && candidate.Operands[1] is LocalVariable result
                        && cfg.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(result))) return null;
                    return candidate;
                }
                if (candidate.OpCode == OpCode.Nop) continue;
                if (candidate.OpCode == OpCode.Jump && index == block.Instructions.Count - 1 && block.Successors.Count == 1) continue;
                if (candidate is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, var value] }
                    || !PureValue(value) || ReferenceEquals(destination, allocation.Operands[0])
                    || DeadCodeEliminator.UsedLocals(candidate).Contains((LocalVariable)allocation.Operands[0])) return null;
                definitions.Add(destination);
            }
            if (block.Successors is not [{ } successor] || successor.Predecessors is not [{ } predecessor] || predecessor != block) return null;
            block = successor; index = 0;
        }
        return null;
    }

    private static bool PureValue(IOperand operand) => operand is LocalVariable or Immediate or FloatLiteral or DoubleLiteral
        or AddressOf { Target: LocalVariable };

    private static bool ContainsGenericVariable(TypeAnalysisContext type) => type switch
    {
        GenericParameterTypeAnalysisContext => true,
        GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.Any(ContainsGenericVariable),
        WrappedTypeAnalysisContext wrapped => ContainsGenericVariable(wrapped.ElementType),
        _ => type.GenericParameters.Count != 0,
    };

    private static bool SameType(TypeAnalysisContext left, TypeAnalysisContext right) => ReferenceEquals(left, right)
        || left is GenericInstanceTypeAnalysisContext a && right is GenericInstanceTypeAnalysisContext b
        && ReferenceEquals(a.GenericType, b.GenericType) && a.GenericArguments.Count == b.GenericArguments.Count
        && a.GenericArguments.Zip(b.GenericArguments, SameType).All(same => same);
}
