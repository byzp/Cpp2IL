using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class ObjectAllocationRecovery
{
    internal static bool ResolveKnownTypes(MethodAnalysisContext context)
    {
        var instructions = context.ControlFlowGraph!.Instructions;
        var definitions = MetadataValueProof.Definitions(instructions);
        var changed = false;
        foreach (var instruction in instructions)
        {
            if (instruction is { OpCode: OpCode.Newobj, Operands: [LocalVariable directResult, TypeAnalysisContext rawDirectType] })
            {
                var directType = rawDirectType is RuntimeClassTypeAnalysisContext rtc ? rtc.RepresentedType : rawDirectType;
                if (CanAllocate(directType, context))
                {
                    if (!ReferenceEquals(rawDirectType, directType))
                    {
                        instruction.SetOperand(1, directType);
                        changed = true;
                    }
                    if (!ReferenceEquals(directResult.Type, directType))
                    {
                        directResult.Type = directType;
                        changed = true;
                    }
                }
                continue;
            }
            if (instruction is not { OpCode: OpCode.Newobj, Operands: [LocalVariable result, LocalVariable klass] }
                || MetadataValueProof.ExactType(klass, definitions, context) is not { } type || !CanAllocate(type, context)) continue;
            // Consume the proven token while SSA still describes every input.
            // This does not load or manufacture an Il2CppClass* in managed code.
            // The original metadata initializer and any other use remain live.
            instruction.SetOperand(1, type);
            result.Type = type;
            changed = true;
        }
        return changed;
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
        if (type is RuntimeClassTypeAnalysisContext rtcAlloc) type = rtcAlloc.RepresentedType;
        if (type is not TypeAnalysisContext exact || !CanAllocate(exact, context))
            throw new DecompilerException("Cannot prove an ordinary concrete reference type for object allocation");
        return exact;
    }

    internal static bool CanAllocate(TypeAnalysisContext type, MethodAnalysisContext? method = null) =>
        KeyFunctionRecovery.IsInstTarget(type)
        && (method is OpenGenericSharedMethodAnalysisContext
            ? MetadataValueProof.IsValidClassTokenInMethod(type, method)
            : !ContainsGenericVariable(type))
        && !type.IsValueType && !type.IsAbstract && !type.IsInterface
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
                && !(!SameType(current, type) && (definition.Attributes & TypeAttributes.BeforeFieldInit) != 0)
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
        if (context.Name == ".cctor" && context.DeclaringType is { } decl && SameTypeOrGenericDef(decl, type)) return true;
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
        && context.DeclaringType is { } declaring && SameTypeOrGenericDef(declaring, type);

    private static bool SameTypeOrGenericDef(TypeAnalysisContext declaring, TypeAnalysisContext type)
    {
        if (SameType(declaring, type)) return true;
        if (declaring.GenericParameters.Count > 0 && type is GenericInstanceTypeAnalysisContext git
            && ReferenceEquals(git.GenericType, declaring)
            && git.GenericArguments.Count == declaring.GenericParameters.Count)
        {
            for (var i = 0; i < declaring.GenericParameters.Count; i++)
                if (!SameType(git.GenericArguments[i], declaring.GenericParameters[i]))
                    return false;
            return true;
        }
        return false;
    }

    internal static Instruction? FindConstructorCall(MethodAnalysisContext context, Instruction allocation, TypeAnalysisContext type)
    {
        var cfg = context.ControlFlowGraph!;
        var block = cfg.FindBlockByInstruction(allocation);
        if (block == null) return null;
        var index = block.Instructions.IndexOf(allocation) + 1;
        var visited = new HashSet<Block>();
        var definitions = new HashSet<LocalVariable>();
        HashSet<LocalVariable>? targetNullChecks = null;
        while (visited.Add(block))
        {
            var jumpedGuard = false;
            for (; index < block.Instructions.Count; index++)
            {
                var candidate = block.Instructions[index];
                if (candidate is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true } ctor, ..] })
                {
                    var receiver = candidate.OpCode == OpCode.CallVoid ? 1 : 2;
                    if (candidate.IsVirtualCall || !SameType(ctor.DeclaringType!, type) || candidate.Operands.Count < receiver + 1 + ctor.Parameters.Count
                        || !ReferenceEquals(candidate.Operands[receiver], allocation.Operands[0])) return null;
                    // Any skipped non-allocation null check is ONLY valid for a proven virtual delegate
                    // binding (`dup; ldvirtftn` throws NullReferenceException on the exact same target).
                    if (targetNullChecks != null
                        && !(type.IsDelegate && candidate.IsVirtualDelegateMethod
                            && candidate.Operands.Count > receiver + 1
                            && candidate.Operands[receiver + 1] is LocalVariable targetLocal
                            && targetNullChecks.All(c => ReferenceEquals(c, targetLocal))))
                        return null;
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
                    // A managed newobj is guaranteed non-null (throws OutOfMemoryException
                    // on allocation failure, matching il2cpp_codegen_object_new). Any
                    // immediately intervening null-check branch on the freshly allocated
                    // reference is dead on the non-null path once fused.
                    return candidate;
                }
                if (candidate.OpCode == OpCode.Nop) continue;
                if (candidate.OpCode == OpCode.NullCheck && candidate.Operands.Count >= 1
                    && candidate.Operands[0] is LocalVariable nullChecked)
                {
                    if (ReferenceEquals(nullChecked, allocation.Operands[0])) continue;
                    if (type.IsDelegate) { (targetNullChecks ??= []).Add(nullChecked); continue; }
                    return null;
                }
                if (candidate.OpCode == OpCode.Jump && index == block.Instructions.Count - 1 && block.Successors.Count == 1) continue;
                // Recognize an injected null-test guard on the freshly allocated object (or on the
                // virtual delegate target when type.IsDelegate):
                //   IntegerTestFlag zf, obj, obj, 64, 0  (or CheckEqual zf, obj, 0)
                //   ConditionalJump throwBlock, zf       (where throwBlock only throws NullReferenceException)
                if (candidate is { OpCode: OpCode.IntegerTestFlag, Operands: [LocalVariable flag, LocalVariable left, LocalVariable right, Immediate { Value: 64 }, Immediate { Value: 0 }] }
                    && ReferenceEquals(left, right)
                    && (ReferenceEquals(left, allocation.Operands[0]) || type.IsDelegate)
                    && index + 1 < block.Instructions.Count
                    && TryMatchAllocatedNullJump(cfg, block, block.Instructions[index + 1], flag, out var nonNullSuccessor))
                {
                    if (nonNullSuccessor.Predecessors is not [{ } onlyPred] || onlyPred != block) return null;
                    if (!ReferenceEquals(left, allocation.Operands[0])) (targetNullChecks ??= []).Add(left);
                    block = nonNullSuccessor;
                    index = 0;
                    jumpedGuard = true;
                    break;
                }
                if (candidate is { OpCode: OpCode.CheckEqual, Operands: [LocalVariable eqFlag, LocalVariable eqLeft, Immediate { Value: 0 }] }
                    && (ReferenceEquals(eqLeft, allocation.Operands[0]) || type.IsDelegate)
                    && index + 1 < block.Instructions.Count
                    && TryMatchAllocatedNullJump(cfg, block, block.Instructions[index + 1], eqFlag, out var eqNonNull))
                {
                    if (eqNonNull.Predecessors is not [{ } onlyPred2] || onlyPred2 != block) return null;
                    if (!ReferenceEquals(eqLeft, allocation.Operands[0])) (targetNullChecks ??= []).Add(eqLeft);
                    block = eqNonNull;
                    index = 0;
                    jumpedGuard = true;
                    break;
                }
                if (candidate is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, var value] }
                    || !PureValue(value) || ReferenceEquals(destination, allocation.Operands[0])
                    || DeadCodeEliminator.UsedLocals(candidate).Contains((LocalVariable)allocation.Operands[0])) return null;
                definitions.Add(destination);
            }
            if (jumpedGuard) continue;
            if (block.Successors is not [{ } successor] || successor.Predecessors is not [{ } predecessor] || predecessor != block) return null;
            block = successor; index = 0;
        }
        return null;
    }

    private static bool TryMatchAllocatedNullJump(ISILControlFlowGraph cfg, Block guard, Instruction jump, LocalVariable flag, out Block nonNullSuccessor)
    {
        nonNullSuccessor = null!;
        if (jump.OpCode != OpCode.ConditionalJump || !ReferenceEquals(jump.Operands[1], flag)
            || guard.Successors.Count != 2) return false;
        var target = jump.Operands[0] switch
        {
            Block b => b,
            Instruction ins => cfg.FindBlockByInstruction(ins),
            _ => null,
        };
        if (target == null || !guard.Successors.Contains(target)) return false;
        if (!OnlyThrowsNullReference(target)) return false;
        // Also ensure flag is not read elsewhere.
        if (cfg.Instructions.Any(i => !ReferenceEquals(i, jump) && DeadCodeEliminator.UsedLocals(i).Contains(flag))) return false;
        nonNullSuccessor = guard.Successors.Single(s => s != target);
        return true;
    }

    private static bool OnlyThrowsNullReference(Block block)
    {
        var sawThrow = false;
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Interrupt) continue;
            if (ins.OpCode == OpCode.Return && sawThrow) continue;
            if (ins.OpCode == OpCode.Throw && !sawThrow && (ins.Operands is [TypeAnalysisContext { FullName: "System.NullReferenceException" }]
                || ins.Operands is [MethodAnalysisContext { Name: ".ctor", Parameters.Count: 0, DeclaringType.FullName: "System.NullReferenceException" }]))
            {
                sawThrow = true;
                continue;
            }
            return false;
        }
        return sawThrow;
    }

    private static bool PureValue(IOperand operand) => operand is LocalVariable or Immediate or FloatLiteral or DoubleLiteral
        or StringLiteral or RuntimeMethodInfoAnalysisContext or AddressOf { Target: LocalVariable };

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
