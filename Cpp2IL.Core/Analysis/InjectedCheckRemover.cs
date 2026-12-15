using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Remove null and bounds checks which are explicit in il2cpp but implicit in IL
public static class InjectedCheckRemover
{
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!);

    public static void Run(ISILControlFlowGraph cfg)
    {
        var defOf = BuildDefMap(cfg);
        var removedAny = false;

        foreach (var block in cfg.Blocks)
        {
            if (block.BlockType != BlockType.TwoWay || block.Instructions.Count == 0)
                continue;

            var terminator = block.Instructions[^1];

            if (terminator.OpCode != OpCode.ConditionalJump)
                continue;

            if (terminator.Operands[0] is not Block target || GetInjectedThrowType(target) is not { } thrownType)
                continue;

            if (terminator.Operands[1] is not LocalVariable condition
                || !defOf.TryGetValue(condition, out var definition)
                || !IsInjectedCheck(definition, thrownType)
                || !HasImmediateEquivalentAccess(block, target, definition, thrownType))
                continue;

            terminator.OpCode = OpCode.Nop;
            terminator.SetOperands();

            block.Successors.Remove(target);
            target.Predecessors.Remove(block);
            block.CalculateBlockType();
            removedAny = true;
        }

        if (!removedAny)
            return;

        // delete any throw blocks
        cfg.RemoveUnreachableBlocks();
        DeadCodeEliminator.Run(cfg);
    }

    private static bool IsInjectedCheck(Instruction definition, string thrownType) =>
        thrownType switch
        {
            "System.NullReferenceException" => definition is { OpCode: OpCode.CheckEqual } && definition.Operands[2] is Immediate { Value: 0 },
            "System.IndexOutOfRangeException" => definition.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual,
            _ => false
        };

    // Removing a guard is safe only if the very next operation performs the
    // same check. A later dereference, or an unrelated comparison before a
    // bounds throw, is insufficient: side effects and exceptions have an order.
    private static bool HasImmediateEquivalentAccess(Block guard, Block throwBlock, Instruction comparison, string exception)
    {
        if (guard.Successors.Count != 2 || guard.Successors.FirstOrDefault(b => b != throwBlock) is not { } continuation)
            return false;
        var next = continuation.Instructions.FirstOrDefault(i => i.OpCode != OpCode.Nop);
        if (next is not { OpCode: OpCode.Move, Operands: [var destination, var source] })
            return false;

        if (exception == "System.NullReferenceException" && comparison.Operands[1] is LocalVariable receiver)
        {
            if (source is FieldReference { Field.IsStatic: false } field && ReferenceEquals(field.Local, receiver)
                || source is ArrayLength length && ReferenceEquals(length.Array, receiver)
                || source is ArrayAccess access && ReferenceEquals(access.Array, receiver) && !DeadCodeEliminator.MayFault(access.Index))
                return true;
            return !DeadCodeEliminator.MayFault(source) && (destination is FieldReference { Field.IsStatic: false } store && ReferenceEquals(store.Local, receiver)
                || destination is ArrayAccess element && ReferenceEquals(element.Array, receiver) && !DeadCodeEliminator.MayFault(element.Index));
        }

        if (exception != "System.IndexOutOfRangeException" || comparison.OpCode != OpCode.CheckGreaterOrEqual
            || comparison.Operands[2] is not ArrayLength bound)
            return false;
        var checkedIndex = comparison.Operands[1];
        var elementAccess = source as ArrayAccess ?? destination as ArrayAccess;
        return elementAccess != null && ReferenceEquals(elementAccess.Array, bound.Array)
            && ReferenceEquals(elementAccess.Index, checkedIndex)
            && (source is ArrayAccess || !DeadCodeEliminator.MayFault(source));
    }

    // The full name of the exception if this block does nothing but throw an injected check's exception, else null.
    private static string? GetInjectedThrowType(Block block)
    {
        string? thrown = null;

        foreach (var instruction in block.Instructions)
        {
            switch (instruction.OpCode)
            {
                case OpCode.Nop or OpCode.Interrupt:
                case OpCode.Return when thrown != null:
                    continue;

                case OpCode.Throw when thrown == null
                    && instruction.Operands is [TypeAnalysisContext { FullName: "System.NullReferenceException" or "System.IndexOutOfRangeException" } exception]:
                    thrown = exception.FullName;
                    continue;

                default:
                    return null;
            }
        }

        return thrown;
    }

    private static Dictionary<LocalVariable, Instruction> BuildDefMap(ISILControlFlowGraph cfg)
    {
        var defs = new Dictionary<LocalVariable, Instruction>();

        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable local)
                defs[local] = instruction;

        return defs;
    }
}
