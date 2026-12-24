using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Removes pure instructions whose result is never used. This eliminates, among other things, the
/// dead flag/temporary computations the x86 lifter emits eagerly for every comparison - a single
/// <c>cmp</c>/<c>test</c> produces all of CF/OF/SF/ZF/PF plus scratch temporaries, but the branch
/// that follows only consumes one of them.
///
/// Must run while the graph is still in SSA form (every local is assigned exactly once), so that a
/// global use count of zero is sufficient to prove a definition dead. A dependency walk also removes
/// pure cycles that feed no observable operation. Instructions are turned into
/// nops rather than spliced out; the structural cleanup happens later, out of SSA, where it is safe
/// for phi nodes.
/// </summary>
public static class DeadCodeEliminator
{
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!);

    public static void Run(ISILControlFlowGraph cfg)
    {
        // Removing a dead definition can make its operands dead in turn, so iterate to a fixpoint.
        // This is monotonic (each pass only nops instructions) and therefore always terminates.
        var changed = true;
        while (changed)
        {
            changed = false;

            var useCounts = CountUses(cfg);
            var readStorage = new HashSet<string>();
            foreach (var instruction in cfg.Instructions)
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                // A by-value call reads the whole physical storage local.
                // Its preceding byte stores remain live even when there is
                // no separate MemoryOperand load before the call.
                if (operand is LocalVariable { Register.IsStorage: true } whole
                    && !ReferenceEquals(instruction.Destination, whole))
                    readStorage.Add(whole.Register.Name);
                if (operand is AddressOf { Target: LocalVariable { Register.IsStorage: true } addressed })
                    readStorage.Add(addressed.Register.Name);
                var memory = (operand is AddressOf address ? address.Target : operand) as MemoryOperand?;
                if (memory is not { IsLocalStorage: true, Base: LocalVariable storage }) continue;
                if (index != 0 || instruction.OpCode != OpCode.Move || operand is AddressOf)
                    readStorage.Add(storage.Register.Name);
            }

            foreach (var block in cfg.Blocks)
            {
                foreach (var instruction in block.Instructions)
                {
                    if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsLocalStorage: true, Base: LocalVariable storage }, var value] }
                        && !readStorage.Contains(storage.Register.Name) && !MayFault(value))
                    {
                        instruction.OpCode = OpCode.Nop; instruction.SetOperands(); changed = true; continue;
                    }
                    if (!IsRemovable(instruction.OpCode) || instruction.Operands.Any(MayFault))
                        continue;

                    // Only definitions of a register local are candidates. Stores have a memory or
                    // field destination (Destination is not a local) and are never dead.
                    if (instruction.Destination is not LocalVariable destination)
                        continue;

                    if (useCounts.TryGetValue(destination, out var count) && count > 0)
                        continue;

                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    changed = true;
                }
            }
            changed |= RemoveUnusedCycles(cfg);
        }
    }

    private static bool RemoveUnusedCycles(ISILControlFlowGraph cfg)
    {
        var instructions = cfg.Blocks.SelectMany(block => block.Instructions).Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        var live = new HashSet<Instruction>();
        var pending = new Queue<Instruction>();
        foreach (var instruction in instructions)
        {
            if (instruction.Destination is LocalVariable destination)
            {
                if (!definitions.TryGetValue(destination, out var producers)) definitions[destination] = producers = [];
                producers.Add(instruction);
            }
            // Keep every effect, potentially faulting operand and control-flow
            // operation, then keep all definitions supplying their actual reads.
            if (!IsRemovable(instruction.OpCode) || instruction.Destination is not LocalVariable || instruction.Operands.Any(MayFault))
            { live.Add(instruction); pending.Enqueue(instruction); }
        }
        while (pending.Count != 0)
            foreach (var local in UsedLocals(pending.Dequeue()))
                if (definitions.TryGetValue(local, out var producers))
                    foreach (var producer in producers)
                        if (live.Add(producer)) pending.Enqueue(producer);

        var changed = false;
        foreach (var instruction in instructions)
            if (!live.Contains(instruction))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
                changed = true;
            }
        return changed;
    }

    private static Dictionary<LocalVariable, int> CountUses(ISILControlFlowGraph cfg)
    {
        var counts = new Dictionary<LocalVariable, int>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                foreach (var used in UsedLocals(instruction))
                    counts[used] = counts.TryGetValue(used, out var c) ? c + 1 : 1;

        return counts;
    }

    /// <summary>
    /// Every local read by the instruction. The single write position - a plain local destination -
    /// is excluded. Memory and field operands always contribute their address/object locals as
    /// reads, even when they are the destination of a store.
    /// </summary>
    internal static IEnumerable<LocalVariable> UsedLocals(Instruction instruction)
    {
        var writeIndex = instruction.Destination is LocalVariable ? instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0 : -1;
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            if (index == writeIndex) continue;
            if (index == 1 && instruction is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }) continue;
            foreach (var local in OperandLocals(instruction.Operands[index])) yield return local;
        }
    }

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable local:
                yield return local;
                break;
            case MemoryOperand memory:
                if (memory.Base != null)
                    foreach (var local in OperandLocals(memory.Base)) yield return local;
                if (memory.Index != null)
                    foreach (var local in OperandLocals(memory.Index)) yield return local;
                break;
            // A static field uses no application storage-pointer local.
            case FieldReference { Field.IsStatic: false, Local: { } owner }:
                yield return owner;
                break;
            case AddressOf address:
                foreach (var local in OperandLocals(address.Target)) yield return local;
                break;
            case ArrayAccess access:
                yield return access.Array;
                foreach (var local in OperandLocals(access.Index)) yield return local;
                break;
            case ArrayLength length:
                yield return length.Array;
                break;
        }
    }

    // Loads and managed addresses can throw even if their result is unused.
    // Static field loads can also run a type initializer. Keep them in order.
    internal static bool MayFault(IOperand operand) => operand switch
    {
        MemoryOperand { IsLocalStorage: true } => false,
        MemoryOperand { Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext }, Index: null, Scale: 0, Addend: >= 0 and <= 0x400 } => false,
        MemoryOperand or FieldReference or ArrayAccess or ArrayLength => true,
        AddressOf address => MayFault(address.Target),
        _ => false,
    };

    /// <summary>
    /// Opcodes with no side effects, so removing a never-read result is safe. Calls, stores,
    /// returns and branches are intentionally excluded.
    /// </summary>
    private static bool IsRemovable(OpCode opCode) =>
        opCode switch
        {
            OpCode.Move or OpCode.UnknownValue or OpCode.IntegerInsert or OpCode.IntegerExtract or OpCode.Phi
                or OpCode.PackFloat32Pair or OpCode.FloatExtract or OpCode.VectorCompose
                or OpCode.FloatBitwise or OpCode.FloatSqrt
                or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.MultiplyLow or OpCode.MultiplyHighSigned or OpCode.MultiplyHighUnsigned
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                or OpCode.And or OpCode.Or or OpCode.Xor
                or OpCode.Not or OpCode.Negate=> true,
            >= OpCode.CheckEqual and <= OpCode.FloatCompareFlag => true,
            _ => false
        };
}
