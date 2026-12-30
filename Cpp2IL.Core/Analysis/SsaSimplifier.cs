using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public static class SsaSimplifier
{
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method.ParameterLocals);

    public static void Run(ISILControlFlowGraph cfg, List<LocalVariable> parameterLocals)
    {
        if (IntegerSliceRecovery.Run(cfg))
            DeadCodeEliminator.Run(cfg);

        // Locals whose address is taken (e.g. passed to an out/ref parameter) can be mutated
        // through that pointer; never forward their pre-call values or forward reads of them.
        var addressed = CollectAddressedLocals(cfg);

        // Count definitions per local so any non-SSA / multi-defined local (e.g. unversioned temp
        // written more than once) is never forwarded as if it were single-assignment.
        var defCounts = new Dictionary<LocalVariable, int>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable written)
                    defCounts[written] = defCounts.TryGetValue(written, out var c) ? c + 1 : 1;

        // dest -> value for every forwardable copy/constant. SSA's single-assignment property means a
        // local is defined at most once, so there is never a conflicting entry for the same key.
        var forwarded = new Dictionary<LocalVariable, IOperand>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Move
                    && instruction.Operands[0] is LocalVariable dest
                    // Addressable storage deliberately stays mutable instead
                    // of receiving SSA versions. Calls can write through it.
                    && !dest.Register.IsStorage
                    && dest.Name != "returnBuffer"
                    && defCounts.TryGetValue(dest, out var dc) && dc == 1
                    && !addressed.Contains(dest)
                    && !parameterLocals.Contains(dest)
                    && IsForwardable(instruction.Operands[1], addressed))
                {
                    forwarded[dest] = instruction.Operands[1];
                }
            }

        var phis = new Dictionary<LocalVariable, Instruction>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode == OpCode.Phi
                    && instruction.Operands.Count >= 2
                    && instruction.Operands[0] is LocalVariable phiDest
                    && !phiDest.Register.IsStorage
                    && phiDest.Name != "returnBuffer"
                    && defCounts.TryGetValue(phiDest, out var pdc) && pdc == 1
                    && !addressed.Contains(phiDest)
                    && !parameterLocals.Contains(phiDest))
                    phis.Add(phiDest, instruction);

        // A uniform group of loop Phis needs an external value on every
        // cycle. Copied inputs can otherwise hide both constants and cycles.
        foreach (var pair in phis)
            if (!forwarded.ContainsKey(pair.Key)
                && TryGetTrivialPhiValue(pair.Value, pair.Key, addressed, forwarded, phis, out var members) is { } value)
                foreach (var member in members) forwarded[member] = value;

        if (forwarded.Count == 0)
            return;

        var resolved = new Dictionary<LocalVariable, IOperand>();
        foreach (var dest in forwarded.Keys)
            resolved[dest] = Resolve(dest, forwarded);

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                ReplaceUses(instruction, resolved);

        // A forwarded local is dead now - unless a use could not take its value (a constant cannot be
        // a memory base/index, so such a use keeps the original local). Drop the defining Move/Phi only
        // once the local truly has no reads left; the leftover nops are cleared by SsaForm.Remove.
        var reads = CollectReadLocals(cfg);
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode is OpCode.Move or OpCode.Phi
                    && instruction.Operands[0] is LocalVariable dest
                    && forwarded.ContainsKey(dest)
                    && !reads.Contains(dest))
                {
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                }
    }

    private static IOperand? TryGetTrivialPhiValue(Instruction phi, LocalVariable dest, HashSet<LocalVariable> addressed,
        Dictionary<LocalVariable, IOperand> forwarded, Dictionary<LocalVariable, Instruction> phis,
        out HashSet<LocalVariable> members)
    {
        members = new HashSet<LocalVariable> { dest };
        var pending = new Stack<(LocalVariable Owner, IOperand Value)>();
        for (var i = 1; i < phi.Operands.Count; i++) pending.Push((dest, phi.Operands[i]));
        var predecessors = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        var seeded = new HashSet<LocalVariable>();
        IOperand? unique = null;
        while (pending.Count != 0)
        {
            var (owner, op) = pending.Pop();
            if (!IsForwardable(op, addressed)) return null;
            if (op is LocalVariable copy && forwarded.ContainsKey(copy)) op = Resolve(copy, forwarded);
            if (op is LocalVariable local && phis.TryGetValue(local, out var incoming))
            {
                if (!predecessors.TryGetValue(local, out var parents)) predecessors[local] = parents = [];
                parents.Add(owner);
                if (members.Add(local))
                    for (var i = 1; i < incoming.Operands.Count; i++) pending.Push((local, incoming.Operands[i]));
                continue;
            }
            // A cycle containing only copies cannot supply an initial value.
            if (op is LocalVariable unresolved && forwarded.ContainsKey(unresolved)) return null;
            if (unique == null) unique = op;
            else if (!SamePhiOperand(unique, op)) return null;
            seeded.Add(owner);
        }
        if (unique == null) return null;
        var roots = new Queue<LocalVariable>(seeded);
        while (roots.Count != 0)
            if (predecessors.TryGetValue(roots.Dequeue(), out var parents))
                foreach (var parent in parents)
                    if (seeded.Add(parent)) roots.Enqueue(parent);
        foreach (var member in members)
            if (!seeded.Contains(member)) return null;
        return unique;
    }

    private static bool SamePhiOperand(IOperand a, IOperand b) => (a, b) switch
    {
        (LocalVariable la, LocalVariable lb) => ReferenceEquals(la, lb),
        (Immediate ia, Immediate ib) => ia.Value == ib.Value,
        (VectorZeroLiteral, VectorZeroLiteral) => true,
        (StringLiteral sa, StringLiteral sb) => sa.Value == sb.Value,
        _ => ReferenceEquals(a, b),
    };

    // Follows local-to-local copies to the end of the chain. The visited set guards against a cycle a
    // malformed graph could present; a well-formed SSA graph (definitions dominate uses) has none.
    private static IOperand Resolve(LocalVariable dest, Dictionary<LocalVariable, IOperand> forwarded)
    {
        var value = forwarded[dest];
        var visited = new HashSet<LocalVariable> { dest };

        while (value is LocalVariable next && forwarded.TryGetValue(next, out var nextValue) && visited.Add(next))
            value = nextValue;

        return value;
    }

    private static void ReplaceUses(Instruction instruction, Dictionary<LocalVariable, IOperand> resolved)
    {
        var destIndex = instruction.Destination is LocalVariable ? instruction.DestinationOperandIndex : -1;

        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == destIndex)
                continue;

            switch (instruction.Operands[i])
            {
                case LocalVariable local when resolved.TryGetValue(local, out var value):
                    if (value is StringLiteral && instruction.OpCode is OpCode.Add or OpCode.Subtract)
                        break;
                    instruction.SetOperand(i, value);
                    break;

                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal && resolved.TryGetValue(baseLocal, out var baseValue) && baseValue is LocalVariable baseReplacement)
                        memory.Base = baseReplacement;
                    if (memory.Index is LocalVariable indexLocal && resolved.TryGetValue(indexLocal, out var indexValue) && indexValue is LocalVariable indexReplacement)
                        memory.Index = indexReplacement;
                    instruction.SetOperand(i, memory);
                    break;

                case FieldReference { Local: { } fieldLocal } field when resolved.TryGetValue(fieldLocal, out var fieldValue) && fieldValue is LocalVariable fieldReplacement:
                    field.Local = fieldReplacement;
                    break;

                case AddressOf { Target: FieldReference { Local: { } fieldOwner } addressedField }
                    when resolved.TryGetValue(fieldOwner, out var fieldValue2) && fieldValue2 is LocalVariable fieldReplacement2:
                    addressedField.Local = fieldReplacement2;
                    break;

                case ArrayAccess array:
                    if (resolved.TryGetValue(array.Array, out var arrVal) && arrVal is LocalVariable arrRepl)
                        array.Array = arrRepl;
                    if (array.Index is LocalVariable idxLocal && resolved.TryGetValue(idxLocal, out var idxVal))
                        array.Index = idxVal;
                    break;

                case ArrayLength length when resolved.TryGetValue(length.Array, out var lenVal) && lenVal is LocalVariable lenRepl:
                    length.Array = lenRepl;
                    break;

                case AddressOf { Target: ArrayAccess addressedArray }:
                    if (resolved.TryGetValue(addressedArray.Array, out var aArrVal) && aArrVal is LocalVariable aArrRepl)
                        addressedArray.Array = aArrRepl;
                    if (addressedArray.Index is LocalVariable aIdxLocal && resolved.TryGetValue(aIdxLocal, out var aIdxVal))
                        addressedArray.Index = aIdxVal;
                    break;
            }
        }
    }

    private static HashSet<LocalVariable> CollectReadLocals(ISILControlFlowGraph cfg)
    {
        var reads = new HashSet<LocalVariable>();

        foreach (var block in cfg.Blocks)
        {
            var instructions = block.Instructions;
            for (var i = 0; i < instructions.Count; i++)
                instructions[i].ForEachReadLocal(reads, static (local, set) => set.Add(local));
        }

        return reads;
    }

    private static HashSet<LocalVariable> CollectAddressedLocals(ISILControlFlowGraph cfg)
    {
        var addressed = new HashSet<LocalVariable>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                foreach (var operand in instruction.Operands)
                    if (operand is AddressOf { Target: LocalVariable local })
                        addressed.Add(local);
        return addressed;
    }

    // Values that can be substituted at every use. Memory loads (including static field accesses)
    // and field loads are excluded so a load is never re-executed; they are handled post-SSA instead.
    private static bool IsForwardable(IOperand value, HashSet<LocalVariable> addressed) =>
        value switch
        {
            LocalVariable { Register.IsStorage: false } local => !addressed.Contains(local),
            Immediate or FloatLiteral or DoubleLiteral or VectorZeroLiteral or StringLiteral or TypeAnalysisContext => true,
            _ => false
        };
}
