using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Copy and constant propagation, performed while the graph is still in SSA form.
/// </summary>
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
                else if (instruction.OpCode == OpCode.Phi
                    && instruction.Operands.Count >= 2
                    && instruction.Operands[0] is LocalVariable phiDest
                    && !phiDest.Register.IsStorage
                    && phiDest.Name != "returnBuffer"
                    && defCounts.TryGetValue(phiDest, out var pdc) && pdc == 1
                    && !addressed.Contains(phiDest)
                    && !parameterLocals.Contains(phiDest)
                    && TryGetTrivialPhiValue(instruction, phiDest, addressed) is { } phiVal)
                {
                    forwarded[phiDest] = phiVal;
                }
            }

        if (forwarded.Count == 0)
            return;

        // Collapse copy chains (t1 := a; t2 := t1; ...) so each local maps straight to its final value.
        var resolved = new Dictionary<LocalVariable, IOperand>();
        foreach (var dest in forwarded.Keys)
            resolved[dest] = Resolve(dest, forwarded);

        // One global substitution of every use.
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

    private static IOperand? TryGetTrivialPhiValue(Instruction phi, LocalVariable dest, HashSet<LocalVariable> addressed)
    {
        IOperand? unique = null;
        for (var i = 1; i < phi.Operands.Count; i++)
        {
            var op = phi.Operands[i];
            if (ReferenceEquals(op, dest)) continue;
            if (!IsForwardable(op, addressed)) return null;
            if (unique == null) unique = op;
            else if (!SamePhiOperand(unique, op)) return null;
        }
        return unique;
    }

    private static bool SamePhiOperand(IOperand a, IOperand b) => (a, b) switch
    {
        (LocalVariable la, LocalVariable lb) => ReferenceEquals(la, lb),
        (Immediate ia, Immediate ib) => ia.Value == ib.Value,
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
        // The single definition position (a Move/Call destination local) must not be rewritten - only
        // reads are forwarded. In SSA the local being eliminated never appears as a use of itself, so
        // skipping just its own definition operand is sufficient.
        var destination = instruction.Destination;

        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            switch (instruction.Operands[i])
            {
                case LocalVariable local when !ReferenceEquals(local, destination) && resolved.TryGetValue(local, out var value):
                    if (value is StringLiteral && instruction.OpCode is OpCode.Add or OpCode.Subtract)
                        break;
                    instruction.SetOperand(i, value);
                    break;

                // A memory base/index must stay an address-holding local, so only a local replacement
                // is substituted there; a constant is left in place (which keeps the source Move alive).
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal && resolved.TryGetValue(baseLocal, out var baseValue) && baseValue is LocalVariable baseReplacement)
                        memory.Base = baseReplacement;
                    if (memory.Index is LocalVariable indexLocal && resolved.TryGetValue(indexLocal, out var indexValue) && indexValue is LocalVariable indexReplacement)
                        memory.Index = indexReplacement;
                    instruction.SetOperand(i, memory); // MemoryOperand is a struct, write the copy back
                    break;

                // Same as a memory base: the object a field is read from must stay a local.
                case FieldReference { Local: { } fieldLocal } field when resolved.TryGetValue(fieldLocal, out var fieldValue) && fieldValue is LocalVariable fieldReplacement:
                    field.Local = fieldReplacement;
                    break;
                case AddressOf { Target: FieldReference { Local: { } fieldOwner } addressedField }
                    when resolved.TryGetValue(fieldOwner, out var fieldValue2) && fieldValue2 is LocalVariable fieldReplacement2:
                    addressedField.Local = fieldReplacement2;
                    break;
            }
        }
    }

    // Every local read by some instruction. The single write position (a plain local destination) is
    // excluded; memory and field operands always contribute their address/object locals as reads.
    private static HashSet<LocalVariable> CollectReadLocals(ISILControlFlowGraph cfg)
    {
        var reads = new HashSet<LocalVariable>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                var destination = instruction.Destination;

                foreach (var operand in instruction.Operands)
                {
                    switch (operand)
                    {
                        case LocalVariable local when !ReferenceEquals(local, destination):
                            reads.Add(local);
                            break;
                        case MemoryOperand memory:
                            if (memory.Base is LocalVariable baseLocal)
                                reads.Add(baseLocal);
                            if (memory.Index is LocalVariable indexLocal)
                                reads.Add(indexLocal);
                            break;
                        case FieldReference field when field.Local is { } fieldLocal:
                            reads.Add(fieldLocal);
                            break;
                        case AddressOf { Target: LocalVariable addressedLocal }:
                            reads.Add(addressedLocal);
                            break;
                        case AddressOf { Target: FieldReference addressedField }:
                            reads.Add(addressedField.Local);
                            break;
                    }
                }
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

    // Pure values that are safe to duplicate across uses: other locals (copies) and constants. Memory
    // and field loads are excluded so a load is never re-executed; they are handled post-SSA instead.
    private static bool IsForwardable(IOperand value, HashSet<LocalVariable> addressed) =>
        value switch
        {
            LocalVariable { Register.IsStorage: false } local => !addressed.Contains(local),
            Immediate or FloatLiteral or DoubleLiteral or VectorZeroLiteral or StringLiteral or TypeAnalysisContext => true,
            _ => false
        };
}
