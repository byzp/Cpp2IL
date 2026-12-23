using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Analysis;

// Replace a redundant native completion test with the original initialization
// operation. This preserves constructor effects and establishes initialization
// on the bypass path too, without inventing a readable CLR class-status field.
internal static class ClassInitializationGuardRecovery
{
    internal static void Run(MethodAnalysisContext method)
    {
        if (!method.ControlFlowGraph!.Blocks.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.RunClassConstructor))) return;
        if (X86ClassInitHelpers.GetInitializer(method.AppContext) is { } initializer) Run(method, initializer.CompletedOffset);
    }

    internal static void Run(MethodAnalysisContext method, long completedOffset)
    {
        if (method.RawBytes.Length != 0 && X86Utils.Iterate(method).Any(i => i.Mnemonic != Native.Mnemonic.Lea
            && i.SegmentPrefix is Native.Register.FS or Native.Register.GS)) return;
        var cfg = method.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var dominators = new DominatorInfo(cfg);
        var changed = false;
        var flagReads = new HashSet<Instruction>();
        var initializedTypes = new HashSet<TypeAnalysisContext>();
        foreach (var guard in cfg.Blocks.ToList())
        {
            if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump
                || Predicate(jump.Operands[1], guard, new HashSet<LocalVariable>()) is not { } predicate) continue;
            var target = jump.Operands[0] switch { Block block => block, Instruction instruction => cfg.FindBlockByInstruction(instruction), _ => null };
            if (target == null || !guard.Successors.Contains(target)) continue;
            var other = guard.Successors.Single(s => s != target);
            var init = predicate.IsZero ? target : other;
            var merge = predicate.IsZero ? other : target;
            if (merge == cfg.ExitBlock || merge == cfg.EntryBlock) continue;
            var region = new HashSet<Block>();
            var cursor = init;
            Instruction? constructor = null;
            var valid = true;
            var tailReturn = false;
            if (init.Successors is [var initNext] && initNext == cfg.ExitBlock
                && merge.Successors is [var mergeNext] && mergeNext == cfg.ExitBlock
                && init.Predecessors is [var initPred] && initPred == guard
                && init.Instructions.Count >= 2 && init.Instructions[^1].OpCode == OpCode.Return
                && merge.Instructions.Count >= 1 && merge.Instructions[^1].OpCode == OpCode.Return
                && SameReturnValue(init.Instructions[^1], merge.Instructions[^1], definitions))
            {
                // Tail-return pattern:
                //   guard: if (cctor_finished != 0) goto merge;
                //   init:  RunClassConstructor(T); Return [val];
                //   merge: Return [val];
                // Equivalent to unconditionally calling RunClassConstructor(T) and jumping to merge.
                region.Add(init);
                foreach (var instruction in init.Instructions.Take(init.Instructions.Count - 1))
                {
                    if (instruction is { OpCode: OpCode.RunClassConstructor, Operands: [TypeAnalysisContext type] }
                        && ReferenceEquals(type, predicate.Type) && constructor == null) constructor = instruction;
                    else if (instruction.OpCode is OpCode.Nop) { }
                    else if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] }) { valid = false; break; }
                }
                if (valid && constructor != null && merge.Instructions.Take(merge.Instructions.Count - 1).All(i => i.OpCode == OpCode.Nop))
                    tailReturn = true;
                else
                {
                    region.Clear();
                    constructor = null;
                    valid = true;
                }
            }
            if (!tailReturn)
            {
                while (cursor != merge)
                {
                    if (cursor == guard || cursor == cfg.ExitBlock || cursor.Successors.Count != 1 || !region.Add(cursor)
                        || cursor.Predecessors.Any(p => p != guard && !region.Contains(p))) { valid = false; break; }
                    foreach (var instruction in cursor.Instructions)
                    {
                        if (instruction is { OpCode: OpCode.RunClassConstructor, Operands: [TypeAnalysisContext type] }
                            && ReferenceEquals(type, predicate.Type) && constructor == null) constructor = instruction;
                        else if (instruction.OpCode is OpCode.Nop or OpCode.Jump) { }
                        else if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] }) { valid = false; break; }
                    }
                    if (!valid) break;
                    cursor = cursor.Successors[0];
                }
            }
            if (!valid || constructor == null || !KeepsValues(cfg, guard, merge, region, definitions)) continue;
            cfg.FindBlockByInstruction(constructor)!.Instructions.Remove(constructor);
            guard.Instructions.Insert(guard.Instructions.Count - 1, constructor);
            MetadataInitGuardRemover.Excise(cfg, guard, init, merge, region);
            flagReads.UnionWith(predicate.Reads);
            initializedTypes.Add(predicate.Type);
            changed = true;
        }
        if (!changed) return;
        DeadCodeEliminator.Run(method);
        var used = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0, WidthBits: 32, IsFloatingPoint: false } memory] }
                && memory.Addend == completedOffset && MetadataValueProof.ExactType(owner, definitions) is { } type && initializedTypes.Contains(type))
                flagReads.Add(instruction);
        foreach (var read in flagReads)
            if (read.Destination is LocalVariable destination && !used.Contains(destination))
            { read.OpCode = OpCode.Nop; read.SetOperands(); }
        DeadCodeEliminator.Run(method);
        method.DominatorInfo = new DominatorInfo(cfg);

        (TypeAnalysisContext Type, bool IsZero, bool Boolean, HashSet<Instruction> Reads)? Predicate(IOperand operand, Block atBlock, HashSet<LocalVariable> seen)
        {
            if (Flag(operand) is { } direct) return (direct.Type, false, false, direct.Reads);
            if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var definition)) return null;
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) return Predicate(source, atBlock, seen);
            if (definition is { OpCode: OpCode.Not, Operands: [_, var inverted] } && Predicate(inverted, atBlock, seen) is { Boolean: true } inner)
                return (inner.Type, !inner.IsZero, true, inner.Reads);
            if (definition is { OpCode: OpCode.Phi, Operands.Count: > 1 })
            {
                (TypeAnalysisContext Type, bool IsZero, bool Boolean, HashSet<Instruction> Reads)? combined = null;
                foreach (var incoming in definition.Operands.Skip(1))
                {
                    if (Predicate(incoming, atBlock, new HashSet<LocalVariable>(seen)) is not { } part) return null;
                    if (combined == null) combined = part;
                    else if (!ReferenceEquals(combined.Value.Type, part.Type) || combined.Value.IsZero != part.IsZero || combined.Value.Boolean != part.Boolean)
                        return null;
                    else combined.Value.Reads.UnionWith(part.Reads);
                }
                return combined;
            }
            if (definition is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] })
            {
                var tested = IsZeroAt(right, atBlock) ? Flag(left) : IsZeroAt(left, atBlock) ? Flag(right) : null;
                if (tested is { } directRead && definition.Operands.Any(o => o is MemoryOperand)) directRead.Reads.Add(definition);
                return tested is { } flag ? (flag.Type, definition.OpCode == OpCode.CheckEqual, true, flag.Reads) : null;
            }
            if (definition is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var lhs, var rhs, Immediate { Value: 32 }, Immediate { Value: (int)IntegerFlag.Zero }] })
            {
                var compared = IsZeroAt(rhs, atBlock) ? Flag(lhs) : IsZeroAt(lhs, atBlock) ? Flag(rhs) : null;
                if (compared is { } cmpFlag)
                {
                    if (lhs is MemoryOperand || rhs is MemoryOperand) cmpFlag.Reads.Add(definition);
                    return (cmpFlag.Type, true, true, cmpFlag.Reads);
                }
            }
            return null;
        }

        bool IsZeroAt(IOperand operand, Block atBlock)
        {
            if (operand is Immediate { Value: 0 }) return true;
            if (operand is not LocalVariable local) return false;
            var chased = MetadataValueProof.Origin(local, definitions);
            if (chased is Immediate { Value: 0 }) return true;
            if (chased is not LocalVariable zeroCand) return false;
            return IntegerSliceRecovery.IsProvenZeroAtBlock(cfg, dominators, definitions, zeroCand, atBlock);
        }

        (TypeAnalysisContext Type, HashSet<Instruction> Reads)? Flag(IOperand operand)
        {
            var reads = new HashSet<Instruction>();
            var seen = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] }) { reads.Add(definition); operand = source; }
            if (operand is not MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0, WidthBits: 32, IsFloatingPoint: false } memory
                || memory.Addend != completedOffset || MetadataValueProof.ExactType(owner, definitions) is not { } type) return null;
            // Only the actual status load is removable; its address/type copies
            // are left to normal dataflow cleanup and may have other users.
            reads.RemoveWhere(i => i.Operands[1] is not MemoryOperand);
            return (type, reads);
        }
    }

    private static bool SameReturnValue(Instruction left, Instruction right, Dictionary<LocalVariable, Instruction> definitions) =>
        left.Operands.Count == right.Operands.Count
        && (left.Operands.Count == 0
            || left.Operands.Count == 1 && MetadataValueProof.SameValue(left.Operands[0], right.Operands[0], definitions));

    private static bool KeepsValues(ISILControlFlowGraph cfg, Block guard, Block merge, HashSet<Block> region, Dictionary<LocalVariable, Instruction> definitions)
    {
        var bypass = merge.Predecessors.IndexOf(guard);
        if (bypass < 0) return false;
        foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi))
            for (var index = 0; index < merge.Predecessors.Count; index++)
                if (region.Contains(merge.Predecessors[index]) && (phi.Operands.Count <= index + 1 || phi.Operands.Count <= bypass + 1
                    || !MetadataValueProof.SameValue(phi.Operands[index + 1], phi.Operands[bypass + 1], definitions))) return false;
        var outputs = new HashSet<LocalVariable>(region.SelectMany(b => b.Instructions).Select(i => i.Destination).OfType<LocalVariable>());
        return cfg.Blocks.Where(b => !region.Contains(b)).SelectMany(b => b.Instructions)
            .Where(i => !(i.OpCode == OpCode.Phi && merge.Instructions.Contains(i)))
            .All(i => !DeadCodeEliminator.UsedLocals(i).Any(outputs.Contains));
    }
}
