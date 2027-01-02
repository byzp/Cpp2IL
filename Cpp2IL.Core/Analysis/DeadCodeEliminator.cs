using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;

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
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method.AppContext.Binary);

    public static void Run(ISILControlFlowGraph cfg) => Run(cfg, null);

    // O(N) worklist DCE for SSA form, plus unread local-storage store removal and pure cycle cleanup.
    internal static void Run(ISILControlFlowGraph cfg, Il2CppBinary? binary)
    {
        bool CanFault(IOperand operand) => MayFault(operand, binary);
        var changed = true;
        while (changed)
        {
            changed = false;

            // Remove dead stores into unread private local storage first so their sources can cascade.
            var readStorage = new HashSet<string>();
            foreach (var block in cfg.Blocks)
            {
                var insns = block.Instructions;
                for (var ii = 0; ii < insns.Count; ii++)
                {
                    var instruction = insns[ii];
                    if (instruction.OpCode == OpCode.Nop) continue;
                    for (var index = 0; index < instruction.Operands.Count; index++)
                    {
                        var operand = instruction.Operands[index];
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
                }
            }

            foreach (var block in cfg.Blocks)
            {
                var insns = block.Instructions;
                for (var ii = 0; ii < insns.Count; ii++)
                {
                    var instruction = insns[ii];
                    if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsLocalStorage: true, Base: LocalVariable storage }, var value] }
                        && !readStorage.Contains(storage.Register.Name) && !CanFault(value))
                    {
                        instruction.OpCode = OpCode.Nop;
                        instruction.SetOperands();
                        changed = true;
                    }
                }
            }

            // O(N) worklist over removable non-faulting single-def SSA instructions.
            var defOf = new Dictionary<LocalVariable, Instruction>();
            var multiDef = new HashSet<LocalVariable>();
            var useCounts = new Dictionary<LocalVariable, int>();

            foreach (var block in cfg.Blocks)
            {
                var instructions = block.Instructions;
                for (var i = 0; i < instructions.Count; i++)
                {
                    var instruction = instructions[i];
                    if (instruction.OpCode == OpCode.Nop)
                        continue;

                    if (instruction.Destination is LocalVariable destination)
                    {
                        if (multiDef.Contains(destination))
                        {
                            // Do not use zero-use-count shortcut on non-SSA locals.
                        }
                        else if (defOf.ContainsKey(destination))
                        {
                            defOf.Remove(destination);
                            multiDef.Add(destination);
                        }
                        else if (IsRemovable(instruction.OpCode) && !instruction.Operands.Any(CanFault))
                        {
                            defOf[destination] = instruction;
                        }
                        else
                        {
                            multiDef.Add(destination);
                        }
                    }

                    instruction.ForEachReadLocal(useCounts, static (local, counts) =>
                        counts[local] = counts.TryGetValue(local, out var c) ? c + 1 : 1,
                        includeStaticFieldLocals: false);
                }
            }

            if (defOf.Count > 0)
            {
                var worklist = new Queue<Instruction>();
                foreach (var kvp in defOf)
                {
                    if (!useCounts.TryGetValue(kvp.Key, out var count) || count == 0)
                        worklist.Enqueue(kvp.Value);
                }

                var state = (useCounts, defOf, worklist);
                while (worklist.Count > 0)
                {
                    var instruction = worklist.Dequeue();
                    if (instruction.OpCode == OpCode.Nop)
                        continue;

                    instruction.ForEachReadLocal(state, static (local, s) =>
                    {
                        if (!s.useCounts.TryGetValue(local, out var c))
                            return;

                        c--;
                        s.useCounts[local] = c;
                        if (c == 0 && s.defOf.TryGetValue(local, out var def) && def.OpCode != OpCode.Nop)
                            s.worklist.Enqueue(def);
                    }, includeStaticFieldLocals: false);

                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    changed = true;
                }
            }

            changed |= RemoveUnusedCycles(cfg, binary);
        }
    }

    public static void RunPostSsa(MethodAnalysisContext method) => RunPostSsa(method.ControlFlowGraph!, method.AppContext.Binary);

    public static void RunPostSsa(ISILControlFlowGraph cfg) => RunPostSsa(cfg, null);

    // Bitset backward liveness DCE for post-SSA graphs.
    internal static void RunPostSsa(ISILControlFlowGraph cfg, Il2CppBinary? binary)
    {
        bool CanFault(IOperand operand) => MayFault(operand, binary);
        var blocks = cfg.Blocks;
        var blockCount = blocks.Count;
        if (blockCount == 0)
            return;

        var localToId = new Dictionary<LocalVariable, int>();
        foreach (var block in blocks)
        {
            var instructions = block.Instructions;
            for (var i = 0; i < instructions.Count; i++)
            {
                instructions[i].ForEachAllLocal(localToId, static (local, map) =>
                {
                    if (!map.ContainsKey(local))
                        map[local] = map.Count;
                }, includeStaticFieldLocals: false);
            }
        }

        var localCount = localToId.Count;
        if (localCount == 0)
            return;

        var wordCount = (localCount + 63) >> 6;
        var blockToIndex = new Dictionary<Block, int>(blockCount);
        for (var i = 0; i < blockCount; i++)
            blockToIndex[blocks[i]] = i;

        var gen = new ulong[blockCount][];
        var kill = new ulong[blockCount][];
        var liveIn = new ulong[blockCount][];
        var liveOut = new ulong[blockCount][];
        for (var i = 0; i < blockCount; i++)
        {
            gen[i] = new ulong[wordCount];
            kill[i] = new ulong[wordCount];
            liveIn[i] = new ulong[wordCount];
            liveOut[i] = new ulong[wordCount];
        }

        var scratch = new ulong[wordCount];
        var worklist = new Stack<int>(blockCount);
        var inWorklist = new bool[blockCount];

        var changed = true;
        while (changed)
        {
            changed = false;

            for (var b = 0; b < blockCount; b++)
            {
                var g = gen[b];
                var k = kill[b];
                System.Array.Clear(g, 0, wordCount);
                System.Array.Clear(k, 0, wordCount);
                System.Array.Clear(liveIn[b], 0, wordCount);
                System.Array.Clear(liveOut[b], 0, wordCount);

                var instructions = blocks[b].Instructions;
                var genKillState = (localToId, g, k);
                for (var i = instructions.Count - 1; i >= 0; i--)
                {
                    var instr = instructions[i];
                    if (instr.OpCode == OpCode.Nop)
                        continue;

                    if (instr.Destination is LocalVariable def && localToId.TryGetValue(def, out var defId))
                    {
                        var word = defId >> 6;
                        var bit = 1UL << (defId & 63);
                        g[word] &= ~bit;
                        k[word] |= bit;
                    }

                    instr.ForEachReadLocal(genKillState, static (local, s) =>
                    {
                        if (s.localToId.TryGetValue(local, out var id))
                            s.g[id >> 6] |= 1UL << (id & 63);
                    }, includeStaticFieldLocals: false);
                }

                worklist.Push(b);
                inWorklist[b] = true;
            }

            while (worklist.Count > 0)
            {
                var b = worklist.Pop();
                inWorklist[b] = false;

                var outBits = liveOut[b];
                System.Array.Clear(outBits, 0, wordCount);
                var succs = blocks[b].Successors;
                for (var s = 0; s < succs.Count; s++)
                {
                    if (!blockToIndex.TryGetValue(succs[s], out var succIdx))
                        continue;
                    var succIn = liveIn[succIdx];
                    for (var w = 0; w < wordCount; w++)
                        outBits[w] |= succIn[w];
                }

                var inBits = liveIn[b];
                var g = gen[b];
                var k = kill[b];
                var inChanged = false;
                for (var w = 0; w < wordCount; w++)
                {
                    var next = g[w] | (outBits[w] & ~k[w]);
                    if (next != inBits[w])
                    {
                        inBits[w] = next;
                        inChanged = true;
                    }
                }

                if (inChanged)
                {
                    var preds = blocks[b].Predecessors;
                    for (var p = 0; p < preds.Count; p++)
                    {
                        if (blockToIndex.TryGetValue(preds[p], out var predIdx) && !inWorklist[predIdx])
                        {
                            inWorklist[predIdx] = true;
                            worklist.Push(predIdx);
                        }
                    }
                }
            }

            var liveState = (localToId, scratch);
            for (var b = 0; b < blockCount; b++)
            {
                System.Array.Copy(liveOut[b], scratch, wordCount);
                var instructions = blocks[b].Instructions;
                for (var i = instructions.Count - 1; i >= 0; i--)
                {
                    var instruction = instructions[i];
                    if (instruction.OpCode == OpCode.Nop)
                        continue;

                    var destination = instruction.Destination as LocalVariable;
                    if (destination != null && IsRemovable(instruction.OpCode) && !instruction.Operands.Any(CanFault))
                    {
                        var isLive = localToId.TryGetValue(destination, out var destId)
                            && (scratch[destId >> 6] & (1UL << (destId & 63))) != 0;

                        if (!isLive)
                        {
                            instruction.OpCode = OpCode.Nop;
                            instruction.SetOperands();
                            changed = true;
                            continue;
                        }
                    }

                    if (destination != null && localToId.TryGetValue(destination, out var killId))
                        scratch[killId >> 6] &= ~(1UL << (killId & 63));

                    instruction.ForEachReadLocal(liveState, static (local, s) =>
                    {
                        if (s.localToId.TryGetValue(local, out var id))
                            s.scratch[id >> 6] |= 1UL << (id & 63);
                    }, includeStaticFieldLocals: false);
                }
            }
        }
    }

    private static bool RemoveUnusedCycles(ISILControlFlowGraph cfg, Il2CppBinary? binary)
    {
        bool CanFault(IOperand operand) => MayFault(operand, binary);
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
            if (!IsRemovable(instruction.OpCode) || instruction.Destination is not LocalVariable || instruction.Operands.Any(CanFault))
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
    internal static bool MayFault(IOperand operand) => MayFault(operand, null);

    private static bool MayFault(IOperand operand, Il2CppBinary? binary) => operand switch
    {
        MemoryOperand { IsLocalStorage: true } => false,
        // A complete aligned read from immutable image bytes cannot fault or
        // observe a runtime write. Keep every live read and all unproven loads.
        MemoryOperand memory when binary != null && NativeReadOnlyValueConstants.TryRead(memory, binary, out _) => false,
        AddressOf { Target: MemoryOperand { Base: LocalVariable { Register.IsStorage: true }, Index: null, Scale: 0 } } => false,
        MemoryOperand or FieldReference or ArrayAccess or ArrayLength => true,
        AddressOf address => MayFault(address.Target, binary),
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
                or OpCode.Not or OpCode.BitwiseNot or OpCode.Negate => true,
            >= OpCode.CheckEqual and <= OpCode.FloatCompareFlag => true,
            _ => false
        };
}
