using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;

namespace Cpp2IL.Core.Analysis;

// Removes inlined incremental-GC write barriers.
public static class WriteBarrierRecovery
{
    internal sealed record BarrierInfo(ulong FlagAddress, ulong BitmapAddress);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, BarrierInfo> BarrierCache = new();

    private record Candidate(Block Guard, Block Entry, Block Merge, HashSet<Block> Region, HashSet<Block> Bridges);

    public static void Run(MethodAnalysisContext method)
    {
        var barrier = BarrierCache.GetValue(method.AppContext, FindBarrierInfo);
        if (barrier.FlagAddress == 0 || barrier.BitmapAddress == 0)
            return;

        Run(method, barrier);
    }

    internal static void Run(MethodAnalysisContext method, BarrierInfo barrier)
    {
        var metadataReads = StaticStorageReadRecovery.ProvenReads(method);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, AddressOf { Target: FieldReference field }] }
                && field.Field.IsStatic && (field.Field.Attributes & System.Reflection.FieldAttributes.Literal) == 0
                && field.Local.Type is StaticFieldStorageTypeAnalysisContext storage
                && NativeMethodInfoDispatchRecovery.SameType(field.Field.DeclaringType, storage.OwnerType)
                && ObjectAllocationRecovery.IsInitializedBefore(method, instruction, storage.OwnerType))
                // Taking an already initialized static field's address adds no
                // managed read or null fault. Its uses must still remain wholly
                // inside the proven native GC region before it can disappear.
                metadataReads.Add(instruction);
        Run(method.ControlFlowGraph!, barrier, () =>
        {
            CallArgumentTrimmer.Run(method);
            DeadCodeEliminator.Run(method);
        }, metadataReads, X86RegisterInputs.ForApplication(method.AppContext), method);
    }

    internal static void Run(ISILControlFlowGraph cfg, BarrierInfo barrier, Action? prepareLiveValues = null,
        ISet<ISIL.Instruction>? metadataReads = null, X86RegisterInputs? nativeInputs = null, MethodAnalysisContext? method = null)
    {
        var flagAddress = barrier.FlagAddress;

        var definitions = new Dictionary<LocalVariable, ISIL.Instruction>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable defined)
                definitions[defined] = instruction;

        var storedAddresses = ProvenStoredFieldAddresses(cfg);
        if (storedAddresses.Count != 0)
        {
            RemoveDeadProvenAddresses(cfg, storedAddresses);
            if (metadataReads != null) storedAddresses.UnionWith(metadataReads);
            metadataReads = storedAddresses;
        }

        // collect every guarded barrier region first, as barriers can share their card-marking tail blocks
        var candidates = new List<Candidate>();

        foreach (var guard in cfg.Blocks.ToList())
        {
            if (!IsBarrierGuard(guard, flagAddress, definitions))
                continue;

            var first = guard.Successors[0];
            var second = guard.Successors[1];

            var candidate = TryCollectRegion(cfg, guard, first, second, definitions, barrier, metadataReads)
                            ?? TryCollectRegion(cfg, guard, second, first, definitions, barrier, metadataReads);

            if (candidate != null)
                candidates.Add(candidate);
        }

        if (candidates.Count == 0)
            return;

        // Known signatures may discard incidental native argument registers. Do
        // this only for methods with candidates, before checking their live outputs.
        prepareLiveValues?.Invoke();
        bool droppedAny;
        do
        {
            droppedAny = false;
            var union = new HashSet<Block>(candidates.SelectMany(c => c.Region));
            var guards = new HashSet<Block>(candidates.Select(c => c.Guard));
            var merges = new HashSet<Block>(candidates.Select(c => c.Merge));
            var escaping = FindEscapingValues(cfg, union, guards, nativeInputs, method, definitions);

            for (var i = candidates.Count - 1; i >= 0; i--)
            {
                var candidate = candidates[i];

                var valid = !union.Contains(candidate.Merge)
                    && candidate.Bridges.All(b => !union.Contains(b))
                    && candidate.Region.All(block =>
                        block.Predecessors.All(predecessor => guards.Contains(predecessor) || union.Contains(predecessor))
                        && block.Successors.All(successor => union.Contains(successor) || merges.Contains(successor)
                            || candidate.Bridges.Contains(successor)
                            || (successor == cfg.ExitBlock && EndsInReturn(block))));

                // Native bookkeeping values must not become application results when its
                // region is removed. Other barrier guards and dead arithmetic may use them.
                valid &= !candidate.Region.SelectMany(b => b.Instructions).Select(i => i.Destination).OfType<LocalVariable>().Any(escaping.Contains)
                         && !ChangesLivePhi(candidate, escaping, definitions);
                if (valid)
                    continue;

                candidates.RemoveAt(i);
                droppedAny = true;
            }
        } while (droppedAny && candidates.Count > 0);

        if (candidates.Count == 0)
            return;

        Excise(cfg, candidates);
        DeadCodeEliminator.Run(cfg);
        RemoveDeadRuntimeReads(cfg, definitions, barrier);
        if (storedAddresses.Count != 0)
            RemoveDeadProvenAddresses(cfg, storedAddresses);
    }

    // Removes 0-use AddressOf(FieldReference) instructions proven redundant with a matching field store
    // (e.g. a pre-store `lea r8, [obj+off]` left behind after its write-barrier branch was excised).
    private static void RemoveDeadProvenAddresses(ISILControlFlowGraph cfg, HashSet<ISIL.Instruction> storedAddresses)
    {
        var used = new HashSet<LocalVariable>();
        foreach (var ins in cfg.Instructions)
            if (ins.OpCode != OpCode.Nop)
                foreach (var lv in DeadCodeEliminator.UsedLocals(ins))
                    used.Add(lv);
        foreach (var addr in storedAddresses)
        {
            if (addr.OpCode != OpCode.Nop && addr.Destination is LocalVariable dst && !used.Contains(dst))
            {
                addr.OpCode = OpCode.Nop;
                addr.SetOperands();
            }
        }
    }

    private static HashSet<ISIL.Instruction> ProvenStoredFieldAddresses(ISILControlFlowGraph cfg)
    {
        var result = new HashSet<ISIL.Instruction>();
        var addresses = cfg.Instructions.Where(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [LocalVariable, AddressOf { Target: FieldReference { Field.IsStatic: false } }] }).ToArray();
        if (addresses.Length == 0) return result;
        var stores = cfg.Instructions.Where(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [FieldReference { Field.IsStatic: false }, _] }).ToArray();
        if (stores.Length == 0) return result;
        var homes = cfg.Blocks.SelectMany(block => block.Instructions.Select((instruction, index) => (instruction, block, index)))
            .ToDictionary(item => item.instruction, item => (item.block, item.index));
        var dominators = new DominatorInfo(cfg);
        var defs = MetadataValueProof.Definitions(cfg.Instructions);
        foreach (var address in addresses)
        {
            var field = (FieldReference)((AddressOf)address.Operands[1]).Target;
            var owner = field.Local.Type is ByRefTypeAnalysisContext byRef ? byRef.ElementType : field.Local.Type;
            if (owner is null or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or PointerTypeAnalysisContext)
                continue;
            var validOwner = false;
            for (var current = owner; current != null; current = current.BaseType)
                if (NativeMethodInfoDispatchRecovery.SameType(current, field.Field.DeclaringType)) { validOwner = true; break; }
            if (!validOwner) continue;
            var after = homes[address];
            if (stores.Any(store => store.Operands[0] is FieldReference written
                && MetadataValueProof.SameValue(written.Local, field.Local, defs)
                && ((SameField(written.Field, field.Field) && written.Offset == field.Offset)
                    || (field.Field is NativeScalarFieldAccessAnalysisContext scalarField
                        && (written.Field is NativeAggregateFieldAnalysisContext writtenAgg
                            ? writtenAgg.StorageField != null
                              && SameField(writtenAgg.StorageField, scalarField.Storage)
                              && field.Offset >= written.Offset && field.Offset < written.Offset + 16
                            : written.Field.FieldType.IsValueType
                              && SameField(written.Field, scalarField.Storage)
                              && field.Offset >= written.Offset
                              && field.Offset < written.Offset + TypeSizes.UnboxedSize(written.Field.FieldType, written.Field.AppContext.Binary.PointerSizeBytes))))
                && (homes[store].block == after.block
                    ? (homes[store].index < after.index
                        || (homes[store].index > after.index
                            && NoInterveningCallOrFault(after.block, after.index, homes[store].index)))
                    : dominators.Dominates(homes[store].block, after.block))))
                // The original application write already established this exact
                // field address (or threw). Preserve that write; only its later,
                // wholly unobserved GC address calculation may be removed.
                result.Add(address);
        }
        return result;

        static bool NoInterveningCallOrFault(Block blk, int fromIdx, int toIdx)
        {
            for (var k = fromIdx + 1; k < toIdx; k++)
            {
                var mid = blk.Instructions[k];
                if (mid.IsCall || mid.OpCode is OpCode.IndirectCall or OpCode.Throw or OpCode.Return or OpCode.Jump or OpCode.ConditionalJump)
                    return false;
            }
            return true;
        }
    }

    private static void Excise(ISILControlFlowGraph cfg, List<Candidate> candidates)
    {
        var union = new HashSet<Block>(candidates.SelectMany(c => c.Region));

        // 1. Repair each merge's and shared bridge's phis
        foreach (var target in candidates.Select(c => c.Merge).Concat(candidates.SelectMany(c => c.Bridges)).Distinct())
        {
            for (var i = target.Predecessors.Count - 1; i >= 0; i--)
            {
                if (!union.Contains(target.Predecessors[i]))
                    continue;

                foreach (var phi in target.Instructions)
                    if (phi.OpCode == OpCode.Phi && 1 + i < phi.Operands.Count)
                        phi.RemoveOperandAt(1 + i);

                target.Predecessors.RemoveAt(i);
            }
        }

        // 2. Fold each guard so it goes straight to its merge.
        foreach (var (guard, entry, merge, _, _) in candidates)
        {
            guard.Successors.Remove(entry);
            entry.Predecessors.Remove(guard);

            var terminator = guard.Instructions[^1];
            terminator.OpCode = OpCode.Jump;
            terminator.SetOperands(merge);
            guard.CalculateBlockType();
        }

        // 3. Delete the regions.
        foreach (var block in union)
        {
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);

            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }
    }

    internal static BarrierInfo GetBarrierInfo(ApplicationAnalysisContext appContext) =>
        BarrierCache.GetValue(appContext, FindBarrierInfo);

    private static BarrierInfo FindBarrierInfo(ApplicationAnalysisContext appContext)
    {
        var barrier = appContext.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier;
        if (barrier == 0 || appContext.InstructionSet is not X86InstructionSet)
            return new(0, 0);

        try
        {
            return MatchRuntimeHelper(X86Utils.GetMethodBodyAtVirtAddressNew(barrier, false, appContext));
        }
        catch
        {
            // No runtime identity proof: keep the native operations for diagnostics/recovery.
            return new(0, 0);
        }
    }

    // The runtime helper proves BOTH the flag and the bitmap layout. Merely finding
    // a global zero comparison cannot justify deleting an arbitrary indexed store.
    internal static BarrierInfo MatchRuntimeHelper(IEnumerable<Iced.Intel.Instruction> instructions)
    {
        var body = instructions.Where(i => i.Mnemonic is not (Mnemonic.Nop or Mnemonic.Prefetchw))
            .Reverse().SkipWhile(i => i.Mnemonic == Mnemonic.Int3).Reverse().ToArray();
        Mnemonic[] expected = [Mnemonic.Cmp, Mnemonic.Mov, Mnemonic.Je, Mnemonic.Shr, Mnemonic.Lea,
            Mnemonic.And, Mnemonic.Mov, Mnemonic.Shr, Mnemonic.And, Mnemonic.Lea, Mnemonic.Mov,
            Mnemonic.Mov, Mnemonic.Bts, Mnemonic.Cmpxchg, Mnemonic.Jne, Mnemonic.Ret];
        if (body.Length != expected.Length || body.Where((i, n) => i.Mnemonic != expected[n]).Any())
            return new(0, 0);

        static bool Reg(Iced.Intel.Instruction i, int operand, Iced.Intel.Register register) =>
            i.GetOpKind(operand) == OpKind.Register && i.GetOpRegister(operand).GetFullRegister() == register;
        static bool ImmediateIs(Iced.Intel.Instruction i, ulong value) => i.Op1Kind.IsImmediate() && i.GetImmediate(1) == value;
        static bool MemoryAt(Iced.Intel.Instruction i, Iced.Intel.Register register) =>
            i.MemoryBase == register && i.MemoryIndex == Iced.Intel.Register.None && i.MemoryDisplacement64 == 0
            && i.MemorySize.GetSize() == 8;

        var page = body[1].Op0Register.GetFullRegister();
        var bitmap = body[4].Op0Register.GetFullRegister();
        var slot = body[9].Op0Register.GetFullRegister();
        var replacement = body[11].Op0Register.GetFullRegister();
        if (body[0].Op0Kind != OpKind.Memory || body[0].MemoryIndex != Iced.Intel.Register.None
            || body[0].MemoryBase is not (Iced.Intel.Register.None or Iced.Intel.Register.RIP)
            || body[0].MemorySize.GetSize() != 4 || !ImmediateIs(body[0], 0)
            || !Reg(body[1], 1, Iced.Intel.Register.RCX) || body[1].Op0Register.GetSize() != 8
            || body[2].NearBranchTarget != body[15].IP
            || !Reg(body[3], 0, page) || body[3].Op0Register.GetSize() != 8 || !ImmediateIs(body[3], 12)
            || !body[4].IsIPRelativeMemoryOperand || body[4].MemoryIndex != Iced.Intel.Register.None || body[4].Op0Register.GetSize() != 8
            || !Reg(body[5], 0, page) || !ImmediateIs(body[5], 0x1FFFFF)
            || !Reg(body[6], 0, Iced.Intel.Register.RAX) || !Reg(body[6], 1, page)
            || !Reg(body[7], 0, Iced.Intel.Register.RAX) || body[7].Op0Register.GetSize() != 8 || !ImmediateIs(body[7], 6)
            || !Reg(body[8], 0, page) || !ImmediateIs(body[8], 63)
            || body[9].Op0Register.GetSize() != 8 || body[9].MemoryBase != bitmap || body[9].MemoryIndex != Iced.Intel.Register.RAX
            || body[9].MemoryIndexScale != 8 || body[9].MemoryDisplacement64 != 0
            || !Reg(body[10], 0, Iced.Intel.Register.RAX) || body[10].Op1Kind != OpKind.Memory || !MemoryAt(body[10], slot)
            || !Reg(body[11], 1, Iced.Intel.Register.RAX) || body[11].Op0Register.GetSize() != 8 || body[11].Op1Register.GetSize() != 8
            || !Reg(body[12], 0, replacement) || !Reg(body[12], 1, page)
            || !body[13].HasLockPrefix || body[13].Op0Kind != OpKind.Memory || !MemoryAt(body[13], slot)
            || !Reg(body[13], 1, replacement) || body[14].NearBranchTarget != body[10].IP)
            return new(0, 0);

        return new(body[0].IsIPRelativeMemoryOperand ? body[0].IPRelativeMemoryAddress : body[0].MemoryDisplacement64,
            body[4].IPRelativeMemoryAddress);
    }

    private static bool IsBarrierGuard(Block block, ulong flagAddress, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (block.BlockType != BlockType.TwoWay || block.Successors.Count != 2
            || block.Instructions.Count == 0 || block.Instructions[^1].OpCode != OpCode.ConditionalJump)
            return false;

        if (block.Instructions[^1].Operands is not [_, LocalVariable condition])
            return false;

        return IsFlagCondition(condition, flagAddress, definitions);
    }

    private static bool IsFlagCondition(LocalVariable condition, ulong flagAddress, Dictionary<LocalVariable, ISIL.Instruction> definitions) =>
        AllPathsReach(condition, definitions, (_, definition) => definition switch
        {
            { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var left, var right] }
                => IsFlagAndZero(left, right, flagAddress, definitions),
            { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var left, var right, Immediate { Value: 32 }, Immediate { Value: (int)IntegerFlag.Zero }] }
                => IsFlagAndZero(left, right, flagAddress, definitions),
            { OpCode: OpCode.IntegerTestFlag, Operands: [_, var left, var right, Immediate { Value: 32 }, Immediate { Value: (int)IntegerFlag.Zero }] }
                => IsFlagValue(left, flagAddress, definitions) && IsFlagValue(right, flagAddress, definitions),
            _ => false,
        }, allowNot: true);

    private static bool IsFlagAndZero(IOperand left, IOperand right, ulong address, Dictionary<LocalVariable, ISIL.Instruction> definitions) =>
        IsFlagValue(left, address, definitions) && IsZero(right, definitions)
        || IsFlagValue(right, address, definitions) && IsZero(left, definitions);

    private static bool IsZero(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions) =>
        AllPathsReach(operand, definitions, (op, _) => op is Immediate { Value: 0 });

    private static bool IsFlagValue(IOperand operand, ulong flagAddress, Dictionary<LocalVariable, ISIL.Instruction> definitions) =>
        AllPathsReach(operand, definitions, (op, _) => op is MemoryOperand { IsConstant: true, WidthBits: 0 or 32 } memory && (ulong)memory.Addend == flagAddress,
            lowBits: 32);

    private static bool AllPathsReach(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions, System.Func<IOperand, ISIL.Instruction?, bool> accept, Dictionary<LocalVariable, bool>? memo = null, bool allowNot = false, int lowBits = 0)
    {
        if (operand is not LocalVariable local)
            return accept(operand, null);

        memo ??= [];
        if (memo.TryGetValue(local, out var known))
            return known;

        if (memo.Count > 64 || !definitions.TryGetValue(local, out var definition))
            return false;

        memo[local] = false;
        var result = definition switch
        {
            { OpCode: OpCode.Move, Operands: [_, { } source] } => AllPathsReach(source, definitions, accept, memo, allowNot, lowBits),
            { OpCode: OpCode.IntegerInsert, Operands: [_, _, var source, Immediate { Value: 32 or 64 } width, Immediate { Value: 0 }] }
                when lowBits > 0 && width.Value >= lowBits => AllPathsReach(source, definitions, accept, memo, allowNot, lowBits),
            { OpCode: OpCode.IntegerExtract, Operands: [_, var source, Immediate { Value: 32 or 64 } width, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                when lowBits > 0 && width.Value >= lowBits => AllPathsReach(source, definitions, accept, memo, allowNot, lowBits),
            { OpCode: OpCode.Not, Operands: [_, { } source] } when allowNot => AllPathsReach(source, definitions, accept, memo, allowNot, lowBits),
            { OpCode: OpCode.Phi } => definition.Operands.Count > 1 && definition.Operands.Skip(1).All(input => AllPathsReach(input, definitions, accept, memo, allowNot, lowBits)),
            _ => accept(local, definition),
        };
        memo[local] = result;
        return result;
    }

    private static Candidate? TryCollectRegion(ISILControlFlowGraph cfg, Block guard, Block barrierEntry, Block merge,
        Dictionary<LocalVariable, ISIL.Instruction> definitions, BarrierInfo barrier, ISet<ISIL.Instruction>? metadataReads)
    {
        if (merge == cfg.EntryBlock || merge == cfg.ExitBlock || barrierEntry == merge || barrierEntry == guard)
            return null;

        var region = new HashSet<Block>();
        var bridges = new HashSet<Block>();
        var sawReturnTail = false;
        var sawBitmapStore = false;
        var sawPageShift = false;
        var reconverges = false;

        var queue = new Queue<Block>();
        queue.Enqueue(barrierEntry);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (block == merge)
            {
                reconverges = true;
                continue;
            }

            if (block == cfg.EntryBlock || block == cfg.ExitBlock || block == guard)
                return null;

            // Detect shared pure-forwarding bridge block (e.g. `mov rax, [rsp+50h]` reloading a register
            // clobbered by cmpxchg, also entered by an outside block, whose sole successor is `merge`).
            if (block != barrierEntry && block.Successors.Count == 1 && block.Successors[0] == merge
                && block.Predecessors.Any(p => p != guard && !region.Contains(p))
                && IsPureForwardingBridge(block))
            {
                bridges.Add(block);
                reconverges = true;
                continue;
            }

            if (!region.Add(block))
                continue;

            if (EndsInReturn(block))
            {
                if (!EndsInReturn(merge) || !TailBlockMatchesMerge(block, merge, guard, definitions))
                    return null;

                sawReturnTail = true;
                continue;
            }

            foreach (var instruction in block.Instructions)
            {
                if (!IsBarrierInstruction(instruction, definitions, barrier, metadataReads, ref sawBitmapStore, ref sawPageShift))
                    return null;
            }

            foreach (var successor in block.Successors)
                queue.Enqueue(successor);
        }

        // If the region doesn't contain the card-marking math (page shift + bitmap store), it's not a barrier.
        if ((!reconverges && !sawReturnTail) || !sawBitmapStore || !sawPageShift)
            return null;

        return new Candidate(guard, barrierEntry, merge, region, bridges);
    }

    private static bool IsPureForwardingBridge(Block block) => block.Instructions.All(ins =>
        ins.OpCode is OpCode.Nop or OpCode.Jump or OpCode.Phi
        || ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or FloatLiteral or DoubleLiteral or StringLiteral] });

    private static bool EndsInReturn(Block block) 
        => block.Instructions.Count > 0 && block.Instructions[^1].OpCode == OpCode.Return;

    private static bool TailBlockMatchesMerge(Block tail, Block merge, Block guard, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        var tailInstructions = tail.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
        var mergeInstructions = merge.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Phi)).ToList();

        if (tailInstructions.Count != mergeInstructions.Count)
            return false;

        for (var i = 0; i < tailInstructions.Count; i++)
        {
            var a = tailInstructions[i];
            var b = mergeInstructions[i];

            if (a.OpCode != b.OpCode || a.Operands.Count != b.Operands.Count)
                return false;

            for (var j = 0; j < a.Operands.Count; j++)
            {
                if (!EquivalentOperands(a.Operands[j], b.Operands[j], merge, guard, definitions))
                    return false;
            }
        }

        return true;
    }

    private static bool EquivalentOperands(IOperand tailOperand, IOperand mergeOperand, Block merge, Block guard, Dictionary<LocalVariable, ISIL.Instruction> definitions, int depth = 0)
    {
        if (depth > 8) return false;
        var a = ChaseCopies(tailOperand, definitions);
        var b = ResolveMergePhi(ChaseCopies(mergeOperand, definitions), merge, guard, definitions);

        if ((a, b) is (LocalVariable la, LocalVariable lb))
        {
            if (ReferenceEquals(la, lb)) return true;
            if (definitions.TryGetValue(la, out var da) && definitions.TryGetValue(lb, out var db)
                && da is { OpCode: OpCode.IntegerExtract, Operands: [_, var srcA, Immediate wA, Immediate oA, Immediate sA] }
                && db is { OpCode: OpCode.IntegerExtract, Operands: [_, var srcB, Immediate wB, Immediate oB, Immediate sB] }
                && wA.Value == wB.Value && oA.Value == oB.Value && sA.Value == sB.Value)
                return EquivalentOperands(srcA, srcB, merge, guard, definitions, depth + 1);
            if (definitions.TryGetValue(la, out var phiA) && phiA is { OpCode: OpCode.Phi, Operands.Count: > 1 })
                return AllPhiInputsEquivalent(phiA, la, b, merge, guard, definitions, depth + 1, isLeft: true);
            if (definitions.TryGetValue(lb, out var phiB) && phiB is { OpCode: OpCode.Phi, Operands.Count: > 1 })
                return AllPhiInputsEquivalent(phiB, lb, a, merge, guard, definitions, depth + 1, isLeft: false);
            return false;
        }

        if (a is LocalVariable phiLa && definitions.TryGetValue(phiLa, out var phiDefA) && phiDefA is { OpCode: OpCode.Phi, Operands.Count: > 1 })
            return AllPhiInputsEquivalent(phiDefA, phiLa, b, merge, guard, definitions, depth + 1, isLeft: true);
        if (b is LocalVariable phiLb && definitions.TryGetValue(phiLb, out var phiDefB) && phiDefB is { OpCode: OpCode.Phi, Operands.Count: > 1 })
            return AllPhiInputsEquivalent(phiDefB, phiLb, a, merge, guard, definitions, depth + 1, isLeft: false);

        return (a, b) switch
        {
            (Immediate ia, Immediate ib) => ia.Value == ib.Value,
            (StringLiteral sa, StringLiteral sb) => sa.Value == sb.Value,
            (FieldReference fa, FieldReference fb) => SameField(fa.Field, fb.Field) && fa.Offset == fb.Offset
                && (fa.Field.IsStatic || EquivalentOperands(fa.Local, fb.Local, merge, guard, definitions, depth + 1)),
            (MemoryOperand ma, MemoryOperand mb) => ma.WidthBits == mb.WidthBits && ma.IsFloatingPoint == mb.IsFloatingPoint
                && ma.SignExtend == mb.SignExtend && ma.ClearUpper32 == mb.ClearUpper32 && ma.Addend == mb.Addend && ma.Scale == mb.Scale
                && EquivalentNullable(ma.Base, mb.Base, merge, guard, definitions, depth + 1)
                && EquivalentNullable(ma.Index, mb.Index, merge, guard, definitions, depth + 1),
            _ => ReferenceEquals(a, b),
        };
    }

    private static bool AllPhiInputsEquivalent(ISIL.Instruction phi, LocalVariable phiLocal, IOperand other, Block merge, Block guard,
        Dictionary<LocalVariable, ISIL.Instruction> definitions, int depth, bool isLeft)
    {
        var anyNonSelf = false;
        for (var i = 1; i < phi.Operands.Count; i++)
        {
            var input = phi.Operands[i];
            if (ReferenceEquals(input, phiLocal)) continue;
            anyNonSelf = true;
            var ok = isLeft
                ? EquivalentOperands(input, other, merge, guard, definitions, depth)
                : EquivalentOperands(other, input, merge, guard, definitions, depth);
            if (!ok) return false;
        }
        return anyNonSelf;
    }

    private static bool EquivalentNullable(IOperand? a, IOperand? b, Block merge, Block guard, Dictionary<LocalVariable, ISIL.Instruction> definitions, int depth = 0)
        => a == null ? b == null : b != null && EquivalentOperands(a, b, merge, guard, definitions, depth);

    private static IOperand ResolveMergePhi(IOperand operand, Block merge, Block guard, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (operand is not LocalVariable local
            || !definitions.TryGetValue(local, out var definition)
            || definition.OpCode != OpCode.Phi
            || !merge.Instructions.Contains(definition))
            return operand;

        var guardEdge = merge.Predecessors.IndexOf(guard);
        if (guardEdge < 0 || 1 + guardEdge >= definition.Operands.Count)
            return operand;

        return ChaseCopies(definition.Operands[1 + guardEdge], definitions);
    }

    private static IOperand ChaseCopies(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions, HashSet<LocalVariable>? visited = null)
    {
        var hops = 0;

        while (hops++ < 8 && operand is LocalVariable local
            && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable or FieldReference] })
            {
                operand = definition.Operands[1];
                continue;
            }
            if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, LocalVariable or FieldReference, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
            {
                operand = definition.Operands[2];
                continue;
            }
            if (definition is { OpCode: OpCode.Phi, Operands.Count: > 1 })
            {
                visited ??= [];
                if (!visited.Add(local)) break;
                IOperand? unique = null;
                var uniform = true;
                for (var i = 1; i < definition.Operands.Count; i++)
                {
                    var inc = definition.Operands[i];
                    if (ReferenceEquals(inc, local)) continue;
                    var chased = ChaseCopies(inc, definitions, visited);
                    if (ReferenceEquals(chased, local)) continue;
                    if (unique == null) unique = chased;
                    else if (!ReferenceEquals(unique, chased)
                        && !(unique is Immediate uImm && chased is Immediate cImm && uImm.Value == cImm.Value))
                    {
                        uniform = false;
                        break;
                    }
                }
                if (uniform && unique != null)
                {
                    operand = unique;
                    continue;
                }
            }
            break;
        }

        return operand;
    }

    private static bool IsBarrierInstruction(ISIL.Instruction instruction, Dictionary<LocalVariable, ISIL.Instruction> definitions,
        BarrierInfo barrier, ISet<ISIL.Instruction>? metadataReads, ref bool sawBitmapStore, ref bool sawPageShift)
    {
        if (metadataReads?.Contains(instruction) == true)
            return true;

        // Reads of application storage can throw or influence a result, even when
        // the instruction only assigns a scratch register. Only runtime data (or non-faulting
        // value-type local field / private IsStorage stack reloads) is allowed.
        foreach (var operand in instruction.Operands)
            if (operand is MemoryOperand memory
                ? !IsFlagValue(memory, barrier.FlagAddress, definitions) && !TryBitmapAddress(memory, definitions, barrier.BitmapAddress, out _)
                    && !(instruction.Destination is LocalVariable && memory is { Base: LocalVariable { Register.IsStorage: true }, Index: null, Scale: 0 })
                : operand is FieldReference { Field.IsStatic: false, Local.Type.IsValueType: true } && instruction.Destination is LocalVariable
                    ? false
                    : DeadCodeEliminator.MayFault(operand))
                return false;

        switch (instruction.OpCode)
        {
            case OpCode.Nop:
            case OpCode.Jump:
            case OpCode.ConditionalJump:
                return true;

            case OpCode.CompareExchange when instruction.Operands is [LocalVariable, MemoryOperand memory, var value, var comparand, Immediate { Value: 64 }]
                && TryBitmapAddress(memory, definitions, barrier.BitmapAddress, out var page)
                && IsBitmapUpdate(value, comparand, memory, page, definitions):
                sawBitmapStore = true;
                return true;

            case OpCode.Move when instruction.Operands is [MemoryOperand memory, var value]
                && TryBitmapAddress(memory, definitions, barrier.BitmapAddress, out var page)
                && IsBitmapUpdate(value, null, memory, page, definitions):
                sawBitmapStore = true;
                return true;

            case OpCode.ShiftRight or OpCode.ShiftRightUnsigned when instruction.Operands is [LocalVariable, _, Immediate { Value: 12 }]:
                sawPageShift = true;
                return true;

            case OpCode.Move:
            case OpCode.IntegerInsert or OpCode.IntegerExtract:
            case OpCode.Phi:
            case OpCode.Add or OpCode.Subtract or OpCode.Multiply:
            case OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
            case OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.Negate:
            case >= OpCode.CheckEqual and <= OpCode.FloatCompareFlag:
                return instruction.Operands is [LocalVariable, ..];
        }

        return false;
    }

    private static IOperand ChaseValue(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        for (var n = 0; n < 64 && operand is LocalVariable local && definitions.TryGetValue(local, out var definition); n++)
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) operand = source;
            else if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var extracted, Immediate { Value: 64 }, Immediate { Value: 0 }, _] }) operand = extracted;
            else if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var dword, Immediate { Value: 32 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }
                && FitsUnsignedDword(dword, definitions)) operand = dword;
            else if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var inserted, Immediate { Value: 64 }, Immediate { Value: 0 }] }) operand = inserted;
            else if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var word, Immediate { Value: 32 }, Immediate { Value: 0 }] }
                && FitsUnsignedDword(word, definitions)) operand = word;
            else break;
        }
        return operand;
    }

    // A mask observes only these low bits. Unlike ChaseValue, this is not a
    // proof that the entire value is unchanged: a page shift can exceed a
    // dword, while the runtime's 21-bit page mask still survives a dword read.
    private static IOperand ChaseLowBits(IOperand operand, int bits, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (seen.Count < 64 && operand is LocalVariable local && seen.Add(local)
            && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] }) operand = copied;
            else if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var extracted, Immediate width, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                && width.Value is 8 or 16 or 32 or 64 && width.Value >= bits) operand = extracted;
            else if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var inserted, Immediate insertedWidth, Immediate { Value: 0 }] }
                && insertedWidth.Value is 8 or 16 or 32 or 64 && insertedWidth.Value >= bits) operand = inserted;
            else break;
        }
        return operand;
    }

    private static bool FitsUnsignedDword(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) operand = source;
            else if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var sourceBits, Immediate { Value: 64 }, Immediate { Value: 0 }, _] }) operand = sourceBits;
            else if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var inserted, Immediate { Value: 64 }, Immediate { Value: 0 }] }) operand = inserted;
            else if (definition is { OpCode: OpCode.And, Operands: [_, var left, var right] })
                return left is Immediate { Value: >= 0 and <= uint.MaxValue } || right is Immediate { Value: >= 0 and <= uint.MaxValue };
            else if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate { Value: 8 or 16 or 32 } width, Immediate offset, Immediate { Value: 0 }] })
                return offset.Value >= 0 && offset.Value <= 64 - width.Value;
            else if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 32 }, Immediate { Value: 0 }] }) return true;
            else return false;
        }
        return operand is Immediate { Value: >= 0 and <= uint.MaxValue };
    }

    private static bool TryDefinition(IOperand operand, OpCode opcode, Dictionary<LocalVariable, ISIL.Instruction> definitions, out ISIL.Instruction definition)
    {
        operand = ChaseValue(operand, definitions);
        if (operand is LocalVariable local && definitions.TryGetValue(local, out definition!)
            && (definition.OpCode == opcode || opcode == OpCode.ShiftRight && definition.OpCode == OpCode.ShiftRightUnsigned))
            return true;
        definition = null!;
        return false;
    }

    private static bool IsMaskedPage(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (!TryDefinition(operand, OpCode.And, definitions, out var mask)) return false;
        var left = ChaseLowBits(mask.Operands[1], 21, definitions);
        var right = ChaseLowBits(mask.Operands[2], 21, definitions);
        var shifted = left is Immediate { Value: 0x1FFFFF } ? right : right is Immediate { Value: 0x1FFFFF } ? left : null;
        return shifted != null && TryDefinition(shifted, OpCode.ShiftRight, definitions, out var shift)
            && ChaseValue(shift.Operands[2], definitions) is Immediate { Value: 12 };
    }

    private static bool SameField(FieldAnalysisContext a, FieldAnalysisContext b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a is NativeScalarFieldAccessAnalysisContext sa && b is NativeScalarFieldAccessAnalysisContext sb)
            return SameField(sa.Storage, sb.Storage) && sa.Offset == sb.Offset
                && sa.FieldPath.Count == sb.FieldPath.Count
                && Enumerable.Range(0, sa.FieldPath.Count).All(i => SameField(sa.FieldPath[i], sb.FieldPath[i]));
        if (a is NativeScalarFieldAccessAnalysisContext saOnly && SameField(saOnly.Storage, b) && saOnly.Offset == b.Offset)
            return true;
        if (b is NativeScalarFieldAccessAnalysisContext sbOnly && SameField(a, sbOnly.Storage) && a.Offset == sbOnly.Offset)
            return true;
        if (a is ConcreteGenericFieldAnalysisContext ca && b is ConcreteGenericFieldAnalysisContext cb)
            return ReferenceEquals(ca.BaseFieldContext, cb.BaseFieldContext)
                && NativeMethodInfoDispatchRecovery.SameType(ca.DeclaringType, cb.DeclaringType)
                && ca.Offset == cb.Offset;
        return false;
    }

    private static bool TryResolveConstant(IOperand operand, Dictionary<LocalVariable, ISIL.Instruction> definitions, out long value)
    {
        var memo = new Dictionary<LocalVariable, (bool Ok, long Val)>();
        return Resolve(operand, new HashSet<LocalVariable>(), out value);

        bool Resolve(IOperand op, HashSet<LocalVariable> active, out long res)
        {
            res = 0;
            op = ChaseValue(op, definitions);
            if (op is Immediate imm) { res = imm.Value; return true; }
            if (op is not LocalVariable local) return false;
            if (memo.TryGetValue(local, out var cached)) { res = cached.Val; return cached.Ok; }
            if (!definitions.TryGetValue(local, out var def)) { memo[local] = (false, 0); return false; }
            if (!active.Add(local)) return false;
            try
            {
                if (def is { OpCode: OpCode.Phi, Operands.Count: > 1 })
                {
                    var hasValue = false;
                    long unified = 0;
                    for (var i = 1; i < def.Operands.Count; i++)
                    {
                        var inc = def.Operands[i];
                        if (inc is LocalVariable incL && active.Contains(incL)) continue;
                        if (!Resolve(inc, active, out var v)) { memo[local] = (false, 0); return false; }
                        if (!hasValue) { unified = v; hasValue = true; }
                        else if (unified != v) { memo[local] = (false, 0); return false; }
                    }
                    memo[local] = (hasValue, unified);
                    res = unified;
                    return hasValue;
                }
                memo[local] = (false, 0);
                return false;
            }
            finally { active.Remove(local); }
        }
    }

    // Flatten LEA's different native encodings to bitmap + 8 * (maskedPage >> 6).
    private static bool TryBitmapAddress(MemoryOperand memory, Dictionary<LocalVariable, ISIL.Instruction> definitions, ulong bitmap, out IOperand page)
    {
        page = null!;
        if (memory.WidthBits != 64) return false;
        var constant = memory.Addend;
        IOperand? word = null;
        bool Flatten(IOperand operand, long factor, int depth)
        {
            if (depth > 32) return false;
            operand = ChaseValue(operand, definitions);
            if (operand is Immediate immediate)
            {
                constant = unchecked(constant + immediate.Value * factor);
                return true;
            }
            if (TryResolveConstant(operand, definitions, out var phiConst))
            {
                constant = unchecked(constant + phiConst * factor);
                return true;
            }
            if (TryDefinition(operand, OpCode.Add, definitions, out var add))
                return Flatten(add.Operands[1], factor, depth + 1) && Flatten(add.Operands[2], factor, depth + 1);
            if (TryDefinition(operand, OpCode.Multiply, definitions, out var multiply))
            {
                var left = ChaseValue(multiply.Operands[1], definitions);
                var right = ChaseValue(multiply.Operands[2], definitions);
                return left is Immediate scale ? Flatten(right, unchecked(factor * scale.Value), depth + 1)
                    : right is Immediate scale2 && Flatten(left, unchecked(factor * scale2.Value), depth + 1);
            }
            if (factor != 8 || word != null || !TryDefinition(operand, OpCode.ShiftRight, definitions, out var shift)
                || ChaseValue(shift.Operands[2], definitions) is not Immediate { Value: 6 }
                || !IsMaskedPage(shift.Operands[1], definitions))
                return false;
            word = ChaseValue(shift.Operands[1], definitions);
            return true;
        }
        if ((memory.Base != null && !Flatten(memory.Base, 1, 0))
            || (memory.Index != null && !Flatten(memory.Index, memory.Scale, 0))
            || unchecked((ulong)constant) != bitmap || word == null)
            return false;
        page = word;
        return true;
    }

    private static bool SameMemory(MemoryOperand a, MemoryOperand b, Dictionary<LocalVariable, ISIL.Instruction> definitions) =>
        a.WidthBits == b.WidthBits && a.Addend == b.Addend && a.Scale == b.Scale
        && Equals(a.Base == null ? null : ChaseValue(a.Base, definitions), b.Base == null ? null : ChaseValue(b.Base, definitions))
        && Equals(a.Index == null ? null : ChaseValue(a.Index, definitions), b.Index == null ? null : ChaseValue(b.Index, definitions));

    private static bool IsBitmapUpdate(IOperand value, IOperand? comparand, MemoryOperand memory, IOperand page, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        bool IsLoad(IOperand operand) => ChaseValue(operand, definitions) is MemoryOperand source && SameMemory(source, memory, definitions);
        bool IsBit(IOperand operand)
        {
            if (!TryDefinition(operand, OpCode.ShiftLeft, definitions, out var bit)
                || ChaseValue(bit.Operands[1], definitions) is not Immediate { Value: 1 }
                || !TryDefinition(bit.Operands[2], OpCode.And, definitions, out var mask))
                return false;
            var left = ChaseLowBits(mask.Operands[1], 6, definitions);
            var right = ChaseLowBits(mask.Operands[2], 6, definitions);
            var pageBits = ChaseLowBits(page, 6, definitions);
            return left is Immediate { Value: 63 } && Equals(right, pageBits)
                || right is Immediate { Value: 63 } && Equals(left, pageBits);
        }
        if (comparand != null && !IsLoad(comparand)) return false;
        return TryDefinition(value, OpCode.Or, definitions, out var update)
            && (IsLoad(update.Operands[1]) && IsBit(update.Operands[2])
                || IsLoad(update.Operands[2]) && IsBit(update.Operands[1]));
    }

    private static void RemoveDeadRuntimeReads(ISILControlFlowGraph cfg, Dictionary<LocalVariable, ISIL.Instruction> definitions, BarrierInfo barrier)
    {
        var used = new HashSet<LocalVariable>(cfg.Blocks.SelectMany(b => b.Instructions).SelectMany(DeadCodeEliminator.UsedLocals));
        foreach (var instruction in cfg.Blocks.SelectMany(b => b.Instructions))
        {
            if (instruction.Destination is not LocalVariable destination || used.Contains(destination)) continue;
            var memory = instruction switch
            {
                { OpCode: OpCode.Move, Operands: [_, MemoryOperand read] } => (MemoryOperand?)read,
                { OpCode: OpCode.IntegerInsert, Operands: [_, _, MemoryOperand { WidthBits: 32 } read, Immediate { Value: 32 }, Immediate { Value: 0 }] }
                    when IsFlagValue(read, barrier.FlagAddress, definitions) => read,
                _ => null,
            };
            if (memory is { } proven && (IsFlagValue(proven, barrier.FlagAddress, definitions)
                || TryBitmapAddress(proven, definitions, barrier.BitmapAddress, out _)))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }
        }
        DeadCodeEliminator.Run(cfg);
    }

    private static bool ChangesLivePhi(Candidate candidate, HashSet<LocalVariable> live, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        var merge = candidate.Merge;
        var guardEdge = merge.Predecessors.IndexOf(candidate.Guard);
        foreach (var phi in merge.Instructions)
        {
            if (phi.OpCode != OpCode.Phi || phi.Destination is not LocalVariable result || !live.Contains(result)) continue;
            if (guardEdge < 0 || 1 + guardEdge >= phi.Operands.Count) return true;
            var guardVal = phi.Operands[1 + guardEdge];
            for (var edge = 0; edge < merge.Predecessors.Count; edge++)
            {
                var pred = merge.Predecessors[edge];
                if (candidate.Region.Contains(pred))
                {
                    if (1 + edge >= phi.Operands.Count) return true;
                    var regVal = ResolveBarrierStorageReload(phi.Operands[1 + edge], candidate, definitions);
                    if (!EquivalentOperands(regVal, guardVal, merge, candidate.Guard, definitions))
                        return true;
                }
                else if (candidate.Bridges.Contains(pred))
                {
                    if (1 + edge >= phi.Operands.Count) return true;
                    // Evaluate mergePhi[bridge] backward along every `region -> bridge` incoming edge.
                    var bridgeVal = phi.Operands[1 + edge];
                    for (var bEdge = 0; bEdge < pred.Predecessors.Count; bEdge++)
                    {
                        if (!candidate.Region.Contains(pred.Predecessors[bEdge])) continue;
                        var resolved = ResolveBarrierStorageReload(EvalThroughBridge(bridgeVal, pred, bEdge, definitions), candidate, definitions);
                        if (!EquivalentOperands(resolved, guardVal, merge, candidate.Guard, definitions))
                            return true;
                    }
                }
            }
        }
        return false;

        // If a barrier-path local reloads a private IsStorage stack slice that was never written inside
        // the barrier region and was written with value `v` in `candidate.Guard`, resolve to `v`.
        static IOperand ResolveBarrierStorageReload(IOperand op, Candidate cand, Dictionary<LocalVariable, ISIL.Instruction> defs)
        {
            if (ChaseCopies(op, defs) is not LocalVariable lv || !defs.TryGetValue(lv, out var def)
                || def is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable storage, Index: null, Scale: 0 } readMem] }
                || !storage.Register.IsStorage)
                return op;
            if (!cand.Region.Any(b => b.Instructions.Contains(def))) return op;
            // Ensure no instruction in the barrier region writes to `storage`.
            foreach (var rb in cand.Region)
                foreach (var ri in rb.Instructions)
                    if (ri.Destination is MemoryOperand { Base: LocalVariable wb } && ReferenceEquals(wb, storage))
                        return op;
            // Find the last store to `[storage + readMem.Addend]` of matching width in `cand.Guard` with no intervening overlap.
            var gIns = cand.Guard.Instructions;
            var rEnd = readMem.Addend + System.Math.Max(1, readMem.WidthBits / 8);
            for (var k = gIns.Count - 1; k >= 0; k--)
            {
                var gi = gIns[k];
                if (gi.IsCall || gi.OpCode == OpCode.IndirectCall) return op;
                if (gi is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable gb, Index: null, Scale: 0 } gm, var gv] }
                    && ReferenceEquals(gb, storage))
                {
                    if (gm.Addend == readMem.Addend && gm.WidthBits == readMem.WidthBits)
                        return gv;
                    var gEnd = gm.Addend + System.Math.Max(1, gm.WidthBits / 8);
                    if (gm.Addend < rEnd && gEnd > readMem.Addend)
                        return op;
                }
            }
            return op;
        }

        static IOperand EvalThroughBridge(IOperand op, Block bridge, int predEdgeIdx, Dictionary<LocalVariable, ISIL.Instruction> defs)
        {
            var seen = new HashSet<LocalVariable>();
            while (op is LocalVariable l && seen.Add(l) && defs.TryGetValue(l, out var def) && bridge.Instructions.Contains(def))
            {
                if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { op = src; continue; }
                if (def.OpCode == OpCode.Phi && 1 + predEdgeIdx < def.Operands.Count) { op = def.Operands[1 + predEdgeIdx]; continue; }
                break;
            }
            return op;
        }
    }

    private static HashSet<LocalVariable> FindEscapingValues(ISILControlFlowGraph cfg, HashSet<Block> union, HashSet<Block> guards,
        X86RegisterInputs? nativeInputs = null, MethodAnalysisContext? method = null, Dictionary<LocalVariable, ISIL.Instruction>? definitions = null)
    {
        var isWin64 = method?.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false };
        var defBlockMap = new Dictionary<ISIL.Instruction, Block>();
        if (isWin64 && definitions != null)
            foreach (var b in cfg.Blocks)
                foreach (var ins in b.Instructions)
                    defBlockMap[ins] = b;
        var dependencies = new Dictionary<LocalVariable, List<LocalVariable>>();
        var escaped = new HashSet<LocalVariable>();
        var queue = new Queue<LocalVariable>();
        foreach (var block in cfg.Blocks)
        {
            if (union.Contains(block)) continue;
            for (var insIdx = 0; insIdx < block.Instructions.Count; insIdx++)
            {
                var instruction = block.Instructions[insIdx];
                if (guards.Contains(block) && insIdx == block.Instructions.Count - 1) continue;
                var inputs = instruction.OpCode == OpCode.Phi
                    ? instruction.Operands.Skip(1).Where((_, n) => n < block.Predecessors.Count && !union.Contains(block.Predecessors[n])).OfType<LocalVariable>().ToList()
                    : UsedLocalsExcludingUnreadNativeArgs(instruction, nativeInputs, isWin64, method, cfg, block, insIdx, definitions, defBlockMap);
                if (instruction.Destination is LocalVariable destination && !instruction.Operands.Any(DeadCodeEliminator.MayFault)
                    && instruction.OpCode is OpCode.Move or OpCode.Phi or OpCode.Add or OpCode.Subtract or OpCode.Multiply
                        or OpCode.IntegerInsert or OpCode.IntegerExtract or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                        or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.Negate
                        or >= OpCode.CheckEqual and <= OpCode.FloatCompareFlag)
                    dependencies[destination] = inputs;
                else
                    foreach (var input in inputs) queue.Enqueue(input);
            }
        }
        while (queue.Count > 0)
        {
            var local = queue.Dequeue();
            if (!escaped.Add(local) || !dependencies.TryGetValue(local, out var inputs)) continue;
            foreach (var input in inputs) queue.Enqueue(input);
        }
        return escaped;
    }

    private static List<LocalVariable> UsedLocalsExcludingUnreadNativeArgs(
        ISIL.Instruction instruction,
        X86RegisterInputs? nativeInputs,
        bool isWin64,
        MethodAnalysisContext? method,
        ISILControlFlowGraph cfg,
        Block useBlock,
        int useIdx,
        Dictionary<LocalVariable, ISIL.Instruction>? definitions,
        Dictionary<ISIL.Instruction, Block> defBlockMap)
    {
        if ((instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
            && instruction.Operands.Count > 0
            && instruction.NativeArgumentRegisters is { Count: > 0 } regNames)
        {
            var argBase = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 2 : 1;
            var stackCount = instruction.NativeStackArgumentOffsets?.Count ?? 0;
            if (argBase + regNames.Count + stackCount == instruction.Operands.Count)
            {
                var used = new List<LocalVariable>();
                if (instruction.OpCode == OpCode.IndirectCall)
                    foreach (var local in KeyFunctionRecovery.ReadLocals(instruction.Operands[0]))
                        used.Add(local);
                var directTarget = instruction.IsCall && instruction.Operands[0] is Immediate { UnsignedValue: var tv } && tv != 0 ? tv : 0UL;
                MethodAnalysisContext? indirectMethodTarget = null;
                if (instruction.OpCode == OpCode.IndirectCall
                    && instruction.Operands[0] is MemoryOperand { Base: LocalVariable targetBase, Index: null, Scale: 0, Addend: 0 or 8 }
                    && targetBase.Type is RuntimeMethodInfoAnalysisContext rmi && !rmi.RepresentedMethod.IsAbstract)
                    indirectMethodTarget = rmi.RepresentedMethod;

                for (var i = argBase; i < instruction.Operands.Count; i++)
                {
                    var regIdx = i - argBase;
                    if (regIdx < regNames.Count)
                    {
                        var regName = regNames[regIdx];
                        if (directTarget != 0 && nativeInputs != null && TryMapNativeRegister(regName, out var nativeReg)
                            && nativeInputs.DoesNotRead(directTarget, nativeReg))
                            continue;
                        if (isWin64 && instruction.Operands[i] is LocalVariable argLocal
                            && regName is "rcx" or "rdx" or "r8" or "r9" or "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5")
                        {
                            if (indirectMethodTarget != null && method?.AppContext.InstructionSet.CallingConventionResolver is { } conv
                                && !conv.ResolveForManagedInCaller(indirectMethodTarget, method)
                                    .Take((indirectMethodTarget.IsStatic ? 0 : 1) + indirectMethodTarget.Parameters.Count)
                                    .Any(a => a is ISIL.Register r && r.Name == regName))
                                continue;
                            if (definitions != null && definitions.TryGetValue(argLocal, out var defIns)
                                && defBlockMap.TryGetValue(defIns, out var defBlock)
                                && HasInterveningCallOnAllPaths(defBlock, defIns, useBlock, useIdx))
                                continue;
                        }
                    }
                    foreach (var local in KeyFunctionRecovery.ReadLocals(instruction.Operands[i]))
                        used.Add(local);
                }
                return used;
            }
        }
        return DeadCodeEliminator.UsedLocals(instruction).ToList();
    }

    // Returns true iff EVERY path from `defIns` in `defBlock` to `(useBlock, useIdx)` passes through
    // at least one intervening call (which clobbers Win64 volatile registers).
    private static bool HasInterveningCallOnAllPaths(Block defBlock, ISIL.Instruction defIns, Block useBlock, int useIdx)
    {
        var defIdx = defBlock.Instructions.IndexOf(defIns);
        if (defIdx < 0) return false;
        if (defBlock == useBlock && defIdx < useIdx)
        {
            for (var k = defIdx + 1; k < useIdx; k++)
                if (defBlock.Instructions[k].IsCall || defBlock.Instructions[k].OpCode == OpCode.IndirectCall)
                    return true;
            return false;
        }
        // Check if `defBlock` itself has a call strictly after `defIns`.
        for (var k = defIdx + 1; k < defBlock.Instructions.Count; k++)
            if (defBlock.Instructions[k].IsCall || defBlock.Instructions[k].OpCode == OpCode.IndirectCall)
                return true;

        var visited = new HashSet<Block> { defBlock };
        var queue = new Queue<Block>();
        foreach (var succ in defBlock.Successors)
            if (visited.Add(succ)) queue.Enqueue(succ);

        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            if (cur == useBlock)
            {
                var hasCallBeforeUse = false;
                for (var k = 0; k < useIdx; k++)
                    if (cur.Instructions[k].IsCall || cur.Instructions[k].OpCode == OpCode.IndirectCall)
                    { hasCallBeforeUse = true; break; }
                if (!hasCallBeforeUse) return false;
                continue;
            }
            var hasCall = false;
            foreach (var ins in cur.Instructions)
                if (ins.IsCall || ins.OpCode == OpCode.IndirectCall) { hasCall = true; break; }
            if (hasCall) continue;
            foreach (var succ in cur.Successors)
                if (visited.Add(succ)) queue.Enqueue(succ);
        }
        return true;
    }

    private static bool TryMapNativeRegister(string name, out Iced.Intel.Register register)
    {
        register = name switch
        {
            "rcx" => Iced.Intel.Register.RCX,
            "rdx" => Iced.Intel.Register.RDX,
            "r8" => Iced.Intel.Register.R8,
            "r9" => Iced.Intel.Register.R9,
            "xmm0" => Iced.Intel.Register.XMM0,
            "xmm1" => Iced.Intel.Register.XMM1,
            "xmm2" => Iced.Intel.Register.XMM2,
            "xmm3" => Iced.Intel.Register.XMM3,
            _ => Iced.Intel.Register.None,
        };
        return register != Iced.Intel.Register.None;
    }
}
