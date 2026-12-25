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
        RecoverMetadataInitGuards(method);
        if (!method.ControlFlowGraph!.Blocks.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.RunClassConstructor))) return;
        if (X86ClassInitHelpers.GetInitializer(method.AppContext) is { } initializer) Run(method, initializer.CompletedOffset);
    }

    // Recovers IL2CPP `ClassInlines::InitFromCodegenSlow` metadata-initialization guards:
    //   guard: flag = [klass + 0x132]; if ((flag & 1) != 0) goto merge; else goto init;
    //   init:  res = Call <InitFromCodegenSlow>, klass, ...; goto merge;
    //   merge: phi(klass, res) -> klass (InitFromCodegenSlow initializes Il2CppClass metadata
    //          tables — not .cctor — and returns its input klass unchanged).
    internal static bool RecoverMetadataInitGuards(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph;
        if (cfg == null) return false;
        if (method.RawBytes.Length != 0 && X86Utils.Iterate(method).Any(i => i.Mnemonic != Native.Mnemonic.Lea
            && i.SegmentPrefix is Native.Register.FS or Native.Register.GS)) return false;

        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var changed = false;
        var flagReads = new HashSet<Instruction>();

        foreach (var guard in cfg.Blocks.ToList())
        {
            if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump)
                continue;
            if (MetadataFlagPredicate(jump.Operands[1], definitions, method, new HashSet<LocalVariable>()) is not { } pred)
                continue;

            var target = jump.Operands[0] switch { Block b => b, Instruction ins => cfg.FindBlockByInstruction(ins), _ => null };
            if (target == null || !guard.Successors.Contains(target)) continue;
            var other = guard.Successors.Single(s => s != target);
            var init = pred.JumpIfZero ? target : other;
            var merge = pred.JumpIfZero ? other : target;
            if (merge == cfg.ExitBlock || merge == cfg.EntryBlock) continue;

            var region = new HashSet<Block>();
            var cursor = init;
            Instruction? initCall = null;
            var valid = true;
            while (cursor != merge)
            {
                if (cursor == guard || cursor == cfg.ExitBlock || cursor.Successors.Count != 1 || !region.Add(cursor)
                    || cursor.Predecessors.Any(p => p != guard && !region.Contains(p)))
                { valid = false; break; }

                foreach (var ins in cursor.Instructions)
                {
                    if (ins.OpCode is OpCode.Nop or OpCode.Jump) continue;
                    if (initCall == null && ins.OpCode == OpCode.Call && ins.Operands.Count >= 3
                        && ins.Operands[0] is Immediate { UnsignedValue: var callVa }
                        && X86ClassInitHelpers.IsMetadataInitializer(method.AppContext, callVa)
                        && MetadataValueProof.ExactType(ins.Operands[2], definitions, method) is { } callType
                        && NativeMethodInfoDispatchRecovery.SameType(callType, pred.Type))
                    {
                        initCall = ins;
                        continue;
                    }
                    if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] })
                        continue;
                    if (ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable, _, LocalVariable or Immediate, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                        continue;
                    valid = false;
                    break;
                }
                if (!valid) break;
                cursor = cursor.Successors[0];
            }

            if (!valid || initCall == null || initCall.Destination is not LocalVariable callResult) continue;

            var bypassIdx = merge.Predecessors.IndexOf(guard);
            if (bypassIdx < 0) continue;

            // Every phi in merge must either agree on both paths OR join (klass, callResult) where callResult returns klass unchanged.
            var phisOk = true;
            foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi))
            {
                if (phi.Operands.Count <= bypassIdx + 1) { phisOk = false; break; }
                var bypassVal = phi.Operands[bypassIdx + 1];
                for (var edge = 0; edge < merge.Predecessors.Count; edge++)
                {
                    if (!region.Contains(merge.Predecessors[edge])) continue;
                    if (phi.Operands.Count <= edge + 1) { phisOk = false; break; }
                    var initVal = phi.Operands[edge + 1];
                    if (MetadataValueProof.SameValue(initVal, bypassVal, definitions)
                        || MetadataValueProof.SameValue(PeelInsert(initVal, definitions), PeelInsert(bypassVal, definitions), definitions)) continue;
                    if (ChasesTo(initVal, callResult, definitions)
                        && MetadataValueProof.ExactType(bypassVal, definitions, method) is { } bypassType
                        && NativeMethodInfoDispatchRecovery.SameType(bypassType, pred.Type))
                        continue;
                    phisOk = false;
                    break;
                }
                if (!phisOk) break;
            }
            if (!phisOk) continue;

            // No other instruction outside region (except merge phis) may use a value defined inside region.
            var regionDefs = new HashSet<LocalVariable>(region.SelectMany(b => b.Instructions).Select(i => i.Destination).OfType<LocalVariable>());
            if (cfg.Blocks.Where(b => !region.Contains(b)).SelectMany(b => b.Instructions)
                .Where(i => !(i.OpCode == OpCode.Phi && merge.Instructions.Contains(i)))
                .Any(i => DeadCodeEliminator.UsedLocals(i).Any(regionDefs.Contains)))
                continue;

            MetadataInitGuardRemover.Excise(cfg, guard, init, merge, region);
            // Collapse any single-input phis in merge into Moves right away so ExactType/SsaSimplifier see klass immediately.
            foreach (var phi in merge.Instructions)
            {
                if (phi.OpCode == OpCode.Phi && phi.Operands.Count == 2)
                    phi.OpCode = OpCode.Move;
            }
            flagReads.UnionWith(pred.Reads);
            changed = true;
        }

        if (!changed) return false;
        DeadCodeEliminator.Run(method);
        var used = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
        foreach (var read in flagReads)
            if (read.Destination is LocalVariable dst && !used.Contains(dst))
            { read.OpCode = OpCode.Nop; read.SetOperands(); }
        DeadCodeEliminator.Run(method);
        method.DominatorInfo = new DominatorInfo(cfg);
        return true;

        static IOperand PeelInsert(IOperand op, Dictionary<LocalVariable, Instruction> defs)
        {
            var seen = new HashSet<LocalVariable>();
            while (op is LocalVariable lv && seen.Add(lv) && defs.TryGetValue(lv, out var d))
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, var s] }) { op = s; continue; }
                if (d is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var s2, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }) { op = s2; continue; }
                break;
            }
            return op;
        }

        static bool ChasesTo(IOperand op, LocalVariable target, Dictionary<LocalVariable, Instruction> defs)
        {
            var seen = new HashSet<LocalVariable>();
            while (op is LocalVariable local && seen.Add(local))
            {
                if (ReferenceEquals(local, target)) return true;
                if (!defs.TryGetValue(local, out var d) || d is not { OpCode: OpCode.Move, Operands: [_, var src] }) break;
                op = src;
            }
            return false;
        }

        static (TypeAnalysisContext Type, bool JumpIfZero, HashSet<Instruction> Reads)? MetadataFlagPredicate(
            IOperand operand, Dictionary<LocalVariable, Instruction> defs, MethodAnalysisContext ownerMethod, HashSet<LocalVariable> seen)
        {
            if (operand is not LocalVariable local || !seen.Add(local) || !defs.TryGetValue(local, out var def))
                return null;
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] })
                return MetadataFlagPredicate(src, defs, ownerMethod, seen);
            if (def is { OpCode: OpCode.Not, Operands: [_, var inv] }
                && MetadataFlagPredicate(inv, defs, ownerMethod, seen) is { } inner)
                return (inner.Type, !inner.JumpIfZero, inner.Reads);
            if (def is { OpCode: OpCode.CheckEqual, Operands: [_, var eqL, Immediate { Value: 0 }] }
                && MetadataFlagPredicate(eqL, defs, ownerMethod, seen) is { } eqInner)
                return (eqInner.Type, !eqInner.JumpIfZero, eqInner.Reads);
            if (def is { OpCode: OpCode.IntegerTestFlag, Operands: [_, var lhs, var rhs, Immediate { Value: 8 }, Immediate { Value: (int)IntegerFlag.Zero }] })
            {
                var flagOp = rhs is Immediate { Value: 1 } ? lhs : lhs is Immediate { Value: 1 } ? rhs : null;
                if (flagOp != null && MatchMetadataFlagRead(flagOp, defs, ownerMethod) is { } flag)
                    return (flag.Type, true, flag.Reads);
            }
            return null;
        }

        static (TypeAnalysisContext Type, HashSet<Instruction> Reads)? MatchMetadataFlagRead(
            IOperand operand, Dictionary<LocalVariable, Instruction> defs, MethodAnalysisContext ownerMethod)
        {
            var reads = new HashSet<Instruction>();
            var seen = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && seen.Add(local) && defs.TryGetValue(local, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var src] })
            {
                if (src is MemoryOperand) reads.Add(def);
                operand = src;
            }
            // Il2CppClass::initialized_and_no_error bit 0 lives at a positive byte offset (0x132 in metadata v31 / 2021.3).
            if (operand is not MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0, WidthBits: 8, IsFloatingPoint: false } mem
                || mem.Addend is <= 0 or > 0x200
                || MetadataValueProof.ExactType(owner, defs, ownerMethod) is not { } type)
                return null;
            return (type, reads);
        }
    }

    internal static void Run(MethodAnalysisContext method, long completedOffset)
    {
        if (method.RawBytes.Length != 0 && X86Utils.Iterate(method).Any(i => i.Mnemonic != Native.Mnemonic.Lea
            && i.SegmentPrefix is Native.Register.FS or Native.Register.GS)) return;
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        var flagReads = new HashSet<Instruction>();
        var initializedTypes = new HashSet<TypeAnalysisContext>();
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var dominators = new DominatorInfo(cfg);
        var roundChanged = true;
        for (var round = 0; round < 16 && roundChanged; round++)
        {
            roundChanged = false;
            if (round > 0)
            {
                definitions = MetadataValueProof.Definitions(cfg.Instructions);
                dominators = new DominatorInfo(cfg);
            }
            foreach (var guard in cfg.Blocks.ToList())
            {
                if (!cfg.Blocks.Contains(guard)) continue;
                if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump
                    || Predicate(jump.Operands[1], guard, new HashSet<LocalVariable>()) is not { } predicate) continue;
                var target = jump.Operands[0] switch { Block block => block, Instruction instruction => cfg.FindBlockByInstruction(instruction), _ => null };
                if (target == null || !guard.Successors.Contains(target)) continue;
                var other = guard.Successors.Single(s => s != target);
                var init = predicate.IsZero ? target : other;
                var merge = predicate.IsZero ? other : target;
                if (merge == cfg.ExitBlock || merge == cfg.EntryBlock) continue;

                // Post-SSA critical-edge split on the bypass arm: a single-entry, single-exit block
                // containing only Nop/Jump and pure Phi-deconstruction Moves.
                Block? bypassSplit = null;
                var bypassMoves = new List<(LocalVariable Dst, IOperand Src, Instruction Ins)>();
                if (merge.Predecessors.Count == 1 && merge.Predecessors[0] == guard
                    && merge.Successors.Count == 1
                    && merge.Successors[0] != guard && merge.Successors[0] != cfg.ExitBlock && merge.Successors[0] != cfg.EntryBlock
                    && TryParseBypassSplit(merge, bypassMoves))
                {
                    bypassSplit = merge;
                    merge = bypassSplit.Successors[0];
                }

                var region = new HashSet<Block>();
                var cursor = init;
                Instruction? constructor = null;
                var hoistedFlagInsns = new List<Instruction>();
                var hoistedFlagFields = new Dictionary<LocalVariable, FieldAnalysisContext>();
                var valid = true;
                var tailReturn = false;
                if (bypassSplit == null
                    && init.Successors is [var initNext] && initNext == cfg.ExitBlock
                    && merge.Successors is [var mergeNext] && mergeNext == cfg.ExitBlock
                    && init.Predecessors is [var initPred] && initPred == guard
                    && init.Instructions.Count >= 2 && init.Instructions[^1].OpCode == OpCode.Return
                    && merge.Instructions.Count >= 1 && merge.Instructions[^1].OpCode == OpCode.Return
                    && TryMatchTailReturn(init, merge, predicate.Type, definitions, out var tailCtor))
                {
                    // Tail-return pattern:
                    //   guard: if (cctor_finished != 0) goto merge;
                    //   init:  RunClassConstructor(T); [equivalent static field load(s)]; Return [val];
                    //   merge: [equivalent static field load(s)]; Return [val];
                    // Equivalent to unconditionally calling RunClassConstructor(T) and jumping to merge.
                    region.Add(init);
                    constructor = tailCtor;
                    tailReturn = true;
                }
                if (!tailReturn)
                {
                    while (cursor != merge)
                    {
                        if (cursor == guard || cursor == bypassSplit || cursor == cfg.ExitBlock || cursor.Successors.Count != 1 || !region.Add(cursor)
                            || cursor.Predecessors.Any(p => p != guard && !region.Contains(p))) { valid = false; break; }
                        foreach (var instruction in cursor.Instructions)
                        {
                            if (instruction is { OpCode: OpCode.RunClassConstructor, Operands: [TypeAnalysisContext type] }
                                && NativeMethodInfoDispatchRecovery.SameType(type, predicate.Type) && constructor == null)
                            {
                                constructor = instruction;
                            }
                            else if (instruction.OpCode is OpCode.Nop or OpCode.Jump) { }
                            else if (constructor != null && TryMatchFlagReload(instruction, hoistedFlagFields, out var reloadedDst, out var reloadedFlag))
                            {
                                hoistedFlagInsns.Add(instruction);
                                hoistedFlagFields[reloadedDst] = reloadedFlag;
                            }
                            else if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] })
                            {
                                valid = false;
                                break;
                            }
                        }
                        if (!valid) break;
                        cursor = cursor.Successors[0];
                    }
                }

                // If the bypass arm had a post-SSA split block with Phi-deconstruction Moves, verify that
                // every written local receives an identical value at the end of `region` so hoisting one copy
                // into `guard` after `RunClassConstructor` preserves exact semantics.
                var sharedBypassLocals = new HashSet<LocalVariable>();
                if (valid && constructor != null && bypassMoves.Count > 0)
                {
                    var initLastMoves = new Dictionary<LocalVariable, IOperand>();
                    foreach (var rb in region)
                    {
                        foreach (var ins in rb.Instructions)
                        {
                            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable dst, var src] })
                                initLastMoves[dst] = src;
                            else if (ins.Destination is LocalVariable otherDst)
                                initLastMoves.Remove(otherDst);
                        }
                    }
                    foreach (var (dst, bypassSrc, _) in bypassMoves)
                    {
                        if (!initLastMoves.TryGetValue(dst, out var initSrc) || !SameBypassValue(initSrc, bypassSrc))
                        {
                            valid = false;
                            break;
                        }
                        sharedBypassLocals.Add(dst);
                    }
                }

                var bypassPred = bypassSplit ?? guard;
                var flagPhiRewrites = new List<(Instruction Phi, int BypassOpIdx, IOperand HoistedLocal)>();
                if (!valid || constructor == null || !KeepsValues(cfg, bypassPred, merge, region, definitions, hoistedFlagFields, sharedBypassLocals, flagPhiRewrites)) continue;
                cfg.FindBlockByInstruction(constructor)!.Instructions.Remove(constructor);
                guard.Instructions.Insert(guard.Instructions.Count - 1, constructor);
                foreach (var hIns in hoistedFlagInsns)
                {
                    cfg.FindBlockByInstruction(hIns)!.Instructions.Remove(hIns);
                    guard.Instructions.Insert(guard.Instructions.Count - 1, hIns);
                }
                foreach (var (_, _, bIns) in bypassMoves)
                {
                    bypassSplit!.Instructions.Remove(bIns);
                    guard.Instructions.Insert(guard.Instructions.Count - 1, bIns);
                }
                foreach (var (phi, bypassOpIdx, hoistedLocal) in flagPhiRewrites)
                    phi.SetOperand(bypassOpIdx, hoistedLocal);
                if (bypassSplit != null)
                {
                    var sIdx = guard.Successors.IndexOf(bypassSplit);
                    if (sIdx >= 0) guard.Successors[sIdx] = merge;
                    else if (!guard.Successors.Contains(merge)) guard.Successors.Add(merge);
                    var pIdx = merge.Predecessors.IndexOf(bypassSplit);
                    if (pIdx >= 0) merge.Predecessors[pIdx] = guard;
                    else if (!merge.Predecessors.Contains(guard)) merge.Predecessors.Add(guard);
                    bypassSplit.Predecessors.Clear();
                    bypassSplit.Successors.Clear();
                    cfg.Blocks.Remove(bypassSplit);
                }
                MetadataInitGuardRemover.Excise(cfg, guard, init, merge, region);
                flagReads.UnionWith(predicate.Reads);
                initializedTypes.Add(predicate.Type);
                changed = true;
                roundChanged = true;
            }
        }
        if (!changed) return;
        DeadCodeEliminator.Run(method);
        definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var used = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0, WidthBits: 32, IsFloatingPoint: false } memory] }
                && memory.Addend == completedOffset && ExactTypePostSsa(owner) is { } type
                && initializedTypes.Any(t => NativeMethodInfoDispatchRecovery.SameType(t, type)))
                flagReads.Add(instruction);
        foreach (var read in flagReads)
            if (read.Destination is LocalVariable destination && !used.Contains(destination))
            { read.OpCode = OpCode.Nop; read.SetOperands(); }
        DeadCodeEliminator.Run(method);
        method.DominatorInfo = new DominatorInfo(cfg);

        bool TryParseBypassSplit(Block split, List<(LocalVariable Dst, IOperand Src, Instruction Ins)> moves)
        {
            var written = new HashSet<LocalVariable>();
            foreach (var ins in split.Instructions)
            {
                if (ins.OpCode is OpCode.Nop or OpCode.Jump) continue;
                if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable dst, LocalVariable or Immediate or TypeAnalysisContext] }
                    && written.Add(dst)
                    && !(ins.Operands[1] is LocalVariable srcLoc && written.Contains(srcLoc)))
                {
                    moves.Add((dst, ins.Operands[1], ins));
                    continue;
                }
                moves.Clear();
                return false;
            }
            return true;
        }

        bool SameBypassValue(IOperand left, IOperand right)
        {
            if (MetadataValueProof.SameValue(left, right, definitions)) return true;
            if (left is TypeAnalysisContext lt && right is TypeAnalysisContext rt
                && NativeMethodInfoDispatchRecovery.SameType(lt, rt))
                return true;
            var leftType = left is TypeAnalysisContext lt2 ? lt2 : left is LocalVariable ll ? ExactTypePostSsa(ll) : null;
            var rightType = right is TypeAnalysisContext rt2 ? rt2 : right is LocalVariable rl ? ExactTypePostSsa(rl) : null;
            return leftType != null && rightType != null && NativeMethodInfoDispatchRecovery.SameType(leftType, rightType);
        }

        TypeAnalysisContext? ExactTypePostSsa(LocalVariable owner)
        {
            if (MetadataValueProof.ExactType(owner, definitions) is { } direct)
                return direct;
            TypeAnalysisContext? unified = null;
            var sawDef = false;
            foreach (var ins in cfg.Instructions)
            {
                if (!ReferenceEquals(ins.Destination, owner)) continue;
                sawDef = true;
                if (ins is not { OpCode: OpCode.Move, Operands: [_, var src] })
                    return null;
                TypeAnalysisContext? defType = src switch
                {
                    TypeAnalysisContext t => t,
                    LocalVariable srcLocal => MetadataValueProof.ExactType(srcLocal, definitions),
                    _ => null,
                };
                if (defType == null) return null;
                if (unified == null) unified = defType;
                else if (!NativeMethodInfoDispatchRecovery.SameType(unified, defType)) return null;
            }
            return sawDef ? unified : null;
        }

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
                    else if (!NativeMethodInfoDispatchRecovery.SameType(combined.Value.Type, part.Type) || combined.Value.IsZero != part.IsZero || combined.Value.Boolean != part.Boolean)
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
            return IntegerSliceRecovery.IsProvenZeroAtBlock(cfg, dominators, definitions, zeroCand, atBlock, requiredWidthBits: 32);
        }

        (TypeAnalysisContext Type, HashSet<Instruction> Reads)? Flag(IOperand operand)
        {
            var reads = new HashSet<Instruction>();
            var seen = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] }) { reads.Add(definition); operand = source; }
            if (operand is not MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0, WidthBits: 32, IsFloatingPoint: false } memory
                || memory.Addend != completedOffset || ExactTypePostSsa(owner) is not { } type) return null;
            // Only the actual status load is removable; its address/type copies
            // are left to normal dataflow cleanup and may have other users.
            reads.RemoveWhere(i => i.Operands[1] is not MemoryOperand);
            return (type, reads);
        }
    }

    private static bool TryMatchTailReturn(Block init, Block merge, TypeAnalysisContext expectedType,
        Dictionary<LocalVariable, Instruction> definitions, out Instruction? constructor)
    {
        constructor = null;
        var initAfterCtor = new List<Instruction>();
        foreach (var instruction in init.Instructions.Take(init.Instructions.Count - 1))
        {
            if (instruction.OpCode == OpCode.Nop) continue;
            if (instruction is { OpCode: OpCode.RunClassConstructor, Operands: [TypeAnalysisContext type] }
                && NativeMethodInfoDispatchRecovery.SameType(type, expectedType) && constructor == null)
            {
                constructor = instruction;
                continue;
            }
            if (constructor == null)
            {
                if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] })
                    return false;
                continue;
            }
            initAfterCtor.Add(instruction);
        }
        if (constructor == null) return false;

        var mergeBeforeRet = merge.Instructions.Take(merge.Instructions.Count - 1).Where(i => i.OpCode != OpCode.Nop).ToList();

        // Fast path: merge has no body instructions and returns same value directly.
        if (mergeBeforeRet.Count == 0
            && initAfterCtor.All(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] })
            && SameReturnValue(init.Instructions[^1], merge.Instructions[^1], definitions))
            return true;

        // Generalized lockstep tail comparison under alpha-renaming: both `init` (after RunClassConstructor)
        // and `merge` execute identical static field reads / pure moves / slices and return the same value.
        var initBody = initAfterCtor.Where(i => !IsPureLocalCopy(i)).ToList();
        var mergeBody = mergeBeforeRet.Where(i => !IsPureLocalCopy(i)).ToList();
        if (initBody.Count != mergeBody.Count) return false;

        var localMap = new Dictionary<LocalVariable, LocalVariable>();
        for (var i = 0; i < initBody.Count; i++)
        {
            var a = initBody[i];
            var b = mergeBody[i];
            if (a.OpCode != b.OpCode || a.Operands.Count != b.Operands.Count) return false;
            if (a is { OpCode: OpCode.Move, Operands: [LocalVariable dstA, FieldReference fA] }
                && b is { OpCode: OpCode.Move, Operands: [LocalVariable dstB, FieldReference fB] }
                && fA.Field.IsStatic && fB.Field.IsStatic
                && ReferenceEquals(fA.Field, fB.Field) && fA.Offset == fB.Offset)
            {
                localMap[dstA] = dstB;
                continue;
            }
            if (a is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable dstEA, var srcEA, Immediate wA, Immediate oA, Immediate sA] }
                && b is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable dstEB, var srcEB, Immediate wB, Immediate oB, Immediate sB] }
                && wA.Value == wB.Value && oA.Value == oB.Value && sA.Value == sB.Value
                && EquivalentUnderMap(srcEA, srcEB, localMap, definitions))
            {
                localMap[dstEA] = dstEB;
                continue;
            }
            if (a is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable dstIA, var prevA, var insA, Immediate iwA, Immediate ioA] }
                && b is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable dstIB, var prevB, var insB, Immediate iwB, Immediate ioB] }
                && iwA.Value == iwB.Value && ioA.Value == ioB.Value
                && EquivalentUnderMap(insA, insB, localMap, definitions)
                && (iwA.Value is 32 or 64 && ioA.Value == 0 || EquivalentUnderMap(prevA, prevB, localMap, definitions)))
            {
                localMap[dstIA] = dstIB;
                continue;
            }
            return false;
        }

        var retA = init.Instructions[^1];
        var retB = merge.Instructions[^1];
        if (retA.Operands.Count != retB.Operands.Count) return false;
        return retA.Operands.Count == 0
            || (retA.Operands.Count == 1 && EquivalentUnderMap(retA.Operands[0], retB.Operands[0], localMap, definitions));

        static bool IsPureLocalCopy(Instruction ins) =>
            ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext] };

        static bool EquivalentUnderMap(IOperand opA, IOperand opB, Dictionary<LocalVariable, LocalVariable> map, Dictionary<LocalVariable, Instruction> defs)
        {
            var oa = MetadataValueProof.Origin(opA, defs);
            var ob = MetadataValueProof.Origin(opB, defs);
            if (oa is LocalVariable la && map.TryGetValue(la, out var mapped) && ReferenceEquals(mapped, ob))
                return true;
            return MetadataValueProof.SameValue(oa, ob, defs);
        }
    }

    private static bool TryMatchFlagReload(Instruction instruction, Dictionary<LocalVariable, FieldAnalysisContext> hoistedFlags,
        out LocalVariable dest, out FieldAnalysisContext flagField)
    {
        dest = null!;
        flagField = null!;
        if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable d, FieldReference { Field: { IsStatic: true } f }] }
            && f.DeclaringType.DeclaringAssembly.Name == MetadataInitializationFlagRecovery.AssemblyName)
        {
            dest = d;
            flagField = f;
            return true;
        }
        if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable d2, LocalVariable src] }
            && hoistedFlags.TryGetValue(src, out var f2))
        {
            dest = d2;
            flagField = f2;
            return true;
        }
        if (instruction is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable d3, LocalVariable src3, Immediate { Value: 8 or 32 or 64 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }
            && hoistedFlags.TryGetValue(src3, out var f3))
        {
            dest = d3;
            flagField = f3;
            return true;
        }
        if (instruction is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable d4, _, LocalVariable src4, Immediate { Value: 8 or 32 or 64 }, Immediate { Value: 0 }] }
            && hoistedFlags.TryGetValue(src4, out var f4))
        {
            dest = d4;
            flagField = f4;
            return true;
        }
        return false;
    }

    private static bool TracesOnlyToFlagOrOne(IOperand operand, FieldAnalysisContext expectedFlag,
        Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> visited)
    {
        if (operand is Immediate { Value: 1 }) return true;
        if (operand is FieldReference { Field: { IsStatic: true } fr } && ReferenceEquals(fr, expectedFlag)) return true;
        if (operand is not LocalVariable local) return false;
        if (!visited.Add(local)) return true;
        if (!definitions.TryGetValue(local, out var def)) return false;
        return def switch
        {
            { OpCode: OpCode.Move, Operands: [_, var src] } => TracesOnlyToFlagOrOne(src, expectedFlag, definitions, visited),
            { OpCode: OpCode.IntegerExtract, Operands: [_, var src, Immediate { Value: 8 or 32 or 64 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }
                => TracesOnlyToFlagOrOne(src, expectedFlag, definitions, visited),
            { OpCode: OpCode.IntegerInsert, Operands: [_, _, var src, Immediate { Value: 8 or 32 or 64 }, Immediate { Value: 0 }] }
                => TracesOnlyToFlagOrOne(src, expectedFlag, definitions, visited),
            { OpCode: OpCode.Phi, Operands.Count: > 1 }
                => def.Operands.Skip(1).All(inc => TracesOnlyToFlagOrOne(inc, expectedFlag, definitions, new HashSet<LocalVariable>(visited))),
            _ => false,
        };
    }

    private static bool SameReturnValue(Instruction left, Instruction right, Dictionary<LocalVariable, Instruction> definitions) =>
        left.Operands.Count == right.Operands.Count
        && (left.Operands.Count == 0
            || left.Operands.Count == 1 && MetadataValueProof.SameValue(left.Operands[0], right.Operands[0], definitions));

    private static bool KeepsValues(ISILControlFlowGraph cfg, Block bypassPred, Block merge, HashSet<Block> region,
        Dictionary<LocalVariable, Instruction> definitions,
        Dictionary<LocalVariable, FieldAnalysisContext> hoistedFlagFields,
        HashSet<LocalVariable> sharedBypassLocals,
        List<(Instruction Phi, int BypassOpIdx, IOperand HoistedLocal)> flagPhiRewrites)
    {
        var bypass = merge.Predecessors.IndexOf(bypassPred);
        if (bypass < 0) return false;
        foreach (var phi in merge.Instructions.Where(i => i.OpCode == OpCode.Phi))
        {
            for (var index = 0; index < merge.Predecessors.Count; index++)
            {
                if (!region.Contains(merge.Predecessors[index])) continue;
                if (phi.Operands.Count <= index + 1 || phi.Operands.Count <= bypass + 1) return false;
                var initOp = phi.Operands[index + 1];
                var bypassOp = phi.Operands[bypass + 1];
                if (MetadataValueProof.SameValue(initOp, bypassOp, definitions)) continue;
                if (initOp is LocalVariable initLoc && hoistedFlagFields.TryGetValue(initLoc, out var flagField)
                    && TracesOnlyToFlagOrOne(bypassOp, flagField, definitions, new HashSet<LocalVariable>()))
                {
                    flagPhiRewrites.Add((phi, bypass + 1, initLoc));
                    continue;
                }
                return false;
            }
        }
        var outputs = new HashSet<LocalVariable>(region.SelectMany(b => b.Instructions).Select(i => i.Destination).OfType<LocalVariable>());
        foreach (var hoisted in hoistedFlagFields.Keys) outputs.Remove(hoisted);
        foreach (var shared in sharedBypassLocals) outputs.Remove(shared);
        return cfg.Blocks.Where(b => !region.Contains(b)).SelectMany(b => b.Instructions)
            .Where(i => !(i.OpCode == OpCode.Phi && merge.Instructions.Contains(i)))
            .All(i => !DeadCodeEliminator.UsedLocals(i).Any(outputs.Contains));
    }
}
