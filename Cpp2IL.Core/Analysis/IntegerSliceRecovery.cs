using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Finds the actual producer of the bits consumed by an integer extraction, while still in SSA.</summary>
public static class IntegerSliceRecovery
{
    public static bool Run(ISILControlFlowGraph cfg) => Run(cfg, null);

    public static bool Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method);

    private static bool Run(ISILControlFlowGraph cfg, MethodAnalysisContext? method)
    {
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        var blocks = new Dictionary<Instruction, Block>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                blocks[instruction] = block;

        var projections = new Dictionary<(LocalVariable, long, long, long), LocalVariable>();
        var names = method == null ? new HashSet<string>() : new HashSet<string>(method.Locals.Select(local => local.Register.Name));
        var count = 0;

        LocalVariable NewLocal()
        {
            string name;
            do name = "TEMP_INTEGER_SLICE_" + ++count; while (!names.Add(name));
            var local = new LocalVariable("sliceBits" + count, new Register(null, name, 1), method!.AppContext.SystemTypes.SystemInt64Type);
            method.Locals.Add(local);
            return local;
        }

        var changed = false;
        if (method != null)
        {
            var partialWrites = new Dictionary<LocalVariable, bool>();
            foreach (var block in cfg.Blocks)
            {
                var flagInputs = new Dictionary<(LocalVariable, long), LocalVariable>();
                foreach (var flag in block.Instructions.ToArray())
                {
                    if (flag is not { OpCode: OpCode.IntegerTestFlag or OpCode.IntegerCompareFlag,
                            Operands: [_, _, _, Immediate { Value: 8 or 16 or 32 } width, _] })
                        continue;
                    for (var index = 1; index <= 2; index++)
                    {
                        if (flag.Operands[index] is not LocalVariable input || !HasPartialWrite(input)) continue;
                        var key = (input, width.Value);
                        if (!flagInputs.TryGetValue(key, out var projected))
                        {
                            projected = NewLocal();
                            var extract = new Instruction(flag.Index, OpCode.IntegerExtract, projected, input,
                                new Immediate(width.Value), new Immediate(0), new Immediate(0));
                            block.Instructions.Insert(block.Instructions.IndexOf(flag), extract);
                            definitions[projected] = extract;
                            blocks[extract] = block;
                            flagInputs[key] = projected;
                        }
                        flag.SetOperand(index, projected);
                        changed = true;
                    }
                }
            }

            bool HasPartialWrite(LocalVariable input)
            {
                if (partialWrites.TryGetValue(input, out var found)) return found;
                var visited = new HashSet<LocalVariable>();
                var pending = new Stack<LocalVariable>();
                pending.Push(input);
                while (pending.Count > 0)
                {
                    var local = pending.Pop();
                    if (!visited.Add(local) || !definitions.TryGetValue(local, out var definition)) continue;
                    if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 8 or 16 }, _] })
                        return partialWrites[input] = true;
                    // Follow SSA copies and all incoming paths, including loops.
                    // Arithmetic still needs every original input bit it reads.
                    if (definition?.OpCode is OpCode.Move or OpCode.Phi)
                        foreach (var source in definition.Operands.Skip(1).OfType<LocalVariable>()) pending.Push(source);
                }
                return partialWrites[input] = false;
            }
        }
        DominatorInfo? dominators = null;
        Dictionary<LocalVariable, Instruction>? singleDefs = null;

        foreach (var instruction in cfg.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.IntegerExtract, Operands: [_, var source, Immediate width, Immediate offset, Immediate sign] }
                || width.Value is not (8 or 16 or 32 or 64) || offset.Value < 0 || sign.Value is not (0 or 1))
                continue;
            // Extracting any bit range within 0..128 of a 128-bit zero vector is identically 0.
            if (source is VectorZeroLiteral && offset.Value + width.Value <= 128)
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(instruction.Operands[0], new Immediate(0));
                changed = true;
                continue;
            }
            // Fold `Move v, [base + disp]` (128-bit load) followed by `IntegerExtract dst, v, width, offset, sign`
            // (where offset % 8 == 0 and offset + width <= 128) directly into a single narrow memory load
            // `[base + disp + offset/8]` when in the same block with no intervening calls or stores.
            // Keep `wideDef` if `v` still has other uses (e.g. a stack spill); otherwise NOP `wideDef`.
            if (offset.Value % 8 == 0 && offset.Value + width.Value <= 128 && source is LocalVariable srcWide
                && definitions.TryGetValue(srcWide, out var wideDef) && wideDef != null
                && wideDef is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { WidthBits: 128, IsLocalStorage: false } wideMem] }
                && blocks.TryGetValue(wideDef, out var defBlk) && blocks.TryGetValue(instruction, out var useBlk) && defBlk == useBlk)
            {
                var defIdx = defBlk.Instructions.IndexOf(wideDef);
                var useIdx = defBlk.Instructions.IndexOf(instruction);
                if (defIdx >= 0 && useIdx > defIdx && !HasInterveningStoreOrCall(defBlk, defIdx, useIdx))
                {
                    var narrowMem = wideMem;
                    narrowMem.Addend = checked(wideMem.Addend + offset.Value / 8);
                    narrowMem.WidthBits = (int)width.Value;
                    narrowMem.IsFloatingPoint = false;
                    narrowMem.SignExtend = sign.Value != 0;
                    narrowMem.ClearUpper32 = width.Value == 32 && sign.Value == 0;
                    narrowMem.RequiredAlignment = 0;

                    var hasOtherUses = cfg.Instructions.Any(other => !ReferenceEquals(other, instruction) && DeadCodeEliminator.UsedLocals(other).Contains(srcWide));
                    if (!hasOtherUses)
                    {
                        wideDef.OpCode = OpCode.Nop;
                        wideDef.SetOperands();
                    }
                    instruction.OpCode = OpCode.Move;
                    instruction.SetOperands(instruction.Operands[0], narrowMem);
                    if (instruction.Operands[0] is LocalVariable destLocal && destLocal.Type?.FullName == "System.Int64")
                        destLocal.Type = null;
                    changed = true;
                    continue;
                }
            }
            // Recover 64-bit extraction of a managed GC reference field from a value-type local
            // (e.g. `psrldq xmm0, 8; movq rdx, xmm0` extracting KeyValuePair<int, Ref>.value).
            if (width.Value == 64 && offset.Value % 8 == 0 && sign.Value == 0
                && source is LocalVariable srcStruct
                && srcStruct.Type is { IsValueType: true, IsEnumType: false } structType
                && TryFindExactReferenceField(structType, offset.Value / 8, out var refField))
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(instruction.Operands[0], new FieldReference(refField, srcStruct, (int)(offset.Value / 8)));
                if (instruction.Operands[0] is LocalVariable refDest)
                    refDest.Type = refField.FieldType;
                changed = true;
                continue;
            }
            if (offset.Value + width.Value > 64)
                continue;
            var (producer, bitOffset, exact) = Resolve(source, width.Value, offset.Value, sign.Value);
            if (exact)
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(instruction.Operands[0], producer);
                changed = true;
            }
            else if (!ReferenceEquals(producer, source) || bitOffset != offset.Value)
            {
                instruction.SetOperand(1, producer);
                instruction.SetOperand(3, new Immediate(bitOffset));
                changed = true;
            }
            else if (source is LocalVariable srcLocal && blocks.TryGetValue(instruction, out var insBlock))
            {
                dominators ??= new DominatorInfo(cfg);
                singleDefs ??= MetadataValueProof.Definitions(cfg.Instructions);
                if (IsProvenZeroAtBlock(cfg, dominators, singleDefs, srcLocal, insBlock))
                {
                    instruction.OpCode = OpCode.Move;
                    instruction.SetOperands(instruction.Operands[0], new Immediate(0));
                    changed = true;
                }
            }
        }
        // Also replace proven-zero local operands of IntegerCompareFlag / IntegerTestFlag with Immediate(0)
        // (e.g. MSVC reusing known-null managed reference register `sil`/`al`/`eax` after `test reg, reg; jne`).
        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction is not { OpCode: OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag,
                    Operands: [_, _, _, Immediate { Value: 8 or 16 or 32 or 64 } flagWidth, _] })
                    continue;
                for (var oi = 1; oi <= 2; oi++)
                {
                    if (instruction.Operands[oi] is not LocalVariable flagLocal) continue;
                    dominators ??= new DominatorInfo(cfg);
                    singleDefs ??= MetadataValueProof.Definitions(cfg.Instructions);
                    if (IsProvenZeroAtBlock(cfg, dominators, singleDefs, flagLocal, block, (int)flagWidth.Value))
                    {
                        instruction.SetOperand(oi, new Immediate(0));
                        changed = true;
                    }
                }
            }
        }
        return changed;

        (IOperand Source, long Offset, bool Exact) Resolve(IOperand source, long width, long bitOffset, long sign)
        {
            var visited = new HashSet<LocalVariable>();
            while (source is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition))
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] }
                    && copied is LocalVariable or Immediate)
                {
                    source = copied;
                    continue;
                }
                if (definition is { OpCode: OpCode.IntegerInsert,
                    Operands: [_, var previous, var inserted, Immediate insertedWidth, Immediate insertedOffset] }
                    && insertedWidth.Value is 8 or 16 or 32 or 64 && insertedOffset.Value >= 0
                    && insertedWidth.Value + insertedOffset.Value <= 64)
                {
                    if (bitOffset >= insertedOffset.Value && bitOffset + width <= insertedOffset.Value + insertedWidth.Value
                        && inserted is LocalVariable or Immediate)
                    {
                        source = inserted;
                        bitOffset -= insertedOffset.Value;
                        continue;
                    }
                    // A full dword write clears bits 32..63. A smaller write
                    // leaves bits outside its written range in the old value.
                    if (insertedWidth.Value == 32 && insertedOffset.Value == 0 && bitOffset >= 32)
                    {
                        source = new Immediate(0);
                        bitOffset = 0;
                        break;
                    }
                    if (insertedWidth.Value < 32 && (bitOffset + width <= insertedOffset.Value
                        || bitOffset >= insertedOffset.Value + insertedWidth.Value) && previous is LocalVariable or Immediate)
                    {
                        source = previous;
                        continue;
                    }
                }
                if (definition is { OpCode: OpCode.IntegerExtract,
                    Operands: [_, var extracted, Immediate extractedWidth, Immediate extractedOffset, _] }
                    && bitOffset + width <= extractedWidth.Value && extracted is LocalVariable or Immediate)
                {
                    source = extracted;
                    bitOffset += extractedOffset.Value;
                    continue;
                }
                if (definition is { OpCode: OpCode.ShiftRightUnsigned,
                    Operands: [_, var shifted, Immediate shiftAmt] }
                    && shiftAmt.Value is 8 or 16 or 24 or 32 or 40 or 48 or 56
                    && bitOffset + width + shiftAmt.Value <= 64
                    && shifted is LocalVariable or Immediate)
                {
                    source = shifted;
                    bitOffset += shiftAmt.Value;
                    continue;
                }
                if (method != null && definition is { OpCode: OpCode.Phi } phi
                    && blocks.TryGetValue(phi, out var merge) && merge.Predecessors.Count > 0
                    && phi.Operands.Count == merge.Predecessors.Count + 1
                    && phi.Operands.Skip(1).All(input => input is LocalVariable or Immediate))
                {
                    var key = (local, width, bitOffset, sign);
                    if (projections.TryGetValue(key, out var existing))
                        return (existing, 0, true);

                    // Extract each incoming value on its own edge, leaving the
                    // original full-width phi intact for any other consumers.
                    // Publish the new phi first so loop-carried slices terminate.
                    var projected = NewLocal();
                    projections[key] = projected;
                    var projectedPhi = new Instruction(-1, OpCode.Phi, projected);
                    merge.Instructions.Insert(merge.Instructions.FindLastIndex(i => i.OpCode == OpCode.Phi) + 1, projectedPhi);
                    definitions[projected] = projectedPhi;
                    blocks[projectedPhi] = merge;
                    for (var index = 0; index < merge.Predecessors.Count; index++)
                    {
                        var (input, inputOffset, inputExact) = Resolve(phi.Operands[index + 1], width, bitOffset, sign);
                        if (!inputExact)
                        {
                            var edge = merge.Predecessors[index];
                            if (input is LocalVariable edgeLocal && inputOffset + width <= 64)
                            {
                                dominators ??= new DominatorInfo(cfg);
                                singleDefs ??= MetadataValueProof.Definitions(cfg.Instructions);
                                if (IsProvenZeroOnEdge(cfg, dominators, singleDefs, edgeLocal, edge, merge, (int)(inputOffset + width)))
                                {
                                    projectedPhi.AddOperands([new Immediate(0)]);
                                    continue;
                                }
                            }
                            var edgeResult = NewLocal();
                            var extract = new Instruction(-1, OpCode.IntegerExtract, edgeResult, input,
                                new Immediate(width), new Immediate(inputOffset), new Immediate(sign));
                            var position = edge.Instructions.Count;
                            if (position > 0 && !edge.Instructions[position - 1].IsFallThrough) position--;
                            edge.Instructions.Insert(position, extract);
                            definitions[edgeResult] = extract;
                            blocks[extract] = edge;
                            input = edgeResult;
                        }
                        projectedPhi.AddOperands([input]);
                    }
                    return (projected, 0, true);
                }
                break;
            }
            if (source is Immediate constant)
            {
                var bits = unchecked((ulong)constant.Value) >> (int)bitOffset;
                var value = width == 64 ? unchecked((long)bits) : sign != 0
                    ? unchecked((long)(bits << (64 - (int)width))) >> (64 - (int)width)
                    : unchecked((long)(bits & ((1UL << (int)width) - 1)));
                return (new Immediate(value), 0, true);
            }
            return (source, bitOffset, false);
        }
    }

    private static bool TryFindExactReferenceField(TypeAnalysisContext structType, long byteOffset, out FieldAnalysisContext field)
    {
        field = null!;
        if (structType is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)
                || !GenericInstanceFieldLayout.TryCollectFieldsInRange(git, byteOffset, byteOffset + 8, out var entries)
                || entries.Count != 1)
                return false;
            var (f, fOff, _) = entries[0];
            if (fOff == byteOffset && NativeReferenceValueCopies.IsReference(f.FieldType))
            {
                field = f;
                return true;
            }
            return false;
        }
        var matches = structType.Fields
            .Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0
                && f.Offset == byteOffset && NativeReferenceValueCopies.IsReference(f.FieldType))
            .ToArray();
        if (matches.Length == 1)
        {
            field = matches[0];
            return true;
        }
        return false;
    }

    private static bool HasInterveningStoreOrCall(Block block, int startExclusive, int endExclusive)
    {
        for (var i = startExclusive + 1; i < endExclusive; i++)
        {
            var ins = block.Instructions[i];
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.AtomicOr or OpCode.CompareExchange or OpCode.MemoryBarrier)
                return true;
            if (ins.OpCode == OpCode.Move && ins.Operands.Count > 0 && ins.Operands[0] is MemoryOperand or FieldReference or ArrayAccess)
                return true;
        }
        return false;
    }

    // Returns true iff `local` is proven zero (low `requiredWidthBits` bits) along the specific
    // directed edge `(edge -> merge)` — either established directly by `edge`'s conditional branch
    // or already proven throughout `edge`.
    internal static bool IsProvenZeroOnEdge(ISILControlFlowGraph cfg, DominatorInfo dominators,
        Dictionary<LocalVariable, Instruction> definitions, LocalVariable local, Block edge, Block merge, int requiredWidthBits = 64)
    {
        var canonical = MetadataValueProof.Origin(local, definitions) as LocalVariable ?? local;
        if (edge.Successors.Count == 2 && edge.Successors[0] != edge.Successors[1]
            && edge.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump, Operands: [var targetOp, var condOp] })
        {
            var target = targetOp switch
            {
                Block b => b,
                Instruction ins => cfg.FindBlockByInstruction(ins),
                _ => null,
            };
            if (target != null && edge.Successors.Contains(target)
                && ZeroBranchPredicate(condOp, definitions, requiredWidthBits, new HashSet<LocalVariable>()) is { } predInfo)
            {
                var testedCanon = MetadataValueProof.Origin(predInfo.Tested, definitions) as LocalVariable ?? predInfo.Tested;
                if (ReferenceEquals(testedCanon, canonical))
                {
                    var zeroEdgeTarget = predInfo.IsZeroWhenTrue ? target : edge.Successors.Single(s => s != target);
                    if (merge == zeroEdgeTarget) return true;
                }
            }
        }
        return IsProvenZeroAtBlock(cfg, dominators, definitions, local, edge, requiredWidthBits);
    }

    // Returns true iff a strictly dominating single-predecessor branch edge proves at least
    // `requiredWidthBits` low bits of `local` (an SSA single-definition local) are zero throughout `atBlock`.
    internal static bool IsProvenZeroAtBlock(ISILControlFlowGraph cfg, DominatorInfo dominators,
        Dictionary<LocalVariable, Instruction> definitions, LocalVariable local, Block atBlock, int requiredWidthBits = 64)
    {
        var canonical = MetadataValueProof.Origin(local, definitions) as LocalVariable ?? local;
        // Walk up the dominator tree from `atBlock` checking every single-predecessor edge `(pred -> cur)`.
        var visited = new HashSet<Block>();
        var cur = atBlock;
        while (cur != null && cur != cfg.EntryBlock && visited.Add(cur))
        {
            if (cur.Predecessors is [var pred] && pred.Successors.Count == 2
                && pred.Instructions.LastOrDefault() is { OpCode: OpCode.ConditionalJump, Operands: [var targetOp, var condOp] })
            {
                var target = targetOp switch
                {
                    Block b => b,
                    Instruction ins => cfg.FindBlockByInstruction(ins),
                    _ => null,
                };
                if (target != null && pred.Successors.Contains(target)
                    && ZeroBranchPredicate(condOp, definitions, requiredWidthBits, new HashSet<LocalVariable>()) is { } predInfo)
                {
                    var testedCanon = MetadataValueProof.Origin(predInfo.Tested, definitions) as LocalVariable ?? predInfo.Tested;
                    if (ReferenceEquals(testedCanon, canonical))
                    {
                        var zeroEdgeTarget = predInfo.IsZeroWhenTrue ? target : pred.Successors.Single(s => s != target);
                        if (cur == zeroEdgeTarget) return true;
                    }
                }
            }
            if (!dominators.ImmediateDominators.TryGetValue(cur, out var idom) || idom == cur) break;
            cur = idom;
        }
        return false;
    }

    private static (LocalVariable Tested, bool IsZeroWhenTrue)? ZeroBranchPredicate(IOperand operand,
        Dictionary<LocalVariable, Instruction> definitions, int requiredWidthBits, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ZeroBranchPredicate(src, definitions, requiredWidthBits, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ZeroBranchPredicate(inner, definitions, requiredWidthBits, seen) is { } inv)
            return (inv.Tested, !inv.IsZeroWhenTrue);
        if (def is { OpCode: OpCode.IntegerTestFlag, Operands: [_, LocalVariable left, LocalVariable right, Immediate width, Immediate { Value: (int)IntegerFlag.Zero }] }
            && width.Value is 8 or 16 or 32 or 64 && width.Value >= requiredWidthBits
            && ReferenceEquals(left, right))
            return (left, true);
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var a, var b, Immediate cmpWidth, Immediate { Value: (int)IntegerFlag.Zero }] }
            && cmpWidth.Value is 8 or 16 or 32 or 64 && cmpWidth.Value >= requiredWidthBits)
        {
            if (a is LocalVariable la && b is Immediate { Value: 0 }) return (la, true);
            if (b is LocalVariable lb && a is Immediate { Value: 0 }) return (lb, true);
        }
        if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var x, var y] })
        {
            var isZero = def.OpCode == OpCode.CheckEqual;
            if (x is LocalVariable lx && y is Immediate { Value: 0 }) return (lx, isZero);
            if (y is LocalVariable ly && x is Immediate { Value: 0 }) return (ly, isZero);
        }
        return null;
    }
}
