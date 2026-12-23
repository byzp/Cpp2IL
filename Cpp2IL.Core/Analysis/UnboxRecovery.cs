using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recovers IL2CPP's inlined value-type unboxing check:
//   checkBlock:
//     targetElem = [typeof(V) + 0x40]
//     objElem    = [obj->klass + 0x40]
//     if (objElem != targetElem) goto throwBlock (Call RaiseInvalidCast(obj, typeof(V)))
//   okBlock:
//     val = [obj + 0x10] (width matching V's scalar/unboxed size)
// Replaces the check + throw block + [obj+0x10] load with `OpCode.UnboxAny val, V, obj`
// (CIL `unbox.any V`) when `V` is a closed, non-nullable scalar value type whose boxed
// representation has exact element_class equality (and `obj != null` is already proven
// or preserves NullReferenceException via `unbox.any V` which throws NRE on null!).
internal static class UnboxRecovery
{
    private const long ElementClassOffset64 = 0x40;
    private const long BoxedPayloadOffset64 = 0x10;

    internal static bool Run(MethodAnalysisContext method, Func<ulong, bool>? isInvalidCastRaiser = null)
    {
        if (method.AppContext.Binary.is32Bit || method.AppContext.MetadataVersion is < 27 or > 31.1f)
            return false;

        var cfg = method.ControlFlowGraph!;
        var checkRaiser = isInvalidCastRaiser ?? (va => X86ExceptionHelpers.IsInvalidCastRaiser(method.AppContext, va));
        if (!cfg.Instructions.Any(i => i.IsCall && i.Operands.Count >= 3 && i.Operands[0] is Immediate target
                && checkRaiser(target.UnsignedValue)))
            return false;

        var changed = false;
        while (TryRecoverOne(method, cfg, checkRaiser))
            changed = true;

        if (changed)
        {
            DeadCodeEliminator.Run(method);
            cfg.RemoveUnreachableBlocks();
            method.DominatorInfo = new DominatorInfo(cfg);
        }
        return changed;
    }

    private static bool TryRecoverOne(MethodAnalysisContext method, ISILControlFlowGraph cfg, Func<ulong, bool> isInvalidCastRaiser)
    {
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);

        foreach (var checkBlock in cfg.Blocks.ToList())
        {
            if (checkBlock.Successors.Count != 2
                || checkBlock.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } checkJump)
                continue;

            if (ElementClassPredicate(checkJump.Operands[1], definitions, new HashSet<LocalVariable>()) is not { } pred)
                continue;

            var valueType = pred.TargetType;
            // Restrict to closed, non-Nullable scalar/small-struct value types (1/2/4/8B primitives, enums,
            // and proved scalar/AutoLayout structs) where [obj+0x10] is a single exact-width load and
            // `unbox.any V` matches IL2CPP's element_class check + NullReferenceException on null!
            if (!IsSupportedScalarValueType(valueType)) continue;
            var expectedWidthBitsOpt = NativeScalarValueLayout.Width(valueType) is { } scalarB
                ? scalarB * 8
                : NativeScalarValueLayout.AbiRegisterWidth(valueType);
            if (expectedWidthBitsOpt is not (8 or 16 or 32 or 64)) continue;
            var expectedWidthBits = expectedWidthBitsOpt.Value;

            var obj = pred.Object;
            var target = JumpTarget(cfg, checkJump);
            if (target == null || !checkBlock.Successors.Contains(target)) continue;
            var other = checkBlock.Successors.Single(s => s != target);
            var throwBlock = pred.IsEqual ? other : target;
            var okBlock = pred.IsEqual ? target : other;

            if (okBlock == checkBlock || okBlock == cfg.ExitBlock || okBlock.Predecessors is not [var okPred] || okPred != checkBlock)
                continue;

            if (!IsMatchingThrowBlock(throwBlock, obj, valueType, definitions, isInvalidCastRaiser))
                continue;

            // Find the payload load `[obj + 0x10]` in `okBlock` first (direct fast path), OR across blocks
            // dominated by `okBlock` (when MSVC scheduled e.g. a field load + null-check guard between the
            // element_class check and the payload load).
            if (TryFindPayloadLoadInBlock(okBlock, obj, expectedWidthBits, definitions, out var payloadLoad, out var payloadAddrAdd))
            {
                if (payloadLoad!.Destination is not LocalVariable unboxedDest) continue;
                payloadLoad.OpCode = OpCode.UnboxAny;
                payloadLoad.SetOperands(unboxedDest, valueType, obj);
                unboxedDest.Type = valueType;
                if (payloadAddrAdd != null && payloadAddrAdd.Destination is LocalVariable addrLocal
                    && !cfg.Instructions.Any(i => !ReferenceEquals(i, payloadAddrAdd) && DeadCodeEliminator.UsedLocals(i).Contains(addrLocal)))
                {
                    payloadAddrAdd.OpCode = OpCode.Nop;
                    payloadAddrAdd.SetOperands();
                }
            }
            else
            {
                // Search blocks strictly dominated by `okBlock` for matching `[obj + 0x10]` payload loads,
                // ensuring `obj` is never written through or escaped to a call before any such load.
                var dominators = new DominatorInfo(cfg);
                var dominatedLoads = new List<(Instruction Load, Instruction? AddrAdd)>();
                var objMutatedOrEscaped = false;
                foreach (var domBlock in cfg.Blocks)
                {
                    if (!dominators.Dominates(okBlock, domBlock)) continue;
                    foreach (var ins in domBlock.Instructions)
                    {
                        if (TryMatchPayloadLoad(ins, obj, expectedWidthBits, definitions, out var addrAdd))
                        {
                            dominatedLoads.Add((ins, addrAdd));
                            continue;
                        }
                        if (ins.Destination is MemoryOperand { Base: LocalVariable wb } && MetadataValueProof.SameValue(wb, obj, definitions))
                        { objMutatedOrEscaped = true; break; }
                        if (ins.IsCall && ins.Operands.Any(o => o is LocalVariable lv && MetadataValueProof.SameValue(lv, obj, definitions)))
                        { objMutatedOrEscaped = true; break; }
                    }
                    if (objMutatedOrEscaped) break;
                }
                if (objMutatedOrEscaped || dominatedLoads.Count == 0) continue;

                // Place `UnboxAny unboxedTmp, valueType, obj` at the start of `okBlock` (preserving exact
                // exception ordering: InvalidCastException fires before any intervening null check!).
                var unboxedTmp = new LocalVariable("unboxed_" + okBlock.ID,
                    new Register(null, "UNBOX_TMP_" + okBlock.ID), valueType);
                method.Locals.Add(unboxedTmp);
                var insertPos = 0;
                while (insertPos < okBlock.Instructions.Count && okBlock.Instructions[insertPos].OpCode == OpCode.Phi)
                    insertPos++;
                okBlock.Instructions.Insert(insertPos, new Instruction(checkJump.Index, OpCode.UnboxAny, unboxedTmp, valueType, obj));

                foreach (var (domLoad, addrAdd) in dominatedLoads)
                {
                    if (domLoad.Destination is not LocalVariable loadDest) continue;
                    if (domLoad.OpCode == OpCode.Move)
                    {
                        domLoad.SetOperand(1, unboxedTmp);
                        if (loadDest.Type == null) loadDest.Type = valueType;
                    }
                    else if (domLoad.OpCode == OpCode.IntegerInsert)
                    {
                        domLoad.SetOperand(2, unboxedTmp);
                    }
                    else if (domLoad.OpCode == OpCode.IntegerExtract)
                    {
                        domLoad.SetOperand(1, unboxedTmp);
                    }
                    if (addrAdd != null && addrAdd.Destination is LocalVariable addrLocal
                        && !cfg.Instructions.Any(i => !ReferenceEquals(i, addrAdd) && DeadCodeEliminator.UsedLocals(i).Contains(addrLocal)))
                    {
                        addrAdd.OpCode = OpCode.Nop;
                        addrAdd.SetOperands();
                    }
                }
            }

            // 2. Replace `checkBlock`'s conditional jump to `throwBlock` with unconditional `Jump okBlock`.
            checkBlock.Instructions.RemoveAt(checkBlock.Instructions.Count - 1);
            checkBlock.Instructions.Add(new Instruction(checkJump.Index, OpCode.Jump, okBlock));

            checkBlock.Successors.Remove(throwBlock);
            throwBlock.Predecessors.Remove(checkBlock);
            if (throwBlock.Predecessors.Count == 0)
            {
                foreach (var s in throwBlock.Successors) s.Predecessors.Remove(throwBlock);
                cfg.Blocks.Remove(throwBlock);
            }
            checkBlock.CalculateBlockType();

            // 3. Clean up dead `[typeof(V)+0x40]`, `[klass+0x40]`, and `[obj+0]` metadata reads.
            DeadCodeEliminator.Run(method);
            var usedAfter = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
            foreach (var readIns in new[] { pred.TargetElemLoad, pred.ObjElemLoad, pred.KlassLoad })
            {
                if (readIns != null && readIns.Destination is LocalVariable dst && !usedAfter.Contains(dst))
                {
                    readIns.OpCode = OpCode.Nop;
                    readIns.SetOperands();
                }
            }
            DeadCodeEliminator.Run(method);
            usedAfter = new HashSet<LocalVariable>(cfg.Instructions.SelectMany(DeadCodeEliminator.UsedLocals));
            if (pred.KlassLoad != null && pred.KlassLoad.Destination is LocalVariable kDst && !usedAfter.Contains(kDst))
            {
                pred.KlassLoad.OpCode = OpCode.Nop;
                pred.KlassLoad.SetOperands();
                DeadCodeEliminator.Run(method);
            }
            return true;
        }
        return false;
    }

    private static bool TryFindPayloadLoadInBlock(Block block, LocalVariable obj, int expectedWidthBits,
        Dictionary<LocalVariable, Instruction> definitions, out Instruction? payloadLoad, out Instruction? payloadAddrAdd)
    {
        payloadLoad = null;
        payloadAddrAdd = null;
        foreach (var ins in block.Instructions)
        {
            if (TryMatchPayloadLoad(ins, obj, expectedWidthBits, definitions, out payloadAddrAdd))
            {
                payloadLoad = ins;
                return true;
            }
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump)
                break;
        }
        return false;
    }

    private static bool TryMatchPayloadLoad(Instruction ins, LocalVariable obj, int expectedWidthBits,
        Dictionary<LocalVariable, Instruction> definitions, out Instruction? payloadAddrAdd)
    {
        payloadAddrAdd = null;
        MemoryOperand? loadMem = null;
        if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable,
                Index: null, Scale: 0, IsLocalStorage: false } moveMem] }
            && moveMem.WidthBits == expectedWidthBits)
        {
            loadMem = moveMem;
        }
        else if (expectedWidthBits == 32
            && ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable, _, MemoryOperand { Base: LocalVariable,
                Index: null, Scale: 0, IsLocalStorage: false } insMem, Immediate { Value: 32 }, Immediate { Value: 0 }] }
            && insMem.WidthBits == 32)
        {
            loadMem = insMem;
        }
        else if (expectedWidthBits is 8 or 16
            && ins is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable,
                Index: null, Scale: 0, IsLocalStorage: false } extMem, Immediate extW, Immediate { Value: 0 }, Immediate] }
            && extW.Value == expectedWidthBits && extMem.WidthBits == expectedWidthBits)
        {
            loadMem = extMem;
        }

        if (loadMem is { Base: LocalVariable baseLocal } foundMem)
        {
            if (foundMem.Addend == BoxedPayloadOffset64 && MetadataValueProof.SameValue(baseLocal, obj, definitions))
                return true;
            if (foundMem.Addend == 0 && definitions.TryGetValue(baseLocal, out var addDef)
                && addDef is { OpCode: OpCode.Add, Operands: [_, var addBase, Immediate { Value: BoxedPayloadOffset64 }] }
                && MetadataValueProof.SameValue(addBase, obj, definitions))
            {
                payloadAddrAdd = addDef;
                return true;
            }
        }
        return false;
    }

    private sealed record ElemPred(LocalVariable Object, TypeAnalysisContext TargetType, bool IsEqual,
        Instruction? KlassLoad, Instruction? ObjElemLoad, Instruction? TargetElemLoad);

    private static ElemPred? ElementClassPredicate(IOperand operand, Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return ElementClassPredicate(src, definitions, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && ElementClassPredicate(inner, definitions, seen) is { } inv)
            return inv with { IsEqual = !inv.IsEqual };

        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var lhs, var rhs, Immediate { Value: 64 }, Immediate { Value: (int)IntegerFlag.Zero }] }
            || def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var lhs2, var rhs2] })
        {
            var isEq = def.OpCode != OpCode.CheckNotEqual;
            var left = def.OpCode == OpCode.IntegerCompareFlag ? def.Operands[1] : def.Operands[1];
            var right = def.OpCode == OpCode.IntegerCompareFlag ? def.Operands[2] : def.Operands[2];

            if (IsObjElemRead(left, definitions) is { } o1 && IsTargetElemRead(right, definitions) is { } t1)
                return new ElemPred(o1.Object, t1.TargetType, isEq, o1.KlassLoad, o1.ElemLoad, t1.ElemLoad);
            if (IsObjElemRead(right, definitions) is { } o2 && IsTargetElemRead(left, definitions) is { } t2)
                return new ElemPred(o2.Object, t2.TargetType, isEq, o2.KlassLoad, o2.ElemLoad, t2.ElemLoad);
        }
        return null;
    }

    private static (LocalVariable Object, Instruction? KlassLoad, Instruction? ElemLoad)? IsObjElemRead(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        Instruction? elemLoad = null;
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (src is MemoryOperand) elemLoad = def;
            operand = src;
        }
        if (operand is not MemoryOperand { Base: LocalVariable klassLocal, Index: null, Scale: 0, Addend: ElementClassOffset64,
                WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false })
            return null;

        Instruction? klassLoad = null;
        IOperand cur = klassLocal;
        var seenK = new HashSet<LocalVariable>();
        while (cur is LocalVariable kl && seenK.Add(kl) && definitions.TryGetValue(kl, out var kDef)
            && kDef is { OpCode: OpCode.Move, Operands: [_, var kSrc] })
        {
            if (kSrc is MemoryOperand) klassLoad = kDef;
            cur = kSrc;
        }
        if (cur is MemoryOperand { Base: LocalVariable obj, Index: null, Scale: 0, Addend: 0, WidthBits: 64,
                IsFloatingPoint: false, SignExtend: false, ClearUpper32: false, IsLocalStorage: false })
            return (obj, klassLoad, elemLoad);
        return null;
    }

    private static (TypeAnalysisContext TargetType, Instruction? ElemLoad)? IsTargetElemRead(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        Instruction? elemLoad = null;
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (src is MemoryOperand) elemLoad = def;
            operand = src;
        }
        if (operand is not MemoryOperand { Base: LocalVariable targetKlass, Index: null, Scale: 0, Addend: ElementClassOffset64,
                WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false })
            return null;
        if (MetadataValueProof.ExactType(targetKlass, definitions) is not { } targetType) return null;
        return (targetType, elemLoad);
    }

    private static bool IsMatchingThrowBlock(Block block, LocalVariable obj,
        TypeAnalysisContext targetType, Dictionary<LocalVariable, Instruction> definitions, Func<ulong, bool> isInvalidCastRaiser)
    {
        Instruction? raiseCall = null;
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Interrupt or OpCode.Return) continue;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or TypeAnalysisContext or RuntimeClassTypeAnalysisContext] })
                continue;
            if (raiseCall == null && ins.IsCall && ins.Operands.Count >= 3 && ins.Operands[0] is Immediate target
                && isInvalidCastRaiser(target.UnsignedValue))
            {
                var firstArg = ins.OpCode == OpCode.Call ? 2 : 1;
                if (ins.Operands.Count <= firstArg + 1) return false;
                if (ins.NativeArgumentRegisters is { } regs && (regs.Count < 2 || regs[0] != "rcx" || regs[1] != "rdx"))
                    return false;
                if (!MetadataValueProof.SameValue(ins.Operands[firstArg], obj, definitions)) return false;
                var resolvedArgType = MetadataValueProof.ExactType(ins.Operands[firstArg + 1], definitions);
                if (resolvedArgType == null || !ReferenceEquals(resolvedArgType, targetType)) return false;
                raiseCall = ins;
                continue;
            }
            return false;
        }
        return raiseCall != null;
    }

    private static bool IsSupportedScalarValueType(TypeAnalysisContext type) =>
        type.IsValueType
        && MetadataValueProof.IsClosedClassToken(type)
        && KeyFunctionRecovery.IsInstTarget(type)
        && !(type is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" });

    private static Block? JumpTarget(ISILControlFlowGraph cfg, Instruction jump) => jump.Operands[0] switch
    {
        Block b => b,
        Instruction ins => cfg.FindBlockByInstruction(ins),
        _ => null,
    };
}
