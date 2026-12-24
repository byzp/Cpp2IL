using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recovers direct struct-element field loads and stores off SZ arrays in SSA form:
//   [arr + 0x20 + index * elemSize + fieldOffset]  (e.g. `mov rdi, [rcx + rax*8]` where rax = (i + 2) * 2)
// into managed:
//   Move elemRef (ByRef<T>), AddressOf(ArrayAccess(arr, index))   -> CIL `ldelema T`
//   FieldReference(F, elemRef, fieldOffset)                        -> CIL `ldfld`/`stfld T::F`
// This runs inside LocalVariables.ResolveTypesAndFields so the loaded field immediately gets
// its exact managed type (e.g. System.String for VariableCanvasGroup.Name) rather than being
// mistyped as the containing struct.
internal static class StructArrayFieldRecovery
{
    private readonly record struct Affine(LocalVariable? Var, long Scale, long Offset);

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph;
        if (cfg == null) return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var elementsOffset = 4L * ptrSize;

        var definitions = new Dictionary<LocalVariable, Instruction>();
        var multiDefs = new HashSet<LocalVariable>();
        foreach (var ins in cfg.Instructions)
        {
            if (ins.Destination is not LocalVariable dst) continue;
            if (definitions.ContainsKey(dst))
                multiDefs.Add(dst);
            else
                definitions[dst] = ins;
        }
        foreach (var m in multiDefs) definitions.Remove(m);

        var changed = false;
        var counter = 0;

        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var ins = block.Instructions[i];
                int[] opIndices;
                if (ins.OpCode == OpCode.Move && ins.Operands.Count == 2)
                    opIndices = [0, 1];
                else if (ins is { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable, _, MemoryOperand, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                    opIndices = [2];
                else
                    continue;

                foreach (var opIdx in opIndices)
                {
                    if (ins.Operands[opIdx] is not MemoryOperand { IsLocalStorage: false, WidthBits: > 0 } mem)
                        continue;
                    if (!TryMatchArrayElementSlice(mem, definitions, ptrSize, out var arrayLocal, out var indexOp, out var elemType, out var fieldOffset))
                        continue;

                    var widthBytes = mem.WidthBits / 8;
                    var elemSize = TypeSizes.UnboxedSize(elemType, ptrSize);
                    if (fieldOffset < 0 || fieldOffset + widthBytes > elemSize) continue;

                    var field = FindExactStructField(elemType, fieldOffset, widthBytes, mem.IsFloatingPoint, ptrSize, store: opIdx == 0, mem);
                    if (field == null) continue;

                    // Rewrite: insert `Move elemRef (ByRef<T>), AddressOf(ArrayAccess(arr, index))` right before `ins`,
                    // and replace `mem` with `FieldReference(field, elemRef, (int)fieldOffset)`.
                    var elemRef = new LocalVariable("arrElemRef_" + ++counter,
                        new Register(null, "TEMP_ARR_ELEM_REF_" + block.ID + "_" + counter),
                        new ByRefTypeAnalysisContext(elemType));
                    method.Locals.Add(elemRef);

                    var addrIns = new Instruction(ins.Index, OpCode.Move, elemRef, new AddressOf(new ArrayAccess(arrayLocal, indexOp)));
                    block.Instructions.Insert(i, addrIns);
                    i++;

                    ins.SetOperand(opIdx, new FieldReference(field, elemRef, (int)fieldOffset));
                    if (opIdx == 1 && ins.OpCode == OpCode.Move && ins.Operands[0] is LocalVariable loadDst
                        && (loadDst.Type == null || NativeMethodInfoDispatchRecovery.SameType(loadDst.Type, elemType)))
                        loadDst.Type = field.FieldType;
                    changed = true;
                }
            }
        }

        return changed;
    }

    internal static bool TryMatchArrayElementSlice(
        MemoryOperand mem,
        Dictionary<LocalVariable, Instruction> definitions,
        int ptrSize,
        out LocalVariable arrayLocal,
        out IOperand indexOp,
        out TypeAnalysisContext elemType,
        out long fieldOffset)
    {
        arrayLocal = null!;
        indexOp = null!;
        elemType = null!;
        fieldOffset = 0;

        if (mem.IsLocalStorage || mem.WidthBits <= 0) return false;
        var elementsOffset = 4L * ptrSize;

        LocalVariable? arr = null;
        Affine total;

        if (mem.Base is LocalVariable { Type: SzArrayTypeAnalysisContext } baseArr)
        {
            arr = baseArr;
            if (mem.Index == null)
            {
                if (mem.Scale != 0) return false;
                total = new Affine(null, 0, mem.Addend);
            }
            else
            {
                if (mem.Index is not LocalVariable idxLocal || mem.Scale <= 0) return false;
                if (EvalAffine(idxLocal, definitions, 0) is not { } idxAffine) return false;
                total = new Affine(idxAffine.Var, checked(idxAffine.Scale * mem.Scale), checked(idxAffine.Offset * mem.Scale + mem.Addend));
            }
        }
        else if (mem.Index is LocalVariable { Type: SzArrayTypeAnalysisContext } idxArr && mem.Scale <= 1
            && mem.Base is LocalVariable offBase)
        {
            // Swapped SIB: [offsetReg + arrayReg + disp]
            arr = idxArr;
            if (EvalAffine(offBase, definitions, 0) is not { } baseAffine) return false;
            total = new Affine(baseAffine.Var, baseAffine.Scale, checked(baseAffine.Offset + mem.Addend));
        }
        else if (mem.Base is LocalVariable ptrBase && mem.Index == null && mem.Scale == 0
            && definitions.TryGetValue(ptrBase, out var ptrDef)
            && ptrDef is { OpCode: OpCode.Add, Operands: [_, var opA, var opB] })
        {
            // Pointer-addition base: `lea rcx, [arr + idx*elemSize]; movups xmm0, [rcx + 0x20 + fieldOff]`
            if (opA is LocalVariable { Type: SzArrayTypeAnalysisContext } aArr)
            {
                arr = aArr;
                var off = EvalOperand(opB, definitions, 0);
                if (off == null) return false;
                total = new Affine(off.Value.Var, off.Value.Scale, checked(off.Value.Offset + mem.Addend));
            }
            else if (opB is LocalVariable { Type: SzArrayTypeAnalysisContext } bArr)
            {
                arr = bArr;
                var off = EvalOperand(opA, definitions, 0);
                if (off == null) return false;
                total = new Affine(off.Value.Var, off.Value.Scale, checked(off.Value.Offset + mem.Addend));
            }
            else
            {
                return false;
            }
        }
        else
        {
            return false;
        }

        if (arr.Type is not SzArrayTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } et })
            return false;
        if (NativeScalarValueLayout.Width(et) != null)
            return false;

        var elemSize = TypeSizes.UnboxedSize(et, ptrSize);
        if (elemSize <= 0) return false;

        var relOffset = total.Offset - elementsOffset;
        if (relOffset < 0) return false;

        if (total.Var == null)
        {
            var elemIndex = relOffset / elemSize;
            fieldOffset = relOffset % elemSize;
            indexOp = new Immediate(elemIndex);
        }
        else
        {
            if (total.Scale != elemSize) return false;
            var extraElems = relOffset / elemSize;
            fieldOffset = relOffset % elemSize;
            if (extraElems != 0) return false;
            indexOp = total.Var;
        }

        arrayLocal = arr;
        elemType = et;
        return true;
    }

    private static FieldAnalysisContext? FindExactStructField(TypeAnalysisContext structType, long fieldOffset, int widthBytes, bool isFloating, int ptrSize, bool store, MemoryOperand mem)
    {
        FieldAnalysisContext? field;
        if (structType is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)) return null;
            field = GenericInstanceFieldLayout.FindFieldAtOffset(git, fieldOffset);
            if (field == null) return null;
        }
        else
        {
            if (structType is ReferencedTypeAnalysisContext || structType.GenericParameters.Count != 0)
                return null;

            var candidates = structType.Fields.Where(f => !f.IsStatic
                && (f.Attributes & FieldAttributes.Literal) == 0
                && f.Offset == fieldOffset).ToArray();
            if (candidates.Length != 1) return null;
            field = candidates[0];
        }

        var ft = field.FieldType;
        if (!ft.IsValueType && ft is not PointerTypeAnalysisContext)
            return widthBytes == ptrSize && !isFloating ? field : null;

        if (NativeScalarValueLayout.Width(ft) is { } scalarWidth)
        {
            var fieldIsFloat = ft.FullName is "System.Single" or "System.Double";
            if (scalarWidth == widthBytes && isFloating == fieldIsFloat)
                return field;
            // Support packed 8-byte adjacent dword span (e.g. `movsd [Vector3[]+0x20+idx*12]` reading x,y)
            // and raw-bit scalar access (e.g. `mov edi, [Vector3[]+0x28+idx*12]` reading Single z as 32-bit int),
            // enforcing the exact same managed-layout proofs as MetadataResolver.ResolveFieldAccess.
            try
            {
                if (widthBytes == 8 && scalarWidth < 8)
                {
                    var span = NativeFieldSpanAnalysisContext.Create(field, !store && isFloating);
                    span.RequireManagedLayout();
                    return span;
                }
                if (widthBytes <= scalarWidth && (widthBytes != scalarWidth || (!store && isFloating != fieldIsFloat)))
                {
                    var scalarAccess = NativeScalarFieldAccessAnalysisContext.Create(field, mem);
                    return scalarAccess;
                }
            }
            catch (DecompilerException)
            {
                return null;
            }
        }
        return null;
    }

    private static Affine? EvalAffine(LocalVariable local, Dictionary<LocalVariable, Instruction> definitions, int depth)
    {
        if (depth > 12 || !definitions.TryGetValue(local, out var def))
            return new Affine(local, 1, 0);

        switch (def.OpCode)
        {
            case OpCode.Move when def.Operands is [_, LocalVariable src]:
                return EvalAffine(src, definitions, depth + 1);
            case OpCode.Move when def.Operands is [_, Immediate imm]:
                return new Affine(null, 0, imm.Value);
            case OpCode.IntegerInsert when def.Operands is [_, _, LocalVariable insSrc, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }]:
                return EvalAffine(insSrc, definitions, depth + 1);
            case OpCode.IntegerInsert when def.Operands is [_, _, Immediate insImm, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }]:
                return new Affine(null, 0, insImm.Value);
            case OpCode.IntegerExtract when def.Operands is [_, LocalVariable extSrc, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }]:
                return EvalAffine(extSrc, definitions, depth + 1);
            case OpCode.Add when def.Operands is [_, var a, var b]:
            {
                var la = EvalOperand(a, definitions, depth + 1);
                var lb = EvalOperand(b, definitions, depth + 1);
                if (la == null || lb == null) return new Affine(local, 1, 0);
                if (la.Value.Var == null) return new Affine(lb.Value.Var, lb.Value.Scale, checked(la.Value.Offset + lb.Value.Offset));
                if (lb.Value.Var == null) return new Affine(la.Value.Var, la.Value.Scale, checked(la.Value.Offset + lb.Value.Offset));
                if (ReferenceEquals(la.Value.Var, lb.Value.Var))
                    return new Affine(la.Value.Var, checked(la.Value.Scale + lb.Value.Scale), checked(la.Value.Offset + lb.Value.Offset));
                return new Affine(local, 1, 0);
            }
            case OpCode.Subtract when def.Operands is [_, var a, Immediate imm]:
            {
                // Recognize `movsxd` 32->64 sign-extension idiom:
                //   t1 = And(x, 0xFFFFFFFF)
                //   t2 = Xor(t1, 0x80000000)
                //   out = Subtract(t2, 0x80000000)
                // Treating it as identity on `x` avoids corrupting affine Offset by -0x80000000.
                if (imm.Value == 0x80000000L && a is LocalVariable xorLocal
                    && definitions.TryGetValue(xorLocal, out var xorDef)
                    && xorDef is { OpCode: OpCode.Xor, Operands: [_, var andOp, Immediate { Value: 0x80000000L }] }
                    && andOp is LocalVariable andLocal
                    && definitions.TryGetValue(andLocal, out var andDef)
                    && andDef is { OpCode: OpCode.And, Operands: [_, var rawIdx, Immediate { Value: 0xFFFFFFFFL }] })
                    return EvalOperand(rawIdx, definitions, depth + 1);
                var la = EvalOperand(a, definitions, depth + 1);
                if (la == null) return new Affine(local, 1, 0);
                return new Affine(la.Value.Var, la.Value.Scale, checked(la.Value.Offset - imm.Value));
            }
            case OpCode.Multiply when def.Operands is [_, var a, Immediate imm]:
            {
                var la = EvalOperand(a, definitions, depth + 1);
                if (la == null) return new Affine(local, 1, 0);
                return new Affine(la.Value.Var, checked(la.Value.Scale * imm.Value), checked(la.Value.Offset * imm.Value));
            }
            case OpCode.ShiftLeft when def.Operands is [_, var a, Immediate { Value: >= 0 and <= 10 } sh]:
            {
                var la = EvalOperand(a, definitions, depth + 1);
                if (la == null) return new Affine(local, 1, 0);
                var mult = 1L << (int)sh.Value;
                return new Affine(la.Value.Var, checked(la.Value.Scale * mult), checked(la.Value.Offset * mult));
            }
            default:
                return new Affine(local, 1, 0);
        }
    }

    private static Affine? EvalOperand(IOperand op, Dictionary<LocalVariable, Instruction> definitions, int depth) => op switch
    {
        Immediate imm => new Affine(null, 0, imm.Value),
        LocalVariable lv => EvalAffine(lv, definitions, depth),
        _ => null,
    };
}
