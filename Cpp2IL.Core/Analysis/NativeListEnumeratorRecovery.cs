using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Recovers inlined `List<T>.GetEnumerator()` stack initializations and
// `List<T>.Enumerator.get_Current()` field reads back into their public
// managed method calls so private BCL fields (`_list`, `_index`, `_version`,
// `_current`) are never accessed directly in emitted IL/C#.
internal static class NativeListEnumeratorRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph;
        if (cfg == null || method.AppContext.Binary.is32Bit) return false;

        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var changed = false;

        // 1. Recover inlined `List<T>.Enumerator.get_Current()` reads:
        //    `Move dst, enumLocal._current` or `Move dst, [enumLocal + 0x10]` -> `Call List<T>.Enumerator.get_Current, dst, &enumLocal`.
        foreach (var block in cfg.Blocks)
        {
            foreach (var ins in block.Instructions)
            {
                if (ins is not { OpCode: OpCode.Move, Operands: [LocalVariable dst, var src] })
                    continue;
                LocalVariable? enumLocal = null;
                GenericInstanceTypeAnalysisContext? enumGit = null;
                if (src is FieldReference { Field: { IsStatic: false, Name: "_current" }, Local: LocalVariable { Type: GenericInstanceTypeAnalysisContext git1 } fLocal }
                    && IsListEnumerator(git1))
                {
                    enumLocal = fLocal;
                    enumGit = git1;
                }
                else if (src is MemoryOperand { Base: LocalVariable { Type: GenericInstanceTypeAnalysisContext git2 } mLocal,
                        Index: null, Scale: 0, Addend: 0x10, WidthBits: 64, IsLocalStorage: false }
                    && IsListEnumerator(git2) && !git2.GenericArguments[0].IsValueType)
                {
                    enumLocal = mLocal;
                    enumGit = git2;
                }
                if (enumLocal == null || enumGit == null) continue;

                var getCurrentBase = enumGit.GenericType.Methods.FirstOrDefault(m => m.Name == "get_Current" && !m.IsStatic && m.Parameters.Count == 0);
                if (getCurrentBase == null) continue;
                var concreteGetCurrent = new ConcreteGenericMethodAnalysisContext(getCurrentBase, enumGit.GenericArguments, []);
                ins.OpCode = OpCode.Call;
                ins.SetOperands(concreteGetCurrent, dst, new AddressOf(enumLocal));
                dst.Type = enumGit.GenericArguments[0];
                changed = true;
            }
        }

        // 2. Recover inlined `List<T>.GetEnumerator()` 4-field initializations on bound List<T>.Enumerator locals:
        //    enum._list = list; enum._index = 0; enum._version = list._version; enum._current = default(T)
        foreach (var block in cfg.Blocks)
        {
            var body = block.Instructions;
            for (var start = 0; start < body.Count; start++)
            {
                if (TryGetEnumeratorWrite(body[start], out var enumLocal, out var enumGit, out var firstKind, out var firstVal) == false)
                    continue;
                if (enumLocal == null || enumGit == null || enumGit.GenericArguments.Count != 1) continue;
                var elemType = enumGit.GenericArguments[0];
                if (elemType.IsValueType) continue; // reference-type T has exact 24-byte layout (_list@0, _index@8, _version@12, _current@16)

                var listTypeDef = method.AppContext.AssembliesByName.TryGetValue("mscorlib", out var mscorlib)
                    ? mscorlib.GetTypeByFullName("System.Collections.Generic.List`1")
                    : null;
                if (listTypeDef == null) continue;
                var getEnumBase = listTypeDef.Methods.FirstOrDefault(m => m.Name == "GetEnumerator" && !m.IsStatic && m.Parameters.Count == 0);
                if (getEnumBase == null) continue;

                // Scan forward within this block (no intervening calls/branches) to collect all 4 field writes.
                Instruction? listWrite = null, indexWrite = null, versionWrite = null, currentWrite = null;
                LocalVariable? listLocal = null;
                var stores = new List<Instruction>();
                var valid = true;

                for (var cur = start; cur < body.Count && cur < start + 24; cur++)
                {
                    var ins = body[cur];
                    if (ins.OpCode == OpCode.Nop) continue;
                    if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                        break;

                    if (TryGetEnumeratorWrite(ins, out var curEnum, out _, out var kind, out var val) && ReferenceEquals(curEnum, enumLocal))
                    {
                        switch (kind)
                        {
                            case EnumFieldKind.List:
                                if (val is LocalVariable lv && IsMatchingListType(lv.Type, elemType))
                                { listWrite = ins; listLocal = lv; stores.Add(ins); }
                                else valid = false;
                                break;
                            case EnumFieldKind.Index:
                                if (IsZero(val, definitions)) { indexWrite = ins; stores.Add(ins); }
                                else valid = false;
                                break;
                            case EnumFieldKind.IndexAndVersionZero:
                                if (IsZero(val, definitions)) { indexWrite = ins; stores.Add(ins); }
                                else valid = false;
                                break;
                            case EnumFieldKind.Version:
                                versionWrite = ins; stores.Add(ins);
                                break;
                            case EnumFieldKind.Current:
                                if (IsZero(val, definitions)) { currentWrite = ins; stores.Add(ins); }
                                else valid = false;
                                break;
                        }
                        if (!valid) break;
                        if (listWrite != null && indexWrite != null && versionWrite != null && currentWrite != null)
                            break;
                    }
                    else if (DeadCodeEliminator.UsedLocals(ins).Contains(enumLocal))
                    {
                        valid = false;
                        break;
                    }
                }

                if (!valid || listWrite == null || indexWrite == null || versionWrite == null || currentWrite == null || listLocal == null)
                    continue;

                // Verify versionWrite stores `listLocal._version`!
                if (!IsListVersionValue(versionWrite.Operands[1], listLocal, definitions))
                    continue;

                var concreteGetEnum = new ConcreteGenericMethodAnalysisContext(getEnumBase, [elemType], []);
                var lastStore = stores[^1];
                foreach (var st in stores) { st.OpCode = OpCode.Nop; st.SetOperands(); }
                lastStore.OpCode = OpCode.Call;
                lastStore.SetOperands(concreteGetEnum, enumLocal, listLocal);
                changed = true;
            }
        }

        if (changed)
            DeadCodeEliminator.Run(method);

        return changed;
    }

    private enum EnumFieldKind { List, Index, IndexAndVersionZero, Version, Current }

    private static bool IsListEnumerator(GenericInstanceTypeAnalysisContext git) =>
        git.GenericType.FullName == "System.Collections.Generic.List`1+Enumerator" && git.GenericArguments.Count == 1;

    private static bool IsMatchingListType(TypeAnalysisContext? type, TypeAnalysisContext elemType) =>
        type is GenericInstanceTypeAnalysisContext git
        && git.GenericType.FullName == "System.Collections.Generic.List`1"
        && git.GenericArguments.Count == 1
        && NativeMethodInfoDispatchRecovery.SameType(git.GenericArguments[0], elemType);

    private static bool TryGetEnumeratorWrite(Instruction ins, out LocalVariable? enumLocal,
        out GenericInstanceTypeAnalysisContext? enumGit, out EnumFieldKind kind, out IOperand val)
    {
        enumLocal = null;
        enumGit = null;
        kind = default;
        val = null!;
        if (ins.OpCode != OpCode.Move || ins.Operands.Count != 2) return false;
        val = ins.Operands[1];

        if (ins.Operands[0] is FieldReference { Field.IsStatic: false, Local: LocalVariable { Type: GenericInstanceTypeAnalysisContext git } fl } fr
            && IsListEnumerator(git))
        {
            enumLocal = fl;
            enumGit = git;
            switch (fr.Field.Name)
            {
                case "_list": kind = EnumFieldKind.List; return true;
                case "_index": kind = EnumFieldKind.Index; return true;
                case "_version": kind = EnumFieldKind.Version; return true;
                case "_current": kind = EnumFieldKind.Current; return true;
            }
            if (fr.Field is NativeFieldSpanAnalysisContext && fr.Offset == 8)
            { kind = EnumFieldKind.IndexAndVersionZero; return true; }
            return false;
        }

        if (ins.Operands[0] is MemoryOperand { Base: LocalVariable { Type: GenericInstanceTypeAnalysisContext git2 } ml, Index: null, Scale: 0, IsLocalStorage: false } mem
            && IsListEnumerator(git2))
        {
            enumLocal = ml;
            enumGit = git2;
            if (mem.Addend == 0 && mem.WidthBits == 64) { kind = EnumFieldKind.List; return true; }
            if (mem.Addend == 8 && mem.WidthBits == 32) { kind = EnumFieldKind.Index; return true; }
            if (mem.Addend == 8 && mem.WidthBits == 64) { kind = EnumFieldKind.IndexAndVersionZero; return true; }
            if (mem.Addend == 12 && mem.WidthBits == 32) { kind = EnumFieldKind.Version; return true; }
            if (mem.Addend == 16 && mem.WidthBits == 64) { kind = EnumFieldKind.Current; return true; }
        }
        return false;
    }

    private static bool IsZero(IOperand op, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (op is LocalVariable lv && seen.Add(lv) && definitions.TryGetValue(lv, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { op = src; continue; }
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, Immediate { Value: 0 }, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                return true;
            if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, var extSrc, _, Immediate { Value: 0 }, _] })
            { op = extSrc; continue; }
            return false;
        }
        return op is Immediate { Value: 0 } or VectorZeroLiteral;
    }

    private static bool IsListVersionValue(IOperand op, LocalVariable listLocal, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (op is LocalVariable lv && seen.Add(lv) && definitions.TryGetValue(lv, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { op = src; continue; }
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var insSrc, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
            { op = insSrc; continue; }
            if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, var extSrc, Immediate { Value: 32 }, Immediate { Value: 0 }, _] })
            { op = extSrc; continue; }
            return false;
        }
        if (op is FieldReference { Field: { IsStatic: false, Name: "_version" }, Local: LocalVariable fl })
            return MetadataValueProof.SameValue(fl, listLocal, definitions);
        if (op is MemoryOperand { Base: LocalVariable ml, Index: null, Scale: 0, Addend: 0x1C, WidthBits: 32 })
            return MetadataValueProof.SameValue(ml, listLocal, definitions);
        return false;
    }
}
