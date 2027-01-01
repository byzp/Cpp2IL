using System;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// MSVC emits small shared functions for checked array accesses. Match the complete
// function, including its failure edge, before replacing a call with a managed access.
public static class NativeArrayHelperRecovery
{
    internal sealed record Helper(bool Store, int Width, bool References, ulong BoundsRaiser);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, Helper?>> Cache = new();
    private static readonly byte[] Prefix = Hex("48 83 ec 28 3b 51 18 73");
    private static readonly byte[] Epilogue = Hex("48 83 c4 28 c3");
    private static readonly (byte[] Access, bool Store, int Width)[] Accesses =
    [
        (Hex("66 44 89 44 51 20"), true, 16),
        (Hex("48 8b 44 d1 20"), false, 64),
        (Hex("0f b6 44 0a 20"), false, 8),
        (Hex("44 88 44 0a 20"), true, 8),
        (Hex("4c 89 44 d1 20"), true, 64),
        (Hex("8b 44 91 20"), false, 32),
        (Hex("44 89 44 91 20"), true, 32),
    ];

    // Only the two RIP-relative data addresses and the exception call displacement
    // vary. The bounds branch, element store and entire atomic GC card update match.
    private static readonly int[] ReferenceStore = Pattern(
        "48 83 ec 28 49 8b c0 3b 51 18 73 5a 83 3d ?? ?? ?? ?? 00 " +
        "4c 8d 42 04 4e 8d 04 c1 49 89 00 74 41 49 c1 e8 0c " +
        "48 8d 0d ?? ?? ?? ?? 41 81 e0 ff ff 1f 00 41 8b c0 " +
        "48 c1 e8 06 41 83 e0 3f 48 8d 14 c1 0f 0d 0a " +
        "0f 1f 40 00 0f 1f 84 00 00 00 00 00 48 8b 02 48 8b c8 " +
        "4c 0f ab c1 f0 48 0f b1 0a 75 ef 48 83 c4 28 c3 e8 ?? ?? ?? ?? cc");

    internal static Helper? MatchBody(ReadOnlySpan<byte> body, ulong address)
    {
        if (body.Length >= ReferenceStore.Length && Matches(body, ReferenceStore))
            return new Helper(true, 64, true, CallTarget(body, address, ReferenceStore.Length - 6));

        if (body.Length < Prefix.Length + 1 || !body.Slice(0, Prefix.Length).SequenceEqual(Prefix))
            return null;

        foreach (var (access, store, width) in Accesses)
        {
            var accessOffset = Prefix.Length + 1;
            var callOffset = accessOffset + access.Length + Epilogue.Length;
            if (body.Length < callOffset + 6
                || body[Prefix.Length] != access.Length + Epilogue.Length
                || !body.Slice(accessOffset, access.Length).SequenceEqual(access)
                || !body.Slice(accessOffset + access.Length, Epilogue.Length).SequenceEqual(Epilogue)
                || body[callOffset] != 0xe8 || body[callOffset + 5] != 0xcc)
                continue;

            return new Helper(store, width, false, CallTarget(body, address, callOffset));
        }

        return null;
    }

    internal static Helper? Find(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE || app.Binary.is32Bit || app.InstructionSet is not X86InstructionSet)
            return null;

        return Cache.GetValue(app, _ => new()).GetOrAdd(address, target =>
        {
            var offset = app.Binary.MapVirtualAddressToRaw(target, false);
            var binary = app.Binary.GetRawBinaryContent();
            if (offset <= 0 || offset >= binary.Length)
                return null;
            var helper = MatchBody(binary.Slice((int)offset, (int)Math.Min(128, binary.Length - offset)), target);
            // An arbitrary error call is not necessarily the CLR's array-bounds exception.
            return helper != null && ThrowHelperRecovery.GetThrownException(app, helper.BoundsRaiser)?.FullName == "System.IndexOutOfRangeException"
                ? helper : null;
        });
    }

    public static void Run(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.IsCall && instruction.Operands[0] is Immediate target && Find(method.AppContext, target.UnsignedValue) is { } helper)
                RecoverCall(method, instruction, helper);
    }

    internal static bool RecoverCall(MethodAnalysisContext method, Instruction instruction, Helper helper)
    {
        var first = instruction.OpCode == OpCode.Call ? 2 : 1;
        if (instruction.Operands.Count < first + (helper.Store ? 3 : 2)
            || instruction.Operands[first] is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array
            || !CompatibleElement(arrayType.ElementType, helper)
            || (!Is32BitIndex(method, instruction, instruction.Operands[first + 1])
                && !IsPointerDifferenceIndex(method, instruction, instruction.Operands[first + 1])))
            return false;

        var index = instruction.Operands[first + 1];
        // The native bounds test consumes EDX, including for a uint literal.
        if (index is Immediate literal)
            index = new Immediate(unchecked((int)literal.Value));
        var access = new ArrayAccess(array, index);
        if (helper.Store)
        {
            // A void native helper's scratch RAX is not its result. Preserve an
            // unresolved call if any analysis still depends on that scratch value.
            if (instruction.Destination is LocalVariable result && IsRead(method, result))
                return false;
            var value = instruction.Operands[first + 2];
            if (!helper.References && helper.Width == 64
                && value is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" }
                && value is not FieldReference { Field.FieldType.FullName: "System.Int64" or "System.UInt64" })
                return false;
            if (arrayType.ElementType.FullName == "System.Boolean"
                && value is not LocalVariable { Type.FullName: "System.Boolean" })
                return false;
            // stelem.ref checks covariance, while this native store does not. A
            // null value, a sealed reference element type (arrays of sealed types
            // cannot be covariant), or a proven exact allocation cannot introduce
            // an ArrayTypeMismatchException.
            if (helper.References && !ReferenceStoreIsProven(method, instruction, array, value))
                return false;
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(access, value);
        }
        else
        {
            if (instruction.OpCode != OpCode.Call || instruction.Destination is not LocalVariable result)
                return false;
            if (result.Type != null && result.Type.IsValueType && result.Type.FullName != arrayType.ElementType.FullName)
                return false;
            result.Type ??= arrayType.ElementType;
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(result, access);
        }

        return true;
    }

    internal static bool ReferenceStoreIsProven(MethodAnalysisContext method, Instruction instruction, LocalVariable array, IOperand value, bool exactAllocation = false) =>
        array.Type is SzArrayTypeAnalysisContext arrayType && (value is Immediate { Value: 0 }
            || (exactAllocation || IsSealedReferenceElement(arrayType.ElementType) || IsExactAllocation(method, array))
                && AssignableValue(method, arrayType.ElementType, value)
            || ArrayStoreTypeGuard.IsProven(method, instruction, array, value));

    private static bool CompatibleElement(TypeAnalysisContext element, Helper helper)
    {
        if (!element.IsValueType)
            return helper.Width == 64 && (!helper.Store || helper.References);
        if (helper.References)
            return false;
        return (helper.Width, element.FullName) switch
        {
            (8, "System.Byte") => true,
            (8, "System.SByte" or "System.Boolean") => helper.Store,
            (16, "System.Int16" or "System.UInt16" or "System.Char") => helper.Store,
            (32, "System.Int32" or "System.UInt32") => true,
            (64, "System.Int64" or "System.UInt64") => true,
            _ => false,
        };
    }

    private static bool Is32BitIndex(MethodAnalysisContext method, Instruction call, IOperand index)
    {
        if (index is Immediate { Value: >= int.MinValue and <= uint.MaxValue }
            or LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" }) return true;
        var originalIndex = index as LocalVariable;
        var definitions = method.ControlFlowGraph!.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single());
        var graph = method.ControlFlowGraph;
        var callBlock = graph.FindBlockByInstruction(call);
        if (callBlock == null) return false;
        var dominators = new Cpp2IL.Core.Graphs.DominatorInfo(graph);
        var use = call;
        var seen = new System.Collections.Generic.HashSet<LocalVariable>();
        while (index is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            var block = graph.FindBlockByInstruction(definition);
            var useBlock = graph.FindBlockByInstruction(use);
            if (block == null || useBlock == null || !dominators.Dominates(block, useBlock)
                || block == useBlock && block.Instructions.IndexOf(definition) >= block.Instructions.IndexOf(use)
                || graph.Instructions.Any(instruction => instruction.Operands.Any(operand => operand is AddressOf { Target: LocalVariable target } && ReferenceEquals(target, local)))) return false;
            if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate { Value: > 0 and <= 32 }, _, Immediate { Value: 0 or 1 }] }
                or { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 32 }, Immediate { Value: 0 }] }) return true;
            index = definition switch
            {
                { OpCode: OpCode.Move, Operands: [_, var source] } => source,
                { OpCode: OpCode.IntegerInsert, Operands: [_, _, var source, Immediate { Value: 64 }, Immediate { Value: 0 }] } => source,
                { OpCode: OpCode.IntegerExtract, Operands: [_, var source, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] } => source,
                _ => null!,
            };
            if (index == null) break;
            use = definition;
            if (index is Immediate { Value: >= int.MinValue and <= uint.MaxValue }
                or LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" }) return true;
        }
        // After SSA destruction a branch-selected index can have several
        // reaching definitions. Every incoming path must retain a 32-bit value.
        return originalIndex != null && new ArrayIndexProof(method).IsNarrowAt(call, originalIndex);
    }

    // Recognizes C#/C++ pointer-difference array indices `(ptrA - ptrB) / sizeof(T)` where both
    // pointers have identical PointerTypeAnalysisContext(T) and division uses exact signed Divide
    // or MSVC's magic signed-division MultiplyHighSigned idiom (e.g. / 12 via 0x2AAAAAAAAAAAAAAB,
    // shift 1, sign-bit add). Under pointer-difference semantics both pointers address the same
    // allocation (< 2^31 elements), so 32-bit unsigned native bounds check and CIL stelem/ldelem
    // with `(nint)idx` agree identically.
    private static bool IsPointerDifferenceIndex(MethodAnalysisContext method, Instruction call, IOperand index)
    {
        if (index is not LocalVariable idxLocal) return false;
        var graph = method.ControlFlowGraph!;
        var definitions = graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single());
        var callBlock = graph.FindBlockByInstruction(call);
        if (callBlock == null) return false;
        var dominators = new Cpp2IL.Core.Graphs.DominatorInfo(graph);
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        bool Dominates(Instruction def, Instruction use)
        {
            var db = graph.FindBlockByInstruction(def);
            var ub = graph.FindBlockByInstruction(use);
            return db != null && ub != null && dominators.Dominates(db, ub)
                && (db != ub || db.Instructions.IndexOf(def) < db.Instructions.IndexOf(use));
        }

        LocalVariable? PeelCopy(IOperand op, ref Instruction curUse)
        {
            var seen = new System.Collections.Generic.HashSet<LocalVariable>();
            while (op is LocalVariable lv && seen.Add(lv) && definitions.TryGetValue(lv, out var def) && Dominates(def, curUse))
            {
                if (def is { OpCode: OpCode.Move, Operands: [_, LocalVariable src] })
                { op = src; curUse = def; continue; }
                if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, LocalVariable src2, Immediate { Value: 64 }, Immediate { Value: 0 }] })
                { op = src2; curUse = def; continue; }
                if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, LocalVariable src3, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] })
                { op = src3; curUse = def; continue; }
                return lv;
            }
            return op as LocalVariable;
        }

        var use = call;
        var root = PeelCopy(idxLocal, ref use);
        if (root == null || !definitions.TryGetValue(root, out var rootDef) || !Dominates(rootDef, use))
            return false;

        if (rootDef is { OpCode: OpCode.Divide, Operands: [_, var divLhs, Immediate { Value: > 0 } divRhs] })
            return IsMatchingPointerSubtract(divLhs, rootDef, divRhs.Value);

        if (rootDef is { OpCode: OpCode.Add, Operands: [_, var addA, var addB] })
        {
            if (TryMatchMagicDiv(addA, addB, rootDef, out var diffOp, out var diffUse, out var magic, out var shift)
                || TryMatchMagicDiv(addB, addA, rootDef, out diffOp, out diffUse, out magic, out shift))
            {
                return IsMatchingPointerSubtractMagic(diffOp, diffUse, magic, shift);
            }
        }

        return false;

        bool TryMatchMagicDiv(IOperand mainSide, IOperand signSide, Instruction addIns,
            out IOperand diffOp, out Instruction diffUse, out long magic, out int shift)
        {
            diffOp = null!; diffUse = null!; magic = 0; shift = 0;
            var uSign = addIns;
            var signLv = PeelCopy(signSide, ref uSign);
            if (signLv == null || !definitions.TryGetValue(signLv, out var signDef) || !Dominates(signDef, uSign)
                || signDef is not { OpCode: OpCode.ShiftRightUnsigned, Operands: [_, var signSrc, Immediate { Value: 63 }] })
                return false;

            var uMain = addIns;
            var mainLv = PeelCopy(mainSide, ref uMain);
            if (mainLv == null || !definitions.TryGetValue(mainLv, out var mainDef) || !Dominates(mainDef, uMain))
                return false;

            Instruction mulDef;
            if (mainDef is { OpCode: OpCode.ShiftRight, Operands: [_, var shSrc, Immediate { Value: >= 0 and <= 31 } shImm] })
            {
                shift = (int)shImm.Value;
                var uSh = mainDef;
                var mulLv = PeelCopy(shSrc, ref uSh);
                if (mulLv == null || !definitions.TryGetValue(mulLv, out mulDef!) || !Dominates(mulDef, uSh))
                    return false;
            }
            else
            {
                shift = 0;
                mulDef = mainDef;
            }

            if (mulDef is not { OpCode: OpCode.MultiplyHighSigned, Operands: [_, var mA, var mB, Immediate { Value: 64 }] })
                return false;
            if (mA is Immediate ma) { magic = ma.Value; diffOp = mB; diffUse = mulDef; }
            else if (mB is Immediate mb) { magic = mb.Value; diffOp = mA; diffUse = mulDef; }
            else return false;

            var uSignSrc = signDef;
            var signSrcLv = PeelCopy(signSrc, ref uSignSrc);
            if (signSrcLv == null || (!ReferenceEquals(signSrcLv, mainLv) && !ReferenceEquals(signSrcLv, mulDef.Destination)))
                return false;

            return magic > 0;
        }

        bool IsMatchingPointerSubtract(IOperand op, Instruction opUse, long elemBytes)
        {
            var u = opUse;
            var lv = PeelCopy(op, ref u);
            if (lv == null || !definitions.TryGetValue(lv, out var subDef) || !Dominates(subDef, u)) return false;
            if (subDef is not { OpCode: OpCode.Subtract, Operands: [_, LocalVariable { Type: PointerTypeAnalysisContext pa }, LocalVariable { Type: PointerTypeAnalysisContext pb }] })
                return false;
            return NativeMethodInfoDispatchRecovery.SameType(pa.ElementType, pb.ElementType)
                && Utils.TypeSizes.UnboxedSize(pa.ElementType, ptrSize) == elemBytes;
        }

        bool IsMatchingPointerSubtractMagic(IOperand op, Instruction opUse, long magic, int shift)
        {
            var u = opUse;
            var lv = PeelCopy(op, ref u);
            if (lv == null || !definitions.TryGetValue(lv, out var subDef) || !Dominates(subDef, u)) return false;
            if (subDef is not { OpCode: OpCode.Subtract, Operands: [_, LocalVariable { Type: PointerTypeAnalysisContext pa }, LocalVariable { Type: PointerTypeAnalysisContext pb }] })
                return false;
            if (!NativeMethodInfoDispatchRecovery.SameType(pa.ElementType, pb.ElementType)) return false;
            var elemBytes = Utils.TypeSizes.UnboxedSize(pa.ElementType, ptrSize);
            if (elemBytes <= 1) return false;
            var expected = ((System.Numerics.BigInteger.One << (64 + shift)) + elemBytes - 1) / elemBytes;
            return expected == new System.Numerics.BigInteger(unchecked((ulong)magic));
        }
    }

    private static bool IsSealedReferenceElement(TypeAnalysisContext element) =>
        !element.IsValueType && !element.IsInterface
        && (element.Attributes & System.Reflection.TypeAttributes.Sealed) != 0
        && element is not (SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or GenericParameterTypeAnalysisContext);

    private static bool IsExactAllocation(MethodAnalysisContext method, LocalVariable array)
    {
        var graph = method.ControlFlowGraph!;
        var seen = new System.Collections.Generic.HashSet<LocalVariable>();
        var current = array;
        while (seen.Add(current))
        {
            if (graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf address && Reads(address, current))))
                return false;
            var definitions = graph.Instructions.Where(i =>
                ReferenceEquals(i.Destination, current) || i.OpCode == OpCode.NewArr && ReferenceEquals(i.Operands[0], current)).ToList();
            if (definitions is [{ OpCode: OpCode.NewArr }])
                return true;
            if (definitions is [{ OpCode: OpCode.Move, Operands: [_, LocalVariable source] }])
            {
                current = source;
                continue;
            }
            // System.Collections.Generic.List<T>._items is a private backing array initialized only
            // to s_emptyArray or `new T[n]`, so its runtime type is invariantly exact `T[]` (never covariant).
            if (definitions is [{ OpCode: OpCode.Move, Operands: [_, FieldReference { Field: { Name: "_items", DeclaringType: { } owner } }] }]
                && (owner is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Collections.Generic.List`1" }
                    || owner.FullName == "System.Collections.Generic.List`1"))
                return true;
            return false;
        }
        return false;
    }

    private static bool AssignableValue(MethodAnalysisContext method, TypeAnalysisContext element, IOperand value)
    {
        var type = value switch
        {
            LocalVariable local => local.Type ?? InferStringLocalType(method, local),
            FieldReference field => field.Field.FieldType,
            StringLiteral => element.AppContext.SystemTypes.SystemStringType,
            _ => null,
        };
        if (type == null || type.IsValueType)
            return false;
        if (element.FullName == "System.Object")
            return true;
        for (; type != null; type = type.BaseType)
            if (ReferenceEquals(type, element) || type.FullName == element.FullName)
                return true;
        return false;
    }

    private static TypeAnalysisContext? InferStringLocalType(MethodAnalysisContext method, LocalVariable local)
    {
        var defs = method.ControlFlowGraph!.Instructions.Where(i => ReferenceEquals(i.Destination, local)).ToList();
        if (defs.Count == 0) return null;
        if (defs.All(d => d is { OpCode: OpCode.Move, Operands: [_, StringLiteral or Immediate { Value: 0 }] }
            || d is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type.FullName: "System.String" }] }))
            return method.AppContext.SystemTypes.SystemStringType;
        return null;
    }

    private static bool IsRead(MethodAnalysisContext method, LocalVariable local) =>
        method.ControlFlowGraph!.Instructions.Any(i => i.Sources.Any(s => Reads(s, local))
            || i.Operands.Any(o => o is not LocalVariable && Reads(o, local)));

    private static bool Reads(IOperand? operand, LocalVariable local) => operand switch
    {
        LocalVariable value => ReferenceEquals(value, local),
        MemoryOperand memory => Reads(memory.Base, local) || Reads(memory.Index, local),
        FieldReference field => ReferenceEquals(field.Local, local),
        ArrayAccess access => ReferenceEquals(access.Array, local) || Reads(access.Index, local),
        ArrayLength length => ReferenceEquals(length.Array, local),
        AddressOf address => Reads(address.Target, local),
        _ => false,
    };

    private static ulong CallTarget(ReadOnlySpan<byte> body, ulong address, int callOffset)
    {
        var p = callOffset + 1;
        var displacement = body[p] | body[p + 1] << 8 | body[p + 2] << 16 | body[p + 3] << 24;
        return unchecked(address + (ulong)(callOffset + 5) + (ulong)(long)displacement);
    }

    private static byte[] Hex(string text) => text.Split(' ').Select(s => Convert.ToByte(s, 16)).ToArray();
    private static int[] Pattern(string text) => text.Split(' ').Select(s => s == "??" ? -1 : Convert.ToInt32(s, 16)).ToArray();
    private static bool Matches(ReadOnlySpan<byte> body, int[] pattern)
    {
        for (var i = 0; i < pattern.Length; i++)
            if (pattern[i] >= 0 && body[i] != pattern[i])
                return false;
        return true;
    }
}
