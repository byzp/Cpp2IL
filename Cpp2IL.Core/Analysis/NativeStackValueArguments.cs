using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// MSVC passes larger value arguments through a caller-owned byte copy. Keep
// that complete storage before scalar stack slots are separated by SSA.
internal static class NativeStackValueArguments
{
    internal const string TypesKey = "NativeStackValueArgumentTypes";
    private sealed record Region(int Start, int Size, TypeAnalysisContext Type, Register Storage)
    {
        internal long End => (long)Start + Size;
    }

    internal static void Bind(MethodAnalysisContext method)
    {
        method.RemoveExtraData(TypesKey);
        if (method.AppContext.Binary is not PE || method.AppContext.Binary.is32Bit) return;
        var graph = method.ControlFlowGraph!;
        var indirectTargets = graph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall)
            ? ResolveIndirectMethodInfoTargets(method, graph)
            : [];
        var calls = graph.Instructions
            .Where(instruction => (instruction.IsCall && instruction.NativeArgumentRegisters == null)
                || (instruction.OpCode == OpCode.IndirectCall && indirectTargets.ContainsKey(instruction)))
            .Select(instruction => (Call: instruction, Target: instruction.OpCode == OpCode.IndirectCall
                ? indirectTargets[instruction] : Target(instruction, method)))
            .Where(pair => pair.Target != null && (pair.Target.Parameters.Any(parameter => parameter.ParameterType.IsValueType
                && NativeScalarValueLayout.Width(parameter.ParameterType) == null
                && TypeSizes.UnboxedSize(parameter.ParameterType, method.AppContext.Binary.PointerSizeBytes) > 8)
                || !pair.Target.IsStatic && pair.Target.Name == ".ctor" && pair.Target.DeclaringType is { IsValueType: true } receiver
                    && TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes) > 8
                    && NativeReferenceValueCopies.ContainsReferences(receiver))).ToArray();
        if (calls.Length == 0) return;
        var states = NativeStackReturnBuffers.StackAddresses(graph, true);
        var regions = new List<Region>();
        var arguments = new Dictionary<(ISIL.Instruction Call, int Index), Region>();
        var receivers = new HashSet<(ISIL.Instruction Call, int Index)>();
        foreach (var (call, target) in calls)
        {
            var isIndirect = call.OpCode == OpCode.IndirectCall;
            var first = (call.OpCode is OpCode.Call or OpCode.IndirectCall ? 2 : 1) + (target!.IsStatic ? 0 : 1);
            if (!isIndirect && !target.IsStatic && target.Name == ".ctor" && target.DeclaringType is { IsValueType: true } receiver
                && TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes) > 8
                && NativeReferenceValueCopies.ContainsReferences(receiver) && first > 0 && first - 1 < call.Operands.Count
                && NativeStackReturnBuffers.Address(call.Operands[first - 1], states[call]) is { } receiverStart)
            {
                var receiverSize = TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes);
                if (receiverSize is <= 8 or > 4096 || receiverStart >= 0 || (long)receiverStart + receiverSize > 0)
                    throw new DecompilerException("Cannot prove private native value constructor storage");
                if (receiver is GenericInstanceTypeAnalysisContext
                    || (receiver.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout
                    || HasNestedAutoOrGenericLayout(receiver))
                {
                    if (!IsManagedWholeValueLayout(receiver)) continue;
                }
                else
                {
                    RequireLayout(receiver, false, true);
                }
                var region = RegionAt(receiverStart, checked((int)receiverSize), receiver);
                arguments[(call, first - 1)] = region;
                receivers.Add((call, first - 1));
            }
            for (var parameter = 0; parameter < target.Parameters.Count; parameter++)
            {
                var logicalSlot = (target.IsStatic ? 0 : 1) + parameter;
                var opIndex = isIndirect
                    ? (logicalSlot < 4 ? 2 + logicalSlot : 10 + (logicalSlot - 4))
                    : first + parameter;
                if (opIndex >= call.Operands.Count) continue;
                var type = target.Parameters[parameter].ParameterType;
                if (!type.IsValueType || NativeScalarValueLayout.Width(type) != null) continue;
                var size = TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes);
                if (size is <= 8 or > 4096 || NativeStackReturnBuffers.Address(call.Operands[opIndex], states[call]) is not { } start)
                    continue;
                if (start >= 0 || (long)start + size > 0)
                {
                    if (isIndirect) continue;
                    throw new DecompilerException("Cannot prove a private native value argument copy");
                }
                if (type is GenericInstanceTypeAnalysisContext
                    || (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout
                    || HasNestedAutoOrGenericLayout(type))
                {
                    if (!IsManagedWholeValueLayout(type)) continue;
                }
                else
                {
                    RequireLayout(type, false, true);
                }
                var region = RegionAt(start, checked((int)size), type);
                arguments[(call, opIndex)] = region;
            }
        }
        if (regions.Count == 0) return;

        foreach (var instruction in graph.Instructions)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (arguments.TryGetValue((instruction, index), out var argument))
            {
                instruction.SetOperand(index, receivers.Contains((instruction, index)) ? new AddressOf(argument.Storage) : argument.Storage);
                continue;
            }
            var addressed = operand as AddressOf;
            var stack = (addressed?.Target ?? operand) as StackOffset?;
            var memory = operand as MemoryOperand?;
            if (memory is { Base: Register pointer } access && states[instruction].TryGetValue(pointer.Number, out var offset))
            {
                if (access.Index != null || access.Scale != 0)
                {
                    if (regions.Any(region => offset >= region.Start && offset < region.End))
                        throw new DecompilerException("Cannot prove indexed native value argument storage");
                    continue;
                }
                var absolute = (long)offset + access.Addend;
                if (absolute is < int.MinValue or > int.MaxValue) throw new DecompilerException("Native value argument address overflows");
                stack = new StackOffset((int)absolute) { WidthBits = access.WidthBits, RequiredAlignment = access.RequiredAlignment,
                    IsFloatingPoint = access.IsFloatingPoint, SignExtend = access.SignExtend, ClearUpper32 = access.ClearUpper32 };
            }
            if (stack is { } slot)
            {
                var region = regions.FirstOrDefault(candidate => slot.Offset >= candidate.Start && slot.Offset < candidate.End);
                if (region == null)
                {
                    if (regions.Any(candidate => slot.WidthBits > 0 && slot.Offset < candidate.End && (long)slot.Offset + slot.WidthBits / 8 > candidate.Start))
                        throw new DecompilerException("Native stack access crosses a value argument copy boundary");
                    continue;
                }
                if (addressed != null)
                {
                    if (slot.Offset != region.Start || instruction.OpCode != OpCode.Move || index != 1 || instruction.Destination is not Register)
                        throw new DecompilerException("Native value argument storage address escapes");
                    instruction.SetOperand(index, new AddressOf(region.Storage));
                }
                else
                {
                    if (slot.WidthBits is not (8 or 16 or 32 or 64 or 128) || (long)slot.Offset + slot.WidthBits / 8 > region.End)
                        throw new DecompilerException("Cannot prove a complete native value argument storage access");
                    if (slot.RequiredAlignment != 0 && !(slot.WidthBits == 128 && slot.RequiredAlignment == 16
                        && ((long)slot.Offset + 8) % 16 == 0))
                        throw new DecompilerException("Cannot prove native value copy stack alignment");
                    if (slot.WidthBits == 128 && !NativeReferenceValueCopies.ContainsReferences(region.Type))
                    {
                        if (index == 0 && instruction.OpCode == OpCode.Move)
                            RequireCompleteVectorSource(method, instruction);
                        else if (index == 1 && instruction.OpCode == OpCode.Move && instruction.Destination is Register
                            && slot.Offset == region.Start && region.Size == 16)
                        { /* Whole-region 16B load; NativeReturnBufferInitialization.Verify below proves all 16 bytes initialized */ }
                        else
                            throw new DecompilerException("Cannot prove a native vector read from value argument storage");
                    }
                    instruction.SetOperand(index, new MemoryOperand(region.Storage, addend: slot.Offset - region.Start)
                        { IsLocalStorage = true, WidthBits = slot.WidthBits, IsFloatingPoint = slot.IsFloatingPoint,
                            SignExtend = slot.SignExtend, ClearUpper32 = slot.ClearUpper32 });
                }
                continue;
            }
            if (operand is Register alias && states[instruction].TryGetValue(alias.Number, out var address)
                && regions.Any(region => address >= region.Start && address < region.End)
                && !(index == 0 && instruction.Destination is Register)
                && !(instruction.OpCode == OpCode.Move && index == 1 && instruction.Destination is Register)
                && !(index == 1 && instruction is { OpCode: OpCode.IntegerInsert,
                    Operands: [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }))
                throw new DecompilerException("Native value argument copy has an observed or escaped address: " + instruction + " operand " + index);
        }
        var types = regions.ToDictionary(region => region.Storage.Name, region => region.Type);
        method.PutExtraData(TypesKey, types);
        var storageTypes = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
        foreach (var pair in types) storageTypes[pair.Key] = pair.Value;
        method.PutExtraData(NativeStackReturnBuffers.TypesKey, storageTypes);
        NativeReturnBufferInitialization.Verify(method, storageTypes);

        Region RegionAt(int start, int size, TypeAnalysisContext type)
        {
            var region = regions.FirstOrDefault(candidate => start < candidate.End && candidate.Start < (long)start + size);
            if (region != null && (region.Start != start || region.Size != size || region.Type.FullName != type.FullName))
                throw new DecompilerException("Native value argument copies have overlapping incompatible layouts");
            if (region != null) return region;
            region = new Region(start, size, type, new Register(null, "native_stack_value_" + (-(long)start).ToString("X"))
                { IsStorage = true, IsNativeValueStorage = true });
            regions.Add(region);
            return region;
        }
    }

    private static MethodAnalysisContext? Target(ISIL.Instruction call, MethodAnalysisContext method) => call.Operands[0] switch
    {
        MethodAnalysisContext target => target,
        Immediate address when method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var targets) && targets.Count == 1 => targets[0],
        _ => null,
    };

    private static readonly HashSet<string> Win64CalleeSavedXmm =
    [
        "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
    ];

    private static void RequireCompleteVectorSource(MethodAnalysisContext method, ISIL.Instruction store)
    {
        // Scalar XMM writes do not define the other vector lanes. Type recovery
        // alone cannot prove a MOVAPS store captured every original input bit.
        if (store.Operands[1] is VectorZeroLiteral) return;
        if (store.Operands[1] is Register source)
        {
            var graph = method.ControlFlowGraph!;
            var startBlock = graph.Blocks.Single(candidate => candidate.Instructions.Contains(store));
            var startIdx = startBlock.Instructions.IndexOf(store);
            var visited = new HashSet<(Graphs.Block, int)>();
            if (ProveComplete(startBlock, startIdx - 1, source))
                return;

            bool ProveComplete(Graphs.Block block, int fromIdx, Register reg)
            {
                for (var index = fromIdx; index >= 0; index--)
                {
                    var previous = block.Instructions[index];
                    if (previous.OpCode is OpCode.Invalid or OpCode.NotImplemented) return false;
                    if (previous.IsCall || previous.OpCode == OpCode.IndirectCall)
                    {
                        if (!Win64CalleeSavedXmm.Contains(reg.Name)) return false;
                        continue;
                    }
                    if (previous.Destination is not Register written || written.Number != reg.Number) continue;
                    if (previous is { OpCode: OpCode.Move, Operands: [_, VectorZeroLiteral or MemoryOperand { WidthBits: 128 } or StackOffset { WidthBits: 128 }] })
                        return true;
                    if (previous is { OpCode: OpCode.Move, Operands: [_, Register copied] })
                    {
                        reg = copied;
                        continue;
                    }
                    return false;
                }
                if (block == graph.EntryBlock || block.Predecessors.Count == 0) return false;
                if (!visited.Add((block, reg.Number))) return true;
                foreach (var pred in block.Predecessors)
                    if (!ProveComplete(pred, pred.Instructions.Count - 1, reg))
                        return false;
                return true;
            }
        }
        throw new DecompilerException("Cannot prove a complete native vector value copy source");
    }

    private static Dictionary<ISIL.Instruction, MethodAnalysisContext> ResolveIndirectMethodInfoTargets(
        MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph)
    {
        var result = new Dictionary<ISIL.Instruction, MethodAnalysisContext>();
        var app = method.AppContext;
        var ptrSize = app.Binary.PointerSizeBytes;
        var klassOffset = ptrSize == 8 ? 0x20 : 0x10;
        var rgctxOffset = ptrSize == 8 ? 0xC0 : 0x60;

        // Track register -> object (MethodAnalysisContext | TypeAnalysisContext | RgctxTable | FuncPtr(MethodAnalysisContext))
        var outputs = graph.Blocks.ToDictionary(b => b, _ => new Dictionary<int, object>());
        var queue = new Queue<Graphs.Block>(graph.Blocks);
        var queued = new HashSet<Graphs.Block>(graph.Blocks);
        var visits = 0;
        while (queue.Count > 0 && ++visits <= 50000)
        {
            var block = queue.Dequeue(); queued.Remove(block);
            var state = EntryState(block);
            foreach (var ins in block.Instructions) Step(ins, state);
            if (state.Count == outputs[block].Count && state.All(kv => outputs[block].TryGetValue(kv.Key, out var v) && ReferenceEquals(v, kv.Value)))
                continue;
            outputs[block] = state;
            foreach (var succ in block.Successors) if (queued.Add(succ)) queue.Enqueue(succ);
        }

        foreach (var block in graph.Blocks)
        {
            var state = EntryState(block);
            foreach (var ins in block.Instructions)
            {
                if (ins.OpCode == OpCode.IndirectCall && ins.Operands.Count >= 2 && ins.Operands[0] is Register fnReg
                    && state.TryGetValue(fnReg.Number, out var val) && val is FuncPtr fp)
                {
                    result[ins] = fp.Method;
                }
                Step(ins, state);
            }
        }
        return result;

        Dictionary<int, object> EntryState(Graphs.Block b)
        {
            if (b == graph.EntryBlock || b.Predecessors.Count == 0) return new Dictionary<int, object>();
            var first = outputs[b.Predecessors[0]];
            if (first.Count == 0) return new Dictionary<int, object>();
            var s = new Dictionary<int, object>(first);
            for (var p = 1; p < b.Predecessors.Count && s.Count > 0; p++)
            {
                var po = outputs[b.Predecessors[p]];
                foreach (var kv in s.ToArray())
                    if (!po.TryGetValue(kv.Key, out var v) || !ReferenceEquals(v, kv.Value))
                        s.Remove(kv.Key);
            }
            return s;
        }

        void Step(ISIL.Instruction ins, Dictionary<int, object> state)
        {
            object? produced = null;
            if (ins is { OpCode: OpCode.Move, Operands: [Register, var src] })
            {
                if (src is Register srcReg && state.TryGetValue(srcReg.Number, out var copied))
                    produced = copied;
                else if (src is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } gmem)
                {
                    var va = unchecked((ulong)gmem.Addend);
                    var mUsage = app.LibCpp2IlContext.GetMethodGlobalByAddress(va);
                    if (mUsage is { IsValid: true } && app.ResolveContextForMethod(mUsage) is { } mCtx)
                        produced = mCtx;
                    else
                    {
                        var tUsage = app.LibCpp2IlContext.GetRawTypeGlobalByAddress(va);
                        if (tUsage is { Type: LibCpp2IL.MetadataUsageType.TypeInfo, IsValid: true }
                            && app.ResolveIl2CppType(tUsage.AsType()) is { } tCtx)
                            produced = tCtx;
                    }
                }
                else if (src is MemoryOperand { Base: Register baseReg, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem
                    && state.TryGetValue(baseReg.Number, out var baseVal))
                {
                    if (baseVal is MethodAnalysisContext mi && mem.Addend is 0 or 8)
                    {
                        if (!mi.IsAbstract && mi is not ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }
                            && mi is not OpenGenericSharedMethodAnalysisContext)
                            produced = new FuncPtr(mi);
                    }
                    else if (baseVal is MethodAnalysisContext mi2 && mem.Addend == klassOffset && mi2.DeclaringType != null)
                    {
                        produced = mi2.DeclaringType;
                    }
                    else if (baseVal is TypeAnalysisContext ownerType && mem.Addend == rgctxOffset)
                    {
                        produced = new RgctxBox(ownerType);
                    }
                    else if (baseVal is RgctxBox rgctx && mem.Addend >= 0 && mem.Addend % ptrSize == 0)
                    {
                        var slot = (int)(mem.Addend / ptrSize);
                        if (RgctxResolver.ResolveTypeEntry(rgctx.Owner, slot) is RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } rgMethod })
                            produced = rgMethod;
                    }
                }
            }
            if (ins.Destination is Register dst)
            {
                state.Remove(dst.Number);
                if (produced != null) state[dst.Number] = produced;
            }
            if (ins.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
                foreach (var name in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                    state.Remove(new Register(null, name).Number);
        }
    }

    private sealed class FuncPtr(MethodAnalysisContext m) { internal readonly MethodAnalysisContext Method = m; }
    private sealed class RgctxBox(TypeAnalysisContext t) { internal readonly TypeAnalysisContext Owner = t; }

    internal static void RequireLayout(TypeAnalysisContext type, bool emitted)
        => RequireLayout(type, emitted, false);

    internal static void RequireLayout(TypeAnalysisContext type, bool emitted, bool allowReferences)
    {
        var size = TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes);
        if (size is <= 8 or > 4096)
            throw new DecompilerException("Cannot prove a sequential native value argument layout");
        RequireStorageLayout(type, emitted, allowReferences);
    }

    internal static void RequireStorageLayout(TypeAnalysisContext type, bool emitted, bool allowReferences)
        => RequireLayout(type, emitted, allowReferences, new HashSet<TypeAnalysisContext>());

    // Whole-value managed layout proof for closed generic and/or AutoLayout value types
    // (e.g., KeyValuePair<enum, Ref>, ValueTuple<Ref, int>, MinMaxGradient) used ONLY for whole-value
    // managed transfers (return buffer binding, value argument binding, whole-struct copy,
    // initobj) where individual padding bytes are never observed and field accesses resolve
    // via managed ldfld/stfld rather than raw byte punning.
    internal static bool HasNestedAutoOrGenericLayout(TypeAnalysisContext type)
        => HasNestedAutoOrGenericLayout(type, new HashSet<TypeAnalysisContext>());

    private static bool HasNestedAutoOrGenericLayout(TypeAnalysisContext type, HashSet<TypeAnalysisContext> visited)
    {
        if (!type.IsValueType || type.IsEnumType || !visited.Add(type)) return false;
        if (type is GenericInstanceTypeAnalysisContext) return true;
        if ((type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout) return true;
        return type.Fields.Any(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0
            && f.FieldType.IsValueType && HasNestedAutoOrGenericLayout(f.FieldType, visited));
    }

    internal static bool IsManagedWholeValueLayout(TypeAnalysisContext type)
        => IsManagedWholeValueLayout(type, new HashSet<TypeAnalysisContext>());

    private static bool IsManagedWholeValueLayout(TypeAnalysisContext type, HashSet<TypeAnalysisContext> active)
    {
        if (!type.IsValueType || type.IsEnumType) return false;
        var ptrSize = type.AppContext.Binary.PointerSizeBytes;
        var size = TypeSizes.UnboxedSize(type, ptrSize);
        if (size is <= 8 or > 4096) return false;
        if (type is GenericInstanceTypeAnalysisContext)
            return MetadataValueProof.IsClosedClassToken(type)
                && GenericInstanceFieldLayout.ComputeUnboxedLayout(type, ptrSize) is { } layout && layout.Size == size;
        if (type.GenericParameters.Count == 0
            && ((type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout || HasNestedAutoOrGenericLayout(type))
            && type.BaseType?.FullName == "System.ValueType")
        {
            if (!active.Add(type)) return false;
            try
            {
                var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToArray();
                if (fields.Length == 0) return false;
                var occupied = new bool[size];
                foreach (var f in fields)
                {
                    if (f.Offset < 0) return false;
                    int? w;
                    if (NativeScalarValueLayout.Width(f.FieldType) is { } sw) w = sw;
                    else if (NativeReferenceValueCopies.IsReference(f.FieldType)) w = ptrSize;
                    else if (f.FieldType.IsValueType && TypeSizes.UnboxedSize(f.FieldType, ptrSize) is var u && u > 0)
                    {
                        if (u > 8 && !IsManagedWholeValueLayout(f.FieldType, active)) return false;
                        w = (int)u;
                    }
                    else return false;
                    if (w is null or <= 0 || f.Offset + w.Value > size) return false;
                    for (var b = f.Offset; b < f.Offset + w.Value; b++)
                    {
                        if (occupied[b]) return false;
                        occupied[b] = true;
                    }
                }
                return true;
            }
            finally { active.Remove(type); }
        }
        try
        {
            RequireStorageLayout(type, emitted: false, allowReferences: true);
            return true;
        }
        catch (DecompilerException)
        {
            return false;
        }
    }

    private static (int Size, int Alignment) RequireLayout(TypeAnalysisContext type, bool emitted, bool allowReferences, HashSet<TypeAnalysisContext> active)
    {
        var size = TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes);
        if (!type.IsValueType || type.IsEnumType || type.GenericParameters.Count != 0 || type is GenericInstanceTypeAnalysisContext
            || (type.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout || size is <= 0 or > 4096
            || type.BaseType?.FullName != "System.ValueType")
            throw new DecompilerException("Cannot prove a sequential native value argument layout");
        if (!active.Add(type)) throw new DecompilerException("Native value argument has a recursive field layout");
        try
        {
            var fields = type.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).ToArray();
            var packing = type.Definition is { PackingSizeIsDefault: false } definition ? definition.PackingSize : 0;
            var offset = 0; var alignment = 1;
            foreach (var field in fields)
            {
                int width, naturalAlignment;
                if (NativeScalarValueLayout.Width(field.FieldType) is { } scalarWidth)
                    width = naturalAlignment = scalarWidth;
                else if (allowReferences && NativeReferenceValueCopies.IsReference(field.FieldType))
                    width = naturalAlignment = type.AppContext.Binary.PointerSizeBytes;
                else if (field.FieldType.IsValueType && field.FieldType is not ReferencedTypeAnalysisContext)
                    (width, naturalAlignment) = RequireLayout(field.FieldType, emitted, allowReferences, active);
                else
                    throw new DecompilerException("Native value argument contains references or unknown field storage");
                var fieldAlignment = packing == 0 ? naturalAlignment : Math.Min(naturalAlignment, (int)packing);
                alignment = Math.Max(alignment, fieldAlignment);
                offset = (offset + fieldAlignment - 1) & -fieldAlignment;
                if (field.Offset != offset) throw new DecompilerException("Native value argument field offsets differ from its layout");
                offset += width;
            }
            if (fields.Length == 0 || ((offset + alignment - 1) & -alignment) != size)
                throw new DecompilerException("Native value argument size differs from its field layout");
            if (!emitted) return ((int)size, alignment);
            var managed = type.GetExtraData<TypeDefinition>("AsmResolverType");
            if (managed == null || !managed.IsSequentialLayout || managed.BaseType?.FullName != "System.ValueType"
                || (managed.ClassLayout?.PackingSize ?? 0) != packing || managed.ClassLayout is { ClassSize: > 0 } layout && layout.ClassSize != size)
                throw new DecompilerException("Cannot prove emitted native value argument storage");
            var declared = managed.Fields.Where(field => !field.IsStatic).ToArray();
            if (declared.Length != fields.Length) throw new DecompilerException("Native value argument fields differ from emitted fields");
            for (var index = 0; index < fields.Length; index++)
            {
                var field = fields[index].GetExtraData<FieldDefinition>("AsmResolverField");
                if (field == null || !ReferenceEquals(declared[index], field) || field.DeclaringType != managed
                    || field.Signature?.FieldType.FullName != fields[index].FieldType.ToTypeSignature().FullName)
                    throw new DecompilerException("Native value argument field types or order differ from emitted fields");
            }
            return ((int)size, alignment);
        }
        finally { active.Remove(type); }
    }
}
