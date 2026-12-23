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
        var calls = graph.Instructions.Where(instruction => instruction.IsCall && instruction.NativeArgumentRegisters == null)
            .Select(instruction => (Call: instruction, Target: Target(instruction, method)))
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
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target!.IsStatic ? 0 : 1);
            if (!target.IsStatic && target.Name == ".ctor" && target.DeclaringType is { IsValueType: true } receiver
                && TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes) > 8
                && NativeReferenceValueCopies.ContainsReferences(receiver) && first > 0 && first - 1 < call.Operands.Count
                && NativeStackReturnBuffers.Address(call.Operands[first - 1], states[call]) is { } receiverStart)
            {
                var receiverSize = TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes);
                if (receiverSize is <= 8 or > 4096 || receiverStart >= 0 || (long)receiverStart + receiverSize > 0)
                    throw new DecompilerException("Cannot prove private native value constructor storage");
                if (receiver is GenericInstanceTypeAnalysisContext)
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
            for (var parameter = 0; parameter < target.Parameters.Count && first + parameter < call.Operands.Count; parameter++)
            {
                var type = target.Parameters[parameter].ParameterType;
                if (!type.IsValueType || NativeScalarValueLayout.Width(type) != null) continue;
                var size = TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes);
                if (size is <= 8 or > 4096 || NativeStackReturnBuffers.Address(call.Operands[first + parameter], states[call]) is not { } start)
                    continue;
                if (start >= 0 || (long)start + size > 0)
                    throw new DecompilerException("Cannot prove a private native value argument copy");
                if (type is GenericInstanceTypeAnalysisContext)
                {
                    if (!IsManagedWholeValueLayout(type)) continue;
                }
                else
                {
                    RequireLayout(type, false, true);
                }
                var region = RegionAt(start, checked((int)size), type);
                arguments[(call, first + parameter)] = region;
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
                        if (index != 0 || instruction.OpCode != OpCode.Move)
                            throw new DecompilerException("Cannot prove a native vector read from value argument storage");
                        RequireCompleteVectorSource(method, instruction);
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

    private static void RequireCompleteVectorSource(MethodAnalysisContext method, ISIL.Instruction store)
    {
        // Scalar XMM writes do not define the other vector lanes. Type recovery
        // alone cannot prove a MOVAPS store captured every original input bit.
        if (store.Operands[1] is Register source)
        {
            var block = method.ControlFlowGraph!.Blocks.Single(candidate => candidate.Instructions.Contains(store));
            for (var index = block.Instructions.IndexOf(store) - 1; index >= 0; index--)
            {
                var previous = block.Instructions[index];
                if (previous.IsCall || previous.OpCode is OpCode.Invalid or OpCode.NotImplemented) break;
                if (previous.Destination is not Register written || written != source) continue;
                if (previous is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { WidthBits: 128 }] }) return;
                break;
            }
        }
        throw new DecompilerException("Cannot prove a complete native vector value copy source");
    }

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
    // (e.g., KeyValuePair<enum, Ref>, ValueTuple<Ref, int>) used ONLY for whole-value
    // managed transfers (return buffer binding, value argument binding, whole-struct copy,
    // initobj) where individual padding bytes are never observed and field accesses resolve
    // via managed ldfld/stfld rather than raw byte punning.
    internal static bool IsManagedWholeValueLayout(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType) return false;
        var ptrSize = type.AppContext.Binary.PointerSizeBytes;
        var size = TypeSizes.UnboxedSize(type, ptrSize);
        if (size is <= 8 or > 4096) return false;
        if (type is GenericInstanceTypeAnalysisContext)
            return MetadataValueProof.IsClosedClassToken(type)
                && GenericInstanceFieldLayout.ComputeUnboxedLayout(type, ptrSize) is { } layout && layout.Size == size;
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
