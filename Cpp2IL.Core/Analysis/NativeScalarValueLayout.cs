using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.PE;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Analysis;

// The MSVC value-type argument ABI passes complete 1/2/4/8-byte values in a
// register. Copy their field bits, not a numeric conversion or a boxed object.
internal static class NativeScalarValueLayout
{
    internal sealed record AutoLayoutField(FieldAnalysisContext Field, TypeAnalysisContext InstantiatedType, int NativeOffset, int WidthBytes);
    internal sealed record AutoLayoutFieldPlan(int SizeBytes, AutoLayoutField[] Fields, bool[] DefinedBytes);

    internal static int? RegisterWidth(TypeAnalysisContext value) => CopyWidth(value, false);

    // ABI width in bits for passing/returning a small scalar value type in a Windows x64 register,
    // including multi-field AutoLayout scalar structs (e.g. System.ValueTuple<T1, T2>) that are
    // marshaled field-by-field rather than via raw ldobj/ldind byte punning.
    internal static int? AbiRegisterWidth(TypeAnalysisContext value) =>
        RegisterWidth(value) ?? (TryGetAutoLayoutFieldPlan(value, false, out var plan) ? plan.SizeBytes * 8 : (int?)null);

    // Proves a field-by-field marshaling plan for closed multi-field (or single-field) AutoLayout
    // value types whose instance fields are all public scalars/enums/pointers (no GC references)
    // and whose IL2CPP sequential size is 1, 2, 4, or 8 bytes (e.g. System.ValueTuple<bool, int>).
    // Because CoreCLR may reorder AutoLayout fields, callers MUST use ldfld/stfld via this plan
    // and NEVER raw ldobj/ldind punning.
    internal static bool TryGetAutoLayoutFieldPlan(TypeAnalysisContext value, bool requireEmitted, out AutoLayoutFieldPlan plan)
    {
        plan = null!;
        if (value.AppContext.Binary is not PE { is32Bit: false } || value.AppContext.InstructionSet is not X86InstructionSet
            || !value.IsValueType || value.IsEnumType || Width(value) != null
            || value.FullName is "System.IntPtr" or "System.UIntPtr")
            return false;

        var generic = value as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? value;
        if (generic == null && definition.GenericParameters.Count != 0)
            return false;
        if ((definition.Attributes & Reflection.TypeAttributes.LayoutMask) != Reflection.TypeAttributes.AutoLayout)
            return false;

        var managed = definition.GetExtraData<TypeDefinition>("AsmResolverType");
        if (requireEmitted && (managed == null || !managed.IsAutoLayout || managed.BaseType?.FullName != "System.ValueType"))
            return false;

        var fields = definition.Fields.Where(f => !f.IsStatic && (f.Attributes & Reflection.FieldAttributes.Literal) == 0).ToArray();
        var emitted = managed?.Fields.Where(f => !f.IsStatic).ToArray() ?? [];
        if (fields.Length == 0 || requireEmitted && fields.Length != emitted.Length)
            return false;

        var nativePacking = definition.Definition is { PackingSizeIsDefault: false } native ? native.PackingSize : 0;
        var managedPacking = managed?.ClassLayout?.PackingSize ?? 0;
        if (requireEmitted && nativePacking != managedPacking || nativePacking is not (0 or 1 or 2 or 4 or 8))
            return false;

        var planned = new List<AutoLayoutField>(fields.Length);
        var bytes = new bool[8];
        var offset = 0;
        var alignment = 1;

        for (var i = 0; i < fields.Length; i++)
        {
            var original = fields[i];
            if ((original.Attributes & Reflection.FieldAttributes.FieldAccessMask) != Reflection.FieldAttributes.Public)
                return false;
            var instType = generic == null ? original.FieldType : GenericInstantiation.Instantiate(original.FieldType, generic.GenericArguments, []);
            if (Width(instType) is not { } fieldWidth)
                return false;
            var fieldDef = original.GetExtraData<FieldDefinition>("AsmResolverField");
            if (requireEmitted && (fieldDef == null || !ReferenceEquals(emitted[i], fieldDef) || fieldDef.DeclaringType != managed))
                return false;

            var fieldAlign = nativePacking == 0 ? fieldWidth : Math.Min(fieldWidth, (int)nativePacking);
            alignment = Math.Max(alignment, fieldAlign);
            offset = (offset + fieldAlign - 1) & -fieldAlign;
            if (generic == null && original.Offset != offset)
                return false;
            if (offset + fieldWidth > 8)
                return false;

            for (var b = 0; b < fieldWidth; b++)
                bytes[offset + b] = true;

            var fieldContext = generic == null ? original : new ConcreteGenericFieldAnalysisContext(original, generic);
            planned.Add(new AutoLayoutField(fieldContext, instType, offset, fieldWidth));
            offset += fieldWidth;
        }

        var size = (offset + alignment - 1) & -alignment;
        if (size is not (1 or 2 or 4 or 8))
            return false;
        if (requireEmitted && managed?.ClassLayout is { ClassSize: > 0 } layout && layout.ClassSize != size)
            return false;
        var nativeSize = TypeSizes.UnboxedSize(value, value.AppContext.Binary.PointerSizeBytes);
        if (nativeSize != 0 && nativeSize != size)
            return false;

        plan = new AutoLayoutFieldPlan(size, planned.ToArray(), bytes.Take(size).ToArray());
        return true;
    }

    // A byte range has independent initialization proof. Preserve padding
    // from that storage; loading the value does not access its static state.
    internal static int? MemoryWidth(TypeAnalysisContext value) => CopyWidth(value, true);

    private static int? CopyWidth(TypeAnalysisContext value, bool fromMemory)
    {
        if (value.AppContext.Binary is not PE { is32Bit: false } || value.AppContext.InstructionSet is not X86InstructionSet
            || !value.IsValueType || value.IsEnumType || NativeFieldSpanAnalysisContext.Width(value) != null
            || value.FullName is "System.IntPtr" or "System.UIntPtr")
            return null;
        try
        {
            var bytes = RequireLayout(value, 1, fromMemory);
            RequireLayout(value, bytes, fromMemory);
            return bytes * 8;
        }
        catch (DecompilerException)
        {
            return null;
        }
    }

    internal static int? Width(TypeAnalysisContext type) => type is PointerTypeAnalysisContext
        || type.FullName is "System.IntPtr" or "System.UIntPtr" ? type.AppContext.Binary.PointerSizeBytes
        : type.IsEnumType && type.EnumUnderlyingType is { } underlying ? Width(underlying) : type.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Char" or "System.Int16" or "System.UInt16" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            _ => null,
        };

    internal static int RequireCopy(TypeAnalysisContext value, int copiedBytes) => RequireLayout(value, copiedBytes, false);

    internal static bool TryProveDefinedRange(TypeAnalysisContext value, int startByte, int byteCount, out int totalSize)
    {
        totalSize = 0;
        try
        {
            var layout = ProveLayout(value, new HashSet<string>(), 0);
            if (layout.Size is not (1 or 2 or 4 or 8) || startByte < 0 || byteCount <= 0 || startByte + byteCount > layout.Size)
                return false;
            for (var b = startByte; b < startByte + byteCount; b++)
                if (!layout.Bytes[b]) return false;
            totalSize = layout.Size;
            return true;
        }
        catch (DecompilerException)
        {
            return false;
        }
    }

    internal static void RequireAggregateLayout(TypeAnalysisContext value, bool emitted)
    {
        var layout = ProveLayout(value, new HashSet<string>(), 0, 16, emitted);
        if (layout.Size != 16 || layout.Bytes.Any(initialized => !initialized))
            throw new DecompilerException("Cannot prove all copied native aggregate bytes");
    }

    private static int RequireLayout(TypeAnalysisContext value, int copiedBytes, bool fromMemory)
    {
        var layout = ProveLayout(value, new HashSet<string>(), 0);
        if (layout.Size is not (1 or 2 or 4 or 8) || copiedBytes <= 0 || copiedBytes > layout.Size
            || !fromMemory && layout.Bytes.Take(copiedBytes).Any(initialized => !initialized))
            throw new DecompilerException("Cannot prove all copied native scalar value bytes");
        return layout.Size;
    }

    private sealed class Layout(int size, int alignment, bool[] bytes)
    {
        internal int Size { get; } = size;
        internal int Alignment { get; } = alignment;
        internal bool[] Bytes { get; } = bytes;
    }

    private static Layout ProveLayout(TypeAnalysisContext value, HashSet<string> path, int depth,
        int maximumSize = 8, bool emitted = true)
    {
        var identity = value.DeclaringAssembly.Name + "|" + value.FullName;
        if (depth > 64 || !path.Add(identity))
            throw new DecompilerException("Cannot prove a recursive native scalar value layout");
        try { return ProveFields(value, path, depth, maximumSize, emitted); }
        finally { path.Remove(identity); }
    }

    private static Layout ProveFields(TypeAnalysisContext value, HashSet<string> path, int depth, int maximumSize, bool requireEmitted)
    {
        var generic = value as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? value;
        var layoutKind = definition.Attributes & Reflection.TypeAttributes.LayoutMask;
        var explicitLayout = layoutKind == Reflection.TypeAttributes.ExplicitLayout;
        var autoLayout = layoutKind == Reflection.TypeAttributes.AutoLayout;
        if (!value.IsValueType || value.IsEnumType
            || generic == null && definition.GenericParameters.Count != 0
            || layoutKind is not (Reflection.TypeAttributes.SequentialLayout or Reflection.TypeAttributes.ExplicitLayout or Reflection.TypeAttributes.AutoLayout)
            || (explicitLayout || autoLayout) && generic != null)
            throw new DecompilerException("Cannot prove a native scalar value layout");
        var managed = definition.GetExtraData<TypeDefinition>("AsmResolverType");
        if (requireEmitted && (managed == null
            || (explicitLayout ? !managed.IsExplicitLayout : autoLayout ? !managed.IsAutoLayout : !managed.IsSequentialLayout)
            || managed.BaseType?.FullName != "System.ValueType"))
            throw new DecompilerException("Cannot prove the emitted scalar value layout");
        var fields = definition.Fields.Where(field => !field.IsStatic && (field.Attributes & Reflection.FieldAttributes.Literal) == 0).ToArray();
        var emitted = managed?.Fields.Where(field => !field.IsStatic).ToArray() ?? [];
        if (autoLayout && fields.Length != 1)
            throw new DecompilerException("Cannot prove a native scalar value layout");
        if (fields.Length == 0 || requireEmitted && fields.Length != emitted.Length)
            throw new DecompilerException("Native scalar fields differ from emitted fields");
        // The packing bits are unused when metadata selects the default. Match
        // the same effective packing that the assembly builder emits.
        var nativePacking = definition.Definition is { PackingSizeIsDefault: false } native ? native.PackingSize : 0;
        var managedPacking = managed?.ClassLayout?.PackingSize ?? 0;
        if (autoLayout && (nativePacking != 0 || requireEmitted && managedPacking != 0))
            throw new DecompilerException("Cannot prove a native scalar value layout");
        if (requireEmitted && nativePacking != managedPacking || nativePacking is not (0 or 1 or 2 or 4 or 8 or 16 or 32 or 64 or 128))
            throw new DecompilerException("Native scalar packing differs from emitted packing");
        var bytes = new bool[maximumSize]; var offset = 0; var extent = 0; var alignment = 1;
        for (var index = 0; index < fields.Length; index++)
        {
            var original = fields[index];
            var type = generic == null ? original.FieldType : GenericInstantiation.Instantiate(original.FieldType, generic.GenericArguments, []);
            // Nested values contribute their actual alignment and occupied
            // bytes. Their size alone would over-align pairs of dwords, and
            // treating their padding as data would expose undefined ABI bits.
            var fieldLayout = Width(type) is { } scalarWidth
                ? new Layout(scalarWidth, scalarWidth, Enumerable.Repeat(true, scalarWidth).ToArray())
                : ProveLayout(type, path, depth + 1, maximumSize, requireEmitted);
            var width = fieldLayout.Size;
            var field = original.GetExtraData<FieldDefinition>("AsmResolverField");
            if (requireEmitted && (field == null || !ReferenceEquals(emitted[index], field) || field.DeclaringType != managed
                || field.Signature?.FieldType.FullName != original.FieldType.ToTypeSignature().FullName))
                throw new DecompilerException("Native scalar field types or order differ from emitted fields");
            var fieldAlignment = nativePacking == 0 ? fieldLayout.Alignment : Math.Min(fieldLayout.Alignment, (int)nativePacking);
            alignment = Math.Max(alignment, fieldAlignment);
            offset = explicitLayout ? original.Offset : (offset + fieldAlignment - 1) & -fieldAlignment;
            if (explicitLayout && (offset < 0 || requireEmitted && field!.FieldOffset != offset))
                throw new DecompilerException("Native scalar field offsets differ from emitted explicit layout");
            if (generic == null && original.Offset != offset)
                throw new DecompilerException("Native scalar field offsets differ from sequential layout");
            if ((long)offset + width > bytes.Length)
                throw new DecompilerException("Native value is not a scalar register argument");
            for (var current = 0; current < width; current++) bytes[offset + current] |= fieldLayout.Bytes[current];
            offset += width;
            extent = Math.Max(extent, offset);
        }
        // Overlapping reference-free explicit fields describe the same bytes.
        // The extent, rather than the sum of the field widths, is their size.
        var size = (extent + alignment - 1) & -alignment;
        if (size <= 0 || size > maximumSize
            || requireEmitted && managed?.ClassLayout is { ClassSize: > 0 } layout && layout.ClassSize != size)
            throw new DecompilerException("Cannot prove all copied native scalar value bytes");
        var nativeSize = TypeSizes.UnboxedSize(value, value.AppContext.Binary.PointerSizeBytes);
        if (nativeSize != 0 && nativeSize != size)
            throw new DecompilerException("Native scalar value size differs from emitted layout");
        return new Layout(size, alignment, bytes.Take(size).ToArray());
    }
}
