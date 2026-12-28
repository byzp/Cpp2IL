using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Model.Contexts;

// A narrow or differently interpreted native access still addresses the real
// field. Its scalar access type must not replace the emitted field definition.
internal sealed class NativeScalarFieldAccessAnalysisContext : InjectedFieldAnalysisContext
{
    internal FieldAnalysisContext Storage { get; }
    internal int WidthBytes { get; }
    internal int ByteOffset { get; }
    internal bool ClearUpper32 { get; }
    internal IReadOnlyList<FieldAnalysisContext> FieldPath { get; }
    internal bool IsManagedReferenceLeaf => ByteOffset == 0 && FieldPath.Count > 0
        && NativeReferenceValueCopies.IsReference(FieldPath[^1].FieldType);

    private NativeScalarFieldAccessAnalysisContext(FieldAnalysisContext storage, TypeAnalysisContext accessType, int widthBytes, int byteOffset, bool clearUpper32,
        IReadOnlyList<FieldAnalysisContext>? fieldPath = null, int? nativeOffset = null)
        : base(storage.Name + "__native" + widthBytes * 8 + ((nativeOffset ?? byteOffset) == 0 ? "" : "_at" + (nativeOffset ?? byteOffset)), accessType, storage.Attributes, storage.DeclaringType, storage.Offset + (nativeOffset ?? byteOffset))
    {
        Storage = storage;
        WidthBytes = widthBytes;
        ByteOffset = byteOffset;
        ClearUpper32 = clearUpper32;
        FieldPath = fieldPath ?? [];
    }

    internal static NativeScalarFieldAccessAnalysisContext Create(FieldAnalysisContext storage, MemoryOperand memory, int byteOffset = 0)
    {
        var system = storage.AppContext.SystemTypes;
        var type = (memory.WidthBits, memory.IsFloatingPoint, memory.SignExtend) switch
        {
            (8, false, false) => system.SystemByteType,
            (8, false, true) => system.SystemSByteType,
            (16, false, false) => system.SystemUInt16Type,
            (16, false, true) => system.SystemInt16Type,
            (32, false, false) => system.SystemUInt32Type,
            (32, false, true) => system.SystemInt32Type,
            (64, false, _) => system.SystemUInt64Type,
            (32, true, _) => system.SystemSingleType,
            (64, true, _) => system.SystemDoubleType,
            _ => throw new DecompilerException("Cannot represent the native scalar field access width"),
        };
        return new NativeScalarFieldAccessAnalysisContext(storage, type, memory.WidthBits / 8, byteOffset, memory.ClearUpper32);
    }

    internal static NativeScalarFieldAccessAnalysisContext CreateInteriorAddress(FieldAnalysisContext storage, int byteOffset)
    {
        var ptrSize = storage.AppContext.Binary.PointerSizeBytes;
        var size = TypeSizes.UnboxedSize(storage.FieldType, ptrSize);
        if (byteOffset < 0 || size is <= 0 or > 4096 || byteOffset >= size)
            throw new DecompilerException("Native scalar field slice exceeds its storage");

        var path = new List<FieldAnalysisContext>();
        var value = storage.FieldType;
        var offset = byteOffset;
        while (path.Count < 16 && NativeScalarValueLayout.Width(value) == null && !NativeReferenceValueCopies.IsReference(value))
        {
            if (TryMatchContainingField(value, offset, 1, ptrSize, out var matchedField, out var matchedOffset))
            {
                path.Add(matchedField);
                offset -= matchedOffset;
                value = matchedField.FieldType;
                if (offset == 0)
                    break;
            }
            else
            {
                // Fall back to byte-offset scalar slice for raw non-reference sequential structs.
                return CreateSlice(storage, new MemoryOperand { WidthBits = 8 }, byteOffset);
            }
        }
        if (path.Count > 0 && offset == 0)
        {
            var leafType = path[^1].FieldType;
            var leafWidth = NativeScalarValueLayout.Width(leafType)
                ?? (NativeReferenceValueCopies.IsReference(leafType) ? ptrSize
                    : (int)System.Math.Min(ptrSize, System.Math.Max(1, TypeSizes.UnboxedSize(leafType, ptrSize))));
            return new NativeScalarFieldAccessAnalysisContext(storage, leafType, leafWidth, 0, false, path, byteOffset);
        }
        return CreateSlice(storage, new MemoryOperand { WidthBits = 8 }, byteOffset);
    }

    internal static NativeScalarFieldAccessAnalysisContext CreateSlice(FieldAnalysisContext storage, MemoryOperand memory, int byteOffset)
    {
        var ptrSize = storage.AppContext.Binary.PointerSizeBytes;
        var size = TypeSizes.UnboxedSize(storage.FieldType, ptrSize);
        var width = memory.WidthBits / 8;
        if (memory.WidthBits is not (8 or 16 or 32 or 64) || byteOffset < 0 || size is <= 0 or > 4096
            || (long)byteOffset + width > size)
            throw new DecompilerException($"Native scalar field slice exceeds its storage: {storage.DeclaringType.FullName}.{storage.Name}, offset {byteOffset}, width {width}, size {size}");
        var useManagedFieldPath = NativeReferenceValueCopies.ContainsReferences(storage.FieldType)
            || storage.FieldType is GenericInstanceTypeAnalysisContext
            || (size > 8 && NativeStackValueArguments.HasNestedAutoOrGenericLayout(storage.FieldType));
        if (useManagedFieldPath)
        {
            // Managed fields containing references, closed generics, or AutoLayout structs
            // can be reordered by the CLR. Follow actual fields via verifiable ldflda/ldfld/stfld
            // instead of adding native offsets to the containing value.
            var path = new List<FieldAnalysisContext>();
            var value = storage.FieldType; var offset = byteOffset;
            while (NativeScalarValueLayout.Width(value) == null && !NativeReferenceValueCopies.IsReference(value))
            {
                if (!TryMatchContainingField(value, offset, width, ptrSize, out var field, out var fieldOffset))
                    throw new DecompilerException("Cannot recover a native scalar slice across managed reference fields");
                path.Add(field); offset -= fieldOffset; value = field.FieldType;
            }
            if (NativeReferenceValueCopies.IsReference(value))
            {
                if (offset != 0 || width != ptrSize || memory.IsFloatingPoint)
                    throw new DecompilerException("Cannot recover a native scalar slice across managed reference fields");
                return new NativeScalarFieldAccessAnalysisContext(storage, value, width, 0, memory.ClearUpper32, path, byteOffset);
            }
            if (offset != 0 || width > NativeScalarValueLayout.Width(value))
                throw new DecompilerException("Cannot recover an interior native scalar slice within managed reference storage");
            var access = Create(storage, memory);
            return new NativeScalarFieldAccessAnalysisContext(storage, access.FieldType, width, 0, memory.ClearUpper32, path, byteOffset);
        }
        // A sized sequential value may declare one scalar at its start and
        // reserve trailing storage (as a compiler fixed buffer does). Access
        // that declared scalar through its field, without treating the rest
        // of the reserved bytes as defined scalar fields.
        if (byteOffset == 0 && size > 8 && storage.FieldType.Definition is { ClassSizeIsDefault: false }
            && (storage.FieldType.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.SequentialLayout
            && storage.FieldType.BaseType?.FullName == "System.ValueType"
            && storage.FieldType.GetExtraData<AsmResolver.DotNet.TypeDefinition>("AsmResolverType") is
                { IsSequentialLayout: true, ClassLayout: { } sizedLayout } managed && sizedLayout.ClassSize == size
            && managed.BaseType?.FullName == "System.ValueType"
            && storage.FieldType.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).ToArray() is
                [{ Offset: 0 } first] && NativeScalarValueLayout.Width(first.FieldType) is { } firstWidth && width <= firstWidth
            && first.GetExtraData<AsmResolver.DotNet.FieldDefinition>("AsmResolverField") is { } emitted
            && emitted.DeclaringType == managed && managed.Fields.Where(field => !field.IsStatic).ToArray() is [var declared]
            && ReferenceEquals(declared, emitted)
            && emitted.Signature?.FieldType.FullName == first.FieldType.FullName)
        {
            var access = Create(storage, memory);
            return new NativeScalarFieldAccessAnalysisContext(storage, access.FieldType, width, 0, memory.ClearUpper32, [first], byteOffset);
        }
        if (NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(storage.FieldType, true, out var autoPlan))
        {
            var matched = autoPlan.Fields.Where(f => f.NativeOffset == byteOffset && f.WidthBytes == width).ToArray();
            if (matched.Length == 1)
            {
                var access = Create(storage, memory);
                return new NativeScalarFieldAccessAnalysisContext(storage, access.FieldType, width, 0, memory.ClearUpper32, [matched[0].Field], byteOffset);
            }
        }
        if (size > 8)
            NativeStackValueArguments.RequireLayout(storage.FieldType, true);
        else if (!NativeScalarValueLayout.TryProveDefinedRange(storage.FieldType, byteOffset, width, out _))
            NativeScalarValueLayout.RequireCopy(storage.FieldType, byteOffset + width);
        var defined = new bool[(int)size];
        Mark(storage.FieldType, 0);
        if (Enumerable.Range(byteOffset, width).Any(offset => !defined[offset]))
            throw new DecompilerException("Native scalar field slice observes undefined padding");
        return Create(storage, memory, byteOffset);

        void Mark(TypeAnalysisContext value, int start)
        {
            if (NativeScalarValueLayout.Width(value) is { } scalar)
            {
                for (var offset = start; offset < start + scalar; offset++) defined[offset] = true;
                return;
            }
            foreach (var field in value.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0))
                Mark(field.FieldType, start + field.Offset);
        }
    }

    private static bool TryMatchContainingField(TypeAnalysisContext value, int offset, int width, int ptrSize,
        out FieldAnalysisContext matchedField, out int matchedOffset)
    {
        matchedField = null!;
        matchedOffset = 0;
        if (value is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)
                || !GenericInstanceFieldLayout.TryCollectFieldsInRange(git, offset, offset + width, out var rangeFields)
                || rangeFields.Count != 1)
                return false;
            var (f, fOff, fSize) = rangeFields[0];
            if (fOff > offset || (long)offset + width > fOff + fSize) return false;
            matchedField = f;
            matchedOffset = checked((int)fOff);
            return true;
        }
        if (NativeStackValueArguments.HasNestedAutoOrGenericLayout(value))
        {
            if (!NativeStackValueArguments.IsManagedWholeValueLayout(value))
            {
                // A single-field 8-byte AutoLayout struct holding one managed reference at offset 0
                // (e.g. TaskAwaiter / single-ref wrapper) has a layout-independent managed leaf field.
                var singleRefFields = value.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToArray();
                if (!(singleRefFields.Length == 1 && singleRefFields[0].Offset == 0 && offset == 0 && width == ptrSize
                    && TypeSizes.UnboxedSize(value, ptrSize) == ptrSize
                    && NativeReferenceValueCopies.IsReference(singleRefFields[0].FieldType)))
                    return false;
            }
        }
        else
        {
            NativeStackValueArguments.RequireStorageLayout(value, true, true);
        }
        var fields = value.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0
            && field.Offset >= 0 && field.Offset <= offset
            && FieldWidth(field.FieldType, ptrSize) is { } bytes && bytes > 0
            && (long)offset + width <= (long)field.Offset + bytes).ToArray();
        if (fields.Length != 1) return false;
        matchedField = fields[0];
        matchedOffset = fields[0].Offset;
        return true;

        static long? FieldWidth(TypeAnalysisContext type, int pointerSize) => NativeScalarValueLayout.Width(type)
            ?? (NativeReferenceValueCopies.IsReference(type) ? pointerSize
                : TypeSizes.UnboxedSize(type, pointerSize));
    }
}
