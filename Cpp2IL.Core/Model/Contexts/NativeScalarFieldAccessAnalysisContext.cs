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

    internal static NativeScalarFieldAccessAnalysisContext CreateSlice(FieldAnalysisContext storage, MemoryOperand memory, int byteOffset)
    {
        var size = TypeSizes.UnboxedSize(storage.FieldType, storage.AppContext.Binary.PointerSizeBytes);
        var width = memory.WidthBits / 8;
        if (memory.WidthBits is not (8 or 16 or 32 or 64) || byteOffset < 0 || size is <= 0 or > 4096
            || (long)byteOffset + width > size)
            throw new DecompilerException("Native scalar field slice exceeds its storage");
        if (NativeReferenceValueCopies.ContainsReferences(storage.FieldType))
        {
            // Managed fields containing references can be reordered by the
            // CLR. Follow actual fields, retaining managed interior references,
            // instead of adding native offsets to the containing value.
            var path = new List<FieldAnalysisContext>();
            var value = storage.FieldType; var offset = byteOffset;
            while (NativeScalarValueLayout.Width(value) == null)
            {
                NativeStackValueArguments.RequireStorageLayout(value, true, true);
                var fields = value.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0
                    && field.Offset <= offset && Width(field.FieldType) is { } bytes && bytes > 0
                    && (long)offset + width <= (long)field.Offset + bytes).ToArray();
                if (fields.Length != 1 || NativeReferenceValueCopies.IsReference(fields[0].FieldType))
                    throw new DecompilerException("Cannot recover a native scalar slice across managed reference fields");
                var field = fields[0]; path.Add(field); offset -= field.Offset; value = field.FieldType;
            }
            if (offset != 0 || width > NativeScalarValueLayout.Width(value))
                throw new DecompilerException("Cannot recover an interior native scalar slice within managed reference storage");
            var access = Create(storage, memory);
            return new NativeScalarFieldAccessAnalysisContext(storage, access.FieldType, width, 0, memory.ClearUpper32, path, byteOffset);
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
        else
            NativeScalarValueLayout.RequireCopy(storage.FieldType, byteOffset + width);
        var defined = new bool[(int)size];
        Mark(storage.FieldType, 0);
        if (Enumerable.Range(byteOffset, width).Any(offset => !defined[offset]))
            throw new DecompilerException("Native scalar field slice observes undefined padding");
        return Create(storage, memory, byteOffset);

        long? Width(TypeAnalysisContext type) => NativeScalarValueLayout.Width(type)
            ?? (NativeReferenceValueCopies.IsReference(type) ? type.AppContext.Binary.PointerSizeBytes
                : TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes));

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
}
