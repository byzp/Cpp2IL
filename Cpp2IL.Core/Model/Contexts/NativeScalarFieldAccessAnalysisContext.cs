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

    private NativeScalarFieldAccessAnalysisContext(FieldAnalysisContext storage, TypeAnalysisContext accessType, int widthBytes, int byteOffset, bool clearUpper32)
        : base(storage.Name + "__native" + widthBytes * 8 + (byteOffset == 0 ? "" : "_at" + byteOffset), accessType, storage.Attributes, storage.DeclaringType, storage.Offset + byteOffset)
    {
        Storage = storage;
        WidthBytes = widthBytes;
        ByteOffset = byteOffset;
        ClearUpper32 = clearUpper32;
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
        if (size > 8)
            NativeStackValueArguments.RequireLayout(storage.FieldType, true);
        else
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
}
