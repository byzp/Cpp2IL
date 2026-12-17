using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Model.Contexts;

// A narrow or differently interpreted native access still addresses the real
// field. Its scalar access type must not replace the emitted field definition.
internal sealed class NativeScalarFieldAccessAnalysisContext : InjectedFieldAnalysisContext
{
    internal FieldAnalysisContext Storage { get; }
    internal int WidthBytes { get; }

    private NativeScalarFieldAccessAnalysisContext(FieldAnalysisContext storage, TypeAnalysisContext accessType, int widthBytes)
        : base(storage.Name + "__native" + widthBytes * 8, accessType, storage.Attributes, storage.DeclaringType, storage.Offset)
    {
        Storage = storage;
        WidthBytes = widthBytes;
    }

    internal static NativeScalarFieldAccessAnalysisContext Create(FieldAnalysisContext storage, MemoryOperand memory)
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
        return new NativeScalarFieldAccessAnalysisContext(storage, type, memory.WidthBits / 8);
    }
}
