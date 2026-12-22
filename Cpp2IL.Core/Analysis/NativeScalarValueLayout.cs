using System;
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
    internal static int? RegisterWidth(TypeAnalysisContext value) => CopyWidth(value, false);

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

    internal static int? Width(TypeAnalysisContext type) => type.IsEnumType && type.EnumUnderlyingType is { } underlying
        ? Width(underlying) : type.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Char" or "System.Int16" or "System.UInt16" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            _ => null,
        };

    internal static int RequireCopy(TypeAnalysisContext value, int copiedBytes) => RequireLayout(value, copiedBytes, false);

    private static int RequireLayout(TypeAnalysisContext value, int copiedBytes, bool fromMemory)
    {
        var generic = value as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? value;
        var layoutKind = definition.Attributes & Reflection.TypeAttributes.LayoutMask;
        var explicitLayout = layoutKind == Reflection.TypeAttributes.ExplicitLayout;
        if (!value.IsValueType || value.IsEnumType || definition.Definition?.HasCctor == true && !fromMemory
            || generic == null && definition.GenericParameters.Count != 0
            || layoutKind is not (Reflection.TypeAttributes.SequentialLayout or Reflection.TypeAttributes.ExplicitLayout)
            || explicitLayout && generic != null)
            throw new DecompilerException("Cannot prove a native scalar value layout");
        var managed = definition.GetExtraData<TypeDefinition>("AsmResolverType");
        if (managed == null || (explicitLayout ? !managed.IsExplicitLayout : !managed.IsSequentialLayout)
            || managed.BaseType?.FullName != "System.ValueType")
            throw new DecompilerException("Cannot prove the emitted scalar value layout");
        var fields = definition.Fields.Where(field => !field.IsStatic && (field.Attributes & Reflection.FieldAttributes.Literal) == 0).ToArray();
        var emitted = managed.Fields.Where(field => !field.IsStatic).ToArray();
        if (fields.Length == 0 || fields.Length != emitted.Length)
            throw new DecompilerException("Native scalar fields differ from emitted fields");
        // The packing bits are unused when metadata selects the default. Match
        // the same effective packing that the assembly builder emits.
        var nativePacking = definition.Definition is { PackingSizeIsDefault: false } native ? native.PackingSize : 0;
        var managedPacking = managed.ClassLayout?.PackingSize ?? 0;
        if (nativePacking != managedPacking)
            throw new DecompilerException("Native scalar packing differs from emitted packing");
        var bytes = new bool[8]; var offset = 0; var extent = 0; var alignment = 1;
        for (var index = 0; index < fields.Length; index++)
        {
            var original = fields[index];
            var type = generic == null ? original.FieldType : GenericInstantiation.Instantiate(original.FieldType, generic.GenericArguments, []);
            if (Width(type) is not { } width)
                throw new DecompilerException("Native scalar value contains references or unknown fields");
            var field = original.GetExtraData<FieldDefinition>("AsmResolverField");
            if (field == null || !ReferenceEquals(emitted[index], field) || field.DeclaringType != managed
                || field.Signature?.FieldType.FullName != original.FieldType.ToTypeSignature().FullName)
                throw new DecompilerException("Native scalar field types or order differ from emitted fields");
            var fieldAlignment = nativePacking == 0 ? width : Math.Min(width, (int)nativePacking);
            alignment = Math.Max(alignment, fieldAlignment);
            offset = explicitLayout ? original.Offset : (offset + fieldAlignment - 1) & -fieldAlignment;
            if (explicitLayout && (offset < 0 || field.FieldOffset != offset))
                throw new DecompilerException("Native scalar field offsets differ from emitted explicit layout");
            if (generic == null && original.Offset != offset)
                throw new DecompilerException("Native scalar field offsets differ from sequential layout");
            if ((long)offset + width > bytes.Length)
                throw new DecompilerException("Native value is not a scalar register argument");
            for (var current = offset; current < offset + width; current++) bytes[current] = true;
            offset += width;
            extent = Math.Max(extent, offset);
        }
        // Overlapping reference-free explicit fields describe the same bytes.
        // The extent, rather than the sum of the field widths, is their size.
        var size = (extent + alignment - 1) & -alignment;
        if (size is not (1 or 2 or 4 or 8) || copiedBytes <= 0 || copiedBytes > size
            || !fromMemory && bytes.Take(copiedBytes).Any(initialized => !initialized)
            || managed.ClassLayout is { ClassSize: > 0 } layout && layout.ClassSize != size)
            throw new DecompilerException("Cannot prove all copied native scalar value bytes");
        var nativeSize = TypeSizes.UnboxedSize(value, value.AppContext.Binary.PointerSizeBytes);
        if (nativeSize != 0 && nativeSize != size)
            throw new DecompilerException("Native scalar value size differs from emitted layout");
        return size;
    }
}
