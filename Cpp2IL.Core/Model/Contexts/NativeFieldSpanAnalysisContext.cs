using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;

namespace Cpp2IL.Core.Model.Contexts;

// A native word aliases two actual dword fields. It is not an extra managed
// field and must never be emitted as a member reference with the word's type.
internal sealed class NativeFieldSpanAnalysisContext : InjectedFieldAnalysisContext
{
    internal FieldAnalysisContext First { get; }
    internal FieldAnalysisContext Second { get; }
    internal bool FloatingRead { get; }

    private NativeFieldSpanAnalysisContext(FieldAnalysisContext first, FieldAnalysisContext second, bool floatingRead)
        : base(first.Name + "__word64", floatingRead ? first.AppContext.SystemTypes.SystemDoubleType : first.AppContext.SystemTypes.SystemUInt64Type,
            FieldAttributes.Public, first.DeclaringType, first.Offset)
    {
        First = first; Second = second; FloatingRead = floatingRead;
    }

    internal static NativeFieldSpanAnalysisContext Create(FieldAnalysisContext first, bool floatingRead)
    {
        var owner = first.DeclaringType;
        if (!owner.IsValueType || owner.GenericParameters.Count != 0 || first.IsStatic || Width(first.FieldType) != 4)
            throw new DecompilerException("Cannot prove a value-type dword field span");
        var fields = owner.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).ToArray();
        var second = fields.SingleOrDefault(field => field.Offset == first.Offset + 4 && Width(field.FieldType) == 4);
        if (second == null || fields.Any(field => !ReferenceEquals(field, first) && !ReferenceEquals(field, second)
            && field.Offset < first.Offset + 8 && (Width(field.FieldType) is not { } size || field.Offset + size > first.Offset)))
            throw new DecompilerException("Cannot prove two non-overlapping adjacent dword fields");
        return new NativeFieldSpanAnalysisContext(first, second, floatingRead);
    }

    internal void RequireManagedLayout()
    {
        var first = First.GetExtraData<FieldDefinition>("AsmResolverField");
        var second = Second.GetExtraData<FieldDefinition>("AsmResolverField");
        var type = first?.DeclaringType;
        if (type == null || second?.DeclaringType != type || type.BaseType?.FullName != "System.ValueType")
            throw new DecompilerException("Cannot prove the managed type of a native field span");
        if (type.IsExplicitLayout)
        {
            if (first!.FieldOffset != First.Offset || second!.FieldOffset != Second.Offset)
                throw new DecompilerException("Native field span offsets do not match the managed explicit layout");
        }
        else if (type.IsSequentialLayout)
        {
            var fields = type.Fields.Where(field => !field.IsStatic).ToArray();
            var index = System.Array.IndexOf(fields, first!);
            if (index < 0 || index + 1 >= fields.Length || !ReferenceEquals(fields[index + 1], second))
                throw new DecompilerException("Native field span is not adjacent in the managed sequential layout");
        }
        else
            throw new DecompilerException("Cannot prove an automatic managed field layout for a native word span");
    }

    internal static int? Width(TypeAnalysisContext type) => type is PointerTypeAnalysisContext
        || type.FullName is "System.IntPtr" or "System.UIntPtr" ? type.AppContext.Binary.PointerSizeBytes
        : type.IsEnumType && type.EnumUnderlyingType is { } underlying ? Width(underlying) : type.FullName switch
    {
        "System.Boolean" or "System.Byte" or "System.SByte" => 1,
        "System.Char" or "System.Int16" or "System.UInt16" => 2,
        "System.Int32" or "System.UInt32" or "System.Single" => 4,
        "System.Int64" or "System.UInt64" or "System.Double" => 8,
        _ => type.IsValueType ? null : type.AppContext.Binary.PointerSizeBytes,
    };
}
