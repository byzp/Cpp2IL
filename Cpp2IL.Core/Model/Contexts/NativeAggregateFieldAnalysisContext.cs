using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Model.Contexts;

// A complete native aggregate access is storage, not its first scalar field.
// This virtual field is never added to a type or emitted as a member reference.
internal sealed class NativeAggregateFieldAnalysisContext : InjectedFieldAnalysisContext
{
    internal TypeAnalysisContext ValueType { get; }
    internal FieldAnalysisContext? StorageField { get; }

    private NativeAggregateFieldAnalysisContext(TypeAnalysisContext valueType, FieldAnalysisContext? storageField)
        : base("__native_value128", valueType, storageField?.Attributes ?? FieldAttributes.Public,
            storageField?.DeclaringType ?? valueType, storageField?.Offset ?? 0)
    {
        ValueType = valueType;
        StorageField = storageField;
    }

    internal static NativeAggregateFieldAnalysisContext Create(TypeAnalysisContext valueType, FieldAnalysisContext? storageField = null)
    {
        if (!valueType.IsValueType || valueType.IsEnumType || valueType.GenericParameters.Count != 0
            || TypeSizes.UnboxedSize(valueType, valueType.AppContext.Binary.PointerSizeBytes) != 16)
            throw new DecompilerException("Cannot prove a complete native 128-bit value type");
        var fields = valueType.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).OrderBy(field => field.Offset).ToArray();
        if (fields.Length != 4 || fields.Where((field, index) => field.Offset != index * 4
            || field.FieldType.FullName is not ("System.Int32" or "System.UInt32" or "System.Single")).Any())
            throw new DecompilerException("Cannot prove four adjacent reference-free native dword fields");
        return new NativeAggregateFieldAnalysisContext(valueType, storageField);
    }

    internal void RequireManagedLayout()
    {
        var type = ValueType.GetExtraData<TypeDefinition>("AsmResolverType");
        if (type == null || type.BaseType?.FullName != "System.ValueType" || type.ClassLayout is { ClassSize: not (0 or 16) })
            throw new DecompilerException("Cannot prove the emitted native aggregate storage size");
        var native = ValueType.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).OrderBy(field => field.Offset).ToArray();
        var managed = type.Fields.Where(field => !field.IsStatic).ToArray();
        if (managed.Length != native.Length || !type.IsSequentialLayout && !type.IsExplicitLayout)
            throw new DecompilerException("Cannot prove the emitted native aggregate layout");
        for (var index = 0; index < native.Length; index++)
        {
            var field = native[index].GetExtraData<FieldDefinition>("AsmResolverField");
            if (field == null || field.DeclaringType != type || field.Signature?.FieldType.FullName != native[index].FieldType.FullName
                || (type.IsExplicitLayout ? field.FieldOffset != native[index].Offset : !ReferenceEquals(managed[index], field)))
                throw new DecompilerException("Native aggregate fields do not match the emitted managed storage");
        }
    }
}
