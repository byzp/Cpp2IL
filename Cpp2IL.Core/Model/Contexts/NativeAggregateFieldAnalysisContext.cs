using System.Reflection;
using Cpp2IL.Core.Analysis;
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
        NativeScalarValueLayout.RequireAggregateLayout(valueType, false);
        return new NativeAggregateFieldAnalysisContext(valueType, storageField);
    }

    internal void RequireManagedLayout()
    {
        NativeScalarValueLayout.RequireAggregateLayout(ValueType, true);
    }
}
