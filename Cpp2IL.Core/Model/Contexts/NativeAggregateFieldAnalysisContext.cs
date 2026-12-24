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
    internal bool IsManagedWholeValue { get; }

    private NativeAggregateFieldAnalysisContext(TypeAnalysisContext valueType, FieldAnalysisContext? storageField, bool isManagedWholeValue = false)
        : base("__native_value128", valueType, storageField?.Attributes ?? FieldAttributes.Public,
            storageField?.DeclaringType ?? valueType, storageField?.Offset ?? 0)
    {
        ValueType = valueType;
        StorageField = storageField;
        IsManagedWholeValue = isManagedWholeValue;
    }

    internal static NativeAggregateFieldAnalysisContext Create(TypeAnalysisContext valueType, FieldAnalysisContext? storageField = null)
    {
        if (!valueType.IsValueType || valueType.IsEnumType || valueType.GenericParameters.Count != 0
            || TypeSizes.UnboxedSize(valueType, valueType.AppContext.Binary.PointerSizeBytes) != 16)
            throw new DecompilerException("Cannot prove a complete native 128-bit value type");
        NativeScalarValueLayout.RequireAggregateLayout(valueType, false);
        return new NativeAggregateFieldAnalysisContext(valueType, storageField, false);
    }

    // Whole-value managed 16-byte struct transfer (never bit-punned or lane-extracted):
    // supports padded, closed-generic, AutoLayout, and reference-bearing 16B structs
    // (e.g. Nullable<TimeSpan>, ReadOnlySpan<byte>, UniTask+Awaiter) via verifiable ldfld/stfld/ldobj/stobj.
    internal static NativeAggregateFieldAnalysisContext CreateWholeValue(TypeAnalysisContext valueType, FieldAnalysisContext? storageField = null)
    {
        var ptrSize = valueType.AppContext.Binary.PointerSizeBytes;
        if (!valueType.IsValueType || valueType.IsEnumType || valueType.GenericParameters.Count != 0
            || TypeSizes.UnboxedSize(valueType, ptrSize) != 16)
            throw new DecompilerException("Cannot prove a complete native 128-bit value type");
        if (!NativeStackValueArguments.IsManagedWholeValueLayout(valueType))
            NativeStackValueArguments.RequireStorageLayout(valueType, false, true);
        return new NativeAggregateFieldAnalysisContext(valueType, storageField, true);
    }

    internal void RequireManagedLayout()
    {
        if (IsManagedWholeValue)
        {
            if (ValueType is GenericInstanceTypeAnalysisContext || NativeStackValueArguments.HasNestedAutoOrGenericLayout(ValueType))
            {
                if (!NativeStackValueArguments.IsManagedWholeValueLayout(ValueType))
                    throw new DecompilerException("Cannot prove a managed whole-value 128-bit struct layout");
            }
            else
            {
                NativeStackValueArguments.RequireStorageLayout(ValueType, true, true);
            }
            return;
        }
        NativeScalarValueLayout.RequireAggregateLayout(ValueType, true);
    }
}
