using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

//Resolves field offsets on generic types, which are all 0 in the metadata.
public static class GenericInstanceFieldLayout
{
    private sealed class CachedLayout((long Size, long Alignment)? value)
    {
        internal readonly (long Size, long Alignment)? Value = value;
    }

    private static readonly ConditionalWeakTable<TypeAnalysisContext, CachedLayout> LayoutCache64 = new();
    private static readonly ConditionalWeakTable<TypeAnalysisContext, CachedLayout> LayoutCache32 = new();
    public static FieldAnalysisContext? FindFieldAtOffset(TypeAnalysisContext owner, long targetOffset)
    {
        var pointerSize = owner.AppContext.Binary.PointerSizeBytes;
        var offset = owner.IsValueType ? 0L : 2L * pointerSize;
        return FindField(owner, targetOffset, pointerSize, ref offset, [], out _);
    }

    public static bool TryCollectFieldsInRange(TypeAnalysisContext owner, long start, long end,
        out List<(FieldAnalysisContext Field, long Offset, long Size)> result)
    {
        result = [];
        var pointerSize = owner.AppContext.Binary.PointerSizeBytes;
        var offset = owner.IsValueType ? 0L : 2L * pointerSize;
        return CollectFields(owner, start, end, pointerSize, ref offset, [], result);
    }

    private static bool CollectFields(TypeAnalysisContext owner, long start, long end, int pointerSize,
        ref long offset, HashSet<TypeAnalysisContext> visited, List<(FieldAnalysisContext Field, long Offset, long Size)> result)
    {
        var instance = owner as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? owner;
        if (!visited.Add(definition)) return false;

        var baseType = definition.BaseType;
        if (baseType != null)
        {
            if (instance != null)
                baseType = GenericInstantiation.Instantiate(baseType, instance.GenericArguments, []);
            if (!CollectFields(baseType, start, end, pointerSize, ref offset, visited, result))
                return false;
            if (offset % pointerSize != 0)
            {
                if (baseType.IsValueType) return false;
                offset = (offset + pointerSize - 1) & ~(pointerSize - 1);
            }
        }

        foreach (var declaredField in definition.Fields)
        {
            if (declaredField.IsStatic || (declaredField.Attributes & System.Reflection.FieldAttributes.Literal) != 0)
                continue;
            var field = instance == null ? declaredField : new ConcreteGenericFieldAnalysisContext(declaredField, instance);
            if (GetSizeAndAlignment(field.FieldType, pointerSize) is not var (size, alignment))
                return false;
            if (instance != null || definition.GenericParameters.Count > 0)
            {
                offset = (offset + alignment - 1) & ~(alignment - 1);
            }
            else
            {
                if (declaredField.Offset < 0) return false;
                offset = declaredField.Offset;
            }
            if (offset < end && offset + size > start)
            {
                var concrete = instance == null ? declaredField : new ConcreteGenericFieldAnalysisContext(declaredField, instance, (int)offset);
                result.Add((concrete, offset, size));
            }
            offset += size;
        }
        return true;
    }

    public static FieldAnalysisContext? FindStaticFieldAtOffset(TypeAnalysisContext owner, long targetOffset)
    {
        var pointerSize = owner.AppContext.Binary.PointerSizeBytes;
        var instance = owner as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? owner;
        var offset = 0L;
        foreach (var declaredField in definition.Fields)
        {
            if (!declaredField.IsStatic || (declaredField.Attributes & System.Reflection.FieldAttributes.Literal) != 0)
                continue;
            // ThreadStatic fields live in TLS, not in static_fields storage.
            if (declaredField.CustomAttributes?.Any(a => a.Constructor?.DeclaringType?.FullName == "System.ThreadStaticAttribute") == true)
                continue;
            var field = instance == null ? declaredField : new ConcreteGenericFieldAnalysisContext(declaredField, instance);
            if (GetSizeAndAlignment(field.FieldType, pointerSize) is not var (size, alignment))
                return null;
            offset = (offset + alignment - 1) & ~(alignment - 1);
            if (offset == targetOffset)
                return instance == null ? declaredField : new ConcreteGenericFieldAnalysisContext(declaredField, instance, (int)offset);
            offset += size;
        }
        return null;
    }

    private static FieldAnalysisContext? FindField(TypeAnalysisContext owner, long targetOffset, int pointerSize,
        ref long offset, HashSet<TypeAnalysisContext> visited, out bool layoutKnown)
    {
        layoutKnown = false;
        var instance = owner as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? owner;
        if (!visited.Add(definition))
            return null;

        var baseType = definition.BaseType;
        if (baseType != null)
        {
            if (instance != null)
                baseType = GenericInstantiation.Instantiate(baseType, instance.GenericArguments, []);

            var inherited = FindField(baseType, targetOffset, pointerSize, ref offset, visited, out var baseKnown);
            if (inherited != null || !baseKnown)
                return inherited;

            if (offset % pointerSize != 0)
            {
                if (baseType.IsValueType) return null; // avoid guessing value-type base tail padding
                offset = (offset + pointerSize - 1) & ~(pointerSize - 1);
            }
        }

        foreach (var declaredField in definition.Fields)
        {
            if (declaredField.IsStatic)
                continue;

            var field = instance == null ? declaredField : new ConcreteGenericFieldAnalysisContext(declaredField, instance);
            if (GetSizeAndAlignment(field.FieldType, pointerSize) is not var (size, alignment))
                return null;

            if (instance != null || definition.GenericParameters.Count > 0)
            {
                offset = (offset + alignment - 1) & ~(alignment - 1);
            }
            else
            {
                if (field.Offset < offset)
                    return null;
                offset = field.Offset;
            }

            if (offset == targetOffset)
                return instance == null ? declaredField : new ConcreteGenericFieldAnalysisContext(declaredField, instance, (int)offset);

            offset += size;
        }

        layoutKnown = true;
        return null;
    }

    public static (long Size, long Alignment)? ComputeUnboxedLayout(TypeAnalysisContext type, int pointerSize)
    {
        var cache = pointerSize == 8 ? LayoutCache64 : LayoutCache32;
        if (cache.TryGetValue(type, out var cached))
            return cached.Value;
        var computed = ComputeUnboxedLayout(type, pointerSize, []);
        cache.GetValue(type, _ => new CachedLayout(computed));
        return computed;
    }

    private static (long Size, long Alignment)? ComputeUnboxedLayout(TypeAnalysisContext type, int pointerSize, HashSet<TypeAnalysisContext> visited)
    {
        if (!type.IsValueType) return null;
        if (type.IsEnumType && type.EnumUnderlyingType is { } underlying)
            return GetSizeAndAlignment(underlying, pointerSize, visited);
        if (GetPrimitiveSizeAndAlignment(type, pointerSize) is { } prim)
            return prim;

        var instance = type as GenericInstanceTypeAnalysisContext;
        var definition = instance?.GenericType ?? type;
        if (instance == null)
        {
            if (definition.GenericParameters.Count != 0) return null;
            if (definition.Definition?.RawSizes is { instance_size: var boxed } && boxed > 2L * pointerSize)
            {
                var unboxed = boxed - 2L * pointerSize;
                // Compute alignment conservatively from fields if possible.
                var align = ComputeFieldAlignment(definition, null, pointerSize, visited) ?? Math.Min(unboxed, pointerSize);
                return (unboxed, Math.Max(1, align));
            }
            return null;
        }

        // Closed generic value type: reject any open generic parameters.
        if (HasOpenGenericParameter(instance) || !visited.Add(definition))
            return null;
        try
        {
            var packing = definition.Definition is { PackingSizeIsDefault: false } rawDef ? rawDef.PackingSize : 0;
            var offset = 0L;
            var maxAlign = 1L;
            var anyField = false;
            foreach (var declaredField in definition.Fields)
            {
                if (declaredField.IsStatic || (declaredField.Attributes & System.Reflection.FieldAttributes.Literal) != 0)
                    continue;
                anyField = true;
                var instType = GenericInstantiation.Instantiate(declaredField.FieldType, instance.GenericArguments, []);
                if (GetSizeAndAlignment(instType, pointerSize, visited) is not var (size, align))
                    return null;
                var effAlign = packing == 0 ? align : Math.Min(align, packing);
                if (effAlign <= 0) effAlign = 1;
                maxAlign = Math.Max(maxAlign, effAlign);
                offset = (offset + effAlign - 1) & ~(effAlign - 1);
                offset += size;
            }
            if (!anyField) return (1, 1);
            var totalSize = (offset + maxAlign - 1) & ~(maxAlign - 1);
            return totalSize > 0 ? (totalSize, maxAlign) : null;
        }
        finally { visited.Remove(definition); }
    }

    private static long? ComputeFieldAlignment(TypeAnalysisContext definition, GenericInstanceTypeAnalysisContext? instance,
        int pointerSize, HashSet<TypeAnalysisContext> visited)
    {
        if (!visited.Add(definition)) return null;
        try
        {
            var packing = definition.Definition is { PackingSizeIsDefault: false } rawDef ? rawDef.PackingSize : 0;
            var maxAlign = 1L;
            foreach (var f in definition.Fields)
            {
                if (f.IsStatic || (f.Attributes & System.Reflection.FieldAttributes.Literal) != 0) continue;
                var ft = instance == null ? f.FieldType : GenericInstantiation.Instantiate(f.FieldType, instance.GenericArguments, []);
                if (GetSizeAndAlignment(ft, pointerSize, visited) is not var (_, align)) return null;
                var effAlign = packing == 0 ? align : Math.Min(align, packing);
                maxAlign = Math.Max(maxAlign, Math.Max(1, effAlign));
            }
            return maxAlign;
        }
        finally { visited.Remove(definition); }
    }

    private static bool HasOpenGenericParameter(TypeAnalysisContext type) => type switch
    {
        GenericParameterTypeAnalysisContext => true,
        GenericInstanceTypeAnalysisContext git => git.GenericArguments.Any(HasOpenGenericParameter),
        WrappedTypeAnalysisContext w => HasOpenGenericParameter(w.ElementType),
        _ => type.GenericParameters.Count != 0,
    };

    private static (long Size, long Alignment)? GetPrimitiveSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize) =>
        fieldType.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => (1, 1),
            "System.Int16" or "System.UInt16" or "System.Char" => (2, 2),
            "System.Int32" or "System.UInt32" or "System.Single" => (4, 4),
            "System.Int64" or "System.UInt64" or "System.Double" => (8, 8),
            "System.IntPtr" or "System.UIntPtr" => (pointerSize, pointerSize),
            _ => null,
        };

    private static (long Size, long Alignment)? GetSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize)
        => GetSizeAndAlignment(fieldType, pointerSize, []);

    private static (long Size, long Alignment)? GetSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize, HashSet<TypeAnalysisContext> visited)
    {
        if (fieldType is GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext || !fieldType.IsValueType)
            return (pointerSize, pointerSize);

        if (fieldType.IsEnumType && fieldType.Fields.FirstOrDefault(f => !f.IsStatic) is { } underlying)
            return GetSizeAndAlignment(underlying.FieldType, pointerSize, visited);

        if (GetPrimitiveSizeAndAlignment(fieldType, pointerSize) is { } prim)
            return prim;

        return ComputeUnboxedLayout(fieldType, pointerSize, visited);
    }
}
