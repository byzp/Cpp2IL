using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Analysis;

// A native field snapshot uses named managed storage, so CLR generic field
// reordering is harmless. Prove the entire native layout and each emitted
// field identity without treating the managed value as a raw byte buffer.
internal static class NativeSymbolicValueLayout
{
    internal sealed record Field(FieldAnalysisContext Context, long Offset, long Size);
    internal sealed record Layout(long Size, long Alignment, Field[] Fields);

    internal static Layout Require(TypeAnalysisContext type)
        => Require(type, new HashSet<TypeAnalysisContext>(), 0);

    private static Layout Require(TypeAnalysisContext type, HashSet<TypeAnalysisContext> path, int depth)
    {
        var generic = type as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? type;
        var kind = definition.Attributes & TypeAttributes.LayoutMask;
        if (!type.IsValueType || type.IsEnumType || depth > 64 || !MetadataValueProof.IsClosedClassToken(type)
            || generic == null && definition.GenericParameters.Count != 0
            || generic != null && generic.GenericArguments.Count != definition.GenericParameters.Count
            || kind is not (TypeAttributes.SequentialLayout or TypeAttributes.AutoLayout)
            || definition.BaseType?.FullName != "System.ValueType" || !path.Add(type))
            throw new DecompilerException("Cannot prove a closed symbolic native value layout");
        try
        {
            var managed = definition.GetExtraData<TypeDefinition>("AsmResolverType");
            var packing = definition.Definition is { PackingSizeIsDefault: false } original ? original.PackingSize : 0;
            if (managed == null || managed.BaseType?.FullName != "System.ValueType"
                || (kind == TypeAttributes.SequentialLayout ? !managed.IsSequentialLayout : !managed.IsAutoLayout)
                || (managed.ClassLayout?.PackingSize ?? 0) != packing || packing is not (0 or 1 or 2 or 4 or 8 or 16 or 32 or 64 or 128)
                || managed.GenericParameters.Count != definition.GenericParameters.Count)
                throw new DecompilerException("Symbolic native value storage differs from emitted layout");
            var fields = definition.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).ToArray();
            var emitted = managed.Fields.Where(field => !field.IsStatic).ToArray();
            if (fields.Length == 0 || fields.Length != emitted.Length)
                throw new DecompilerException("Symbolic native value fields differ from emitted fields");
            var result = new List<Field>(fields.Length);
            long offset = 0, alignment = 1;
            var pointerSize = type.AppContext.Binary.PointerSizeBytes;
            for (var index = 0; index < fields.Length; index++)
            {
                var field = fields[index];
                if (field.GetExtraData<FieldDefinition>("AsmResolverField") is not { } descriptor
                    || !ReferenceEquals(descriptor, emitted[index]) || descriptor.DeclaringType != managed || descriptor.Name != field.Name
                    || !SignatureComparer.Default.Equals(descriptor.Signature?.FieldType, field.FieldType.ToTypeSignature()))
                    throw new DecompilerException("Symbolic native field types, scope or order differ from emitted fields");
                var instantiated = generic == null ? field.FieldType
                    : GenericInstantiation.Instantiate(field.FieldType, generic.GenericArguments, []);
                long size, naturalAlignment;
                if (NativeScalarValueLayout.Width(instantiated) is { } scalar)
                    size = naturalAlignment = scalar;
                else if (NativeReferenceValueCopies.IsReference(instantiated) && MetadataValueProof.IsClosedClassToken(instantiated))
                    size = naturalAlignment = pointerSize;
                else
                {
                    var nested = Require(instantiated, path, depth + 1);
                    size = nested.Size; naturalAlignment = nested.Alignment;
                }
                var fieldAlignment = packing == 0 ? naturalAlignment : Math.Min(naturalAlignment, packing);
                alignment = Math.Max(alignment, fieldAlignment);
                offset = checked((offset + fieldAlignment - 1) & -fieldAlignment);
                if (generic == null && field.Offset != offset || offset > 4096 || size <= 0 || offset + size > 4096)
                    throw new DecompilerException("Symbolic native field offsets or extent are unproven");
                var context = generic == null ? field : new ConcreteGenericFieldAnalysisContext(field, generic, checked((int)offset));
                result.Add(new Field(context, offset, size));
                offset = checked(offset + size);
            }
            var total = checked((offset + alignment - 1) & -alignment);
            if (TypeSizes.UnboxedSize(type, pointerSize) != total
                || managed.ClassLayout is { ClassSize: > 0 } layout && layout.ClassSize != total)
                throw new DecompilerException("Symbolic native value size differs from its field layout");
            return new Layout(total, alignment, result.ToArray());
        }
        finally { path.Remove(type); }
    }

    internal static bool Matches(Layout layout, FieldReference reference)
    {
        var target = reference.Field;
        while (target is ConcreteGenericFieldAnalysisContext concrete) target = concrete.BaseFieldContext;
        return layout.Fields.Any(field =>
        {
            var source = field.Context;
            while (source is ConcreteGenericFieldAnalysisContext concrete) source = concrete.BaseFieldContext;
            return ReferenceEquals(source, target) && field.Offset == reference.Offset
                && NativeMethodInfoDispatchRecovery.SameType(field.Context.DeclaringType, reference.Field.DeclaringType)
                && NativeMethodInfoDispatchRecovery.SameType(field.Context.FieldType, reference.Field.FieldType);
        });
    }
}
