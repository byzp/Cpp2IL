using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

public static class TypeSizes
{
    // Unboxed size of a value type, so the metadata's boxed size - the two pointer fields in the header. 0 if we
    // don't know (no definition, e.g. an open generic). For closed generic value types (e.g. KeyValuePair<K,V>,
    // ValueTuple<T1,T2>), compute the exact sequential IL2CPP unboxed size from instantiated fields.
    public static long UnboxedSize(TypeAnalysisContext type, int pointerSize)
    {
        var header = 2L * pointerSize;

        if (type.Definition?.RawSizes is { instance_size: var boxed } && boxed > header)
            return boxed - header;

        if (type is GenericInstanceTypeAnalysisContext { IsValueType: true }
            && GenericInstanceFieldLayout.ComputeUnboxedLayout(type, pointerSize) is { } computed)
            return computed.Size;

        return 0;
    }

    // Caller-scoped unboxed size: inside an OpenGenericSharedMethodAnalysisContext (proven all-reference
    // shared instantiation), owned open generic parameters have exact pointer-sized System.Object ABI layout.
    internal static long UnboxedSizeInCaller(TypeAnalysisContext type, int pointerSize, MethodAnalysisContext caller)
    {
        var direct = UnboxedSize(type, pointerSize);
        if (direct > 0) return direct;
        if (caller is OpenGenericSharedMethodAnalysisContext
            && type is GenericInstanceTypeAnalysisContext { IsValueType: true } git
            && MetadataValueProof.IsValidClassTokenInMethod(git, caller))
        {
            var closed = SubstituteOpenParamsWithObject(git, caller.AppContext.SystemTypes.SystemObjectType);
            return UnboxedSize(closed, pointerSize);
        }
        return 0;
    }

    internal static TypeAnalysisContext SubstituteOpenParamsWithObject(TypeAnalysisContext type, TypeAnalysisContext objectType) => type switch
    {
        GenericParameterTypeAnalysisContext => objectType,
        GenericInstanceTypeAnalysisContext git => git.GenericType.MakeGenericInstanceType(
            git.GenericArguments.Select(a => SubstituteOpenParamsWithObject(a, objectType))),
        SzArrayTypeAnalysisContext sz => SubstituteOpenParamsWithObject(sz.ElementType, objectType).MakeSzArrayType(),
        ByRefTypeAnalysisContext br => new ByRefTypeAnalysisContext(SubstituteOpenParamsWithObject(br.ElementType, objectType)),
        _ => type,
    };
}
