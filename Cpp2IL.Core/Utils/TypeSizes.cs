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
}
