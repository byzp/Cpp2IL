namespace Cpp2IL.Core.Model.Contexts;

// Ephemeral analysis adapter for recovering an open generic method definition
// from its unique shared all-reference native body without mutating
// Il2CppMethodDefinition.MethodPointer, openDefinition.UnderlyingPointer,
// or ApplicationAnalysisContext.MethodsByAddress.
internal sealed class OpenGenericSharedMethodAnalysisContext : MethodAnalysisContext
{
    private readonly ulong _sharedBodyPointer;

    internal MethodAnalysisContext OpenDefinition { get; }

    public override ulong UnderlyingPointer => _sharedBodyPointer;

    internal OpenGenericSharedMethodAnalysisContext(MethodAnalysisContext openDefinition, ulong sharedBodyPointer)
        : base(openDefinition)
    {
        OpenDefinition = openDefinition;
        _sharedBodyPointer = sharedBodyPointer;

        // Mirror pre-registered metadata descriptors needed during recovery and IL generation.
        CopyExtraDataIfPresent(openDefinition, "AsmResolverMethod");
        CopyExtraDataIfPresent(openDefinition, "NativeReturnBufferMethod");
        CopyExtraDataIfPresent(openDefinition, "NativeReturnBufferUnavailable");
    }

    private void CopyExtraDataIfPresent(MethodAnalysisContext source, string key)
    {
        if (source.GetExtraData<object>(key) is { } value)
            PutExtraData(key, value);
    }
}
