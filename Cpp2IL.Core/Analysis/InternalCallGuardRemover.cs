using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Compatibility entry point for the former internal-call guard removal pass.
/// A managed declaration does not prove that the native runtime registered its
/// implementation. Preserve lookup, publication, failure paths, and region
/// values until their complete native semantics have been recovered.
/// </summary>
public static class InternalCallGuardRemover
{
    public static void Run(MethodAnalysisContext method) { }
}
