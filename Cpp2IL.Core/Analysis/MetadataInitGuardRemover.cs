using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Compatibility entry points for the former metadata-guard removal pass.
/// Runtime metadata initialization can allocate strings, publish cached values,
/// fail, and impose memory ordering. A recognized call name and an absolute
/// store do not prove that its guarded region is disposable.
/// </summary>
public static class MetadataInitGuardRemover
{
    // Preserve unproven protocols, including their bypass paths and SSA values.
    // Specialized class-initialization recovery retains the initializer itself
    // and proves its complete region before using Excise below.
    public static void Run(MethodAnalysisContext method) { }

    public static void Run(ISILControlFlowGraph cfg, long initialisedFlagOffset) { }

    public static void RunRgctx(MethodAnalysisContext method) { }

    // An initializer returns the initialized value, not its slot address; the
    // pre-v27 method initializer instead takes an index and returns void.
    public static void RewriteUnguardedInits(MethodAnalysisContext method) { }

    internal static void Excise(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, HashSet<Block> region) =>
        AnalysisHelpers.ExciseRegion(cfg, guard, initEntry, merge, region);
}
