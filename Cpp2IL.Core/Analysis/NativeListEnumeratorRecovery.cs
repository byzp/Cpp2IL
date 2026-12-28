using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Recovers inlined `List<T>.GetEnumerator()` stack initializations and
// `List<T>.Enumerator.get_Current()` field reads back into their public
// managed method calls so private BCL fields (`_list`, `_index`, `_version`,
// `_current`) are never accessed directly in emitted IL/C#.
internal static class NativeListEnumeratorRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph;
        if (cfg == null || method.AppContext.Binary.is32Bit) return false;

        var changed = false;

        // 1. Recover inlined `List<T>.Enumerator.get_Current()` reads:
        //    `Move dst, enumLocal._current` or `Move dst, [enumLocal + 0x10]` -> `Call List<T>.Enumerator.get_Current, dst, &enumLocal`.
        foreach (var block in cfg.Blocks)
        {
            foreach (var ins in block.Instructions)
            {
                if (ins is not { OpCode: OpCode.Move, Operands: [LocalVariable dst, var src] })
                    continue;
                LocalVariable? enumLocal = null;
                GenericInstanceTypeAnalysisContext? enumGit = null;
                if (src is FieldReference { Field: { IsStatic: false, Name: "_current" }, Local: LocalVariable { Type: GenericInstanceTypeAnalysisContext git1 } fLocal }
                    && IsListEnumerator(git1))
                {
                    enumLocal = fLocal;
                    enumGit = git1;
                }
                else if (src is MemoryOperand { Base: LocalVariable { Type: GenericInstanceTypeAnalysisContext git2 } mLocal,
                        Index: null, Scale: 0, Addend: 0x10, WidthBits: 64, IsLocalStorage: false }
                    && IsListEnumerator(git2) && !git2.GenericArguments[0].IsValueType)
                {
                    enumLocal = mLocal;
                    enumGit = git2;
                }
                if (enumLocal == null || enumGit == null) continue;

                var getCurrentBase = enumGit.GenericType.Methods.FirstOrDefault(m => m.Name == "get_Current" && !m.IsStatic && m.Parameters.Count == 0);
                if (getCurrentBase == null) continue;
                var concreteGetCurrent = new ConcreteGenericMethodAnalysisContext(getCurrentBase, enumGit.GenericArguments, []);
                ins.OpCode = OpCode.Call;
                ins.SetOperands(concreteGetCurrent, dst, new AddressOf(enumLocal));
                dst.Type = enumGit.GenericArguments[0];
                changed = true;
            }
        }

        if (changed)
            DeadCodeEliminator.Run(method);

        return NativeCollectionEnumeratorInitialization.Run(method) || changed;
    }

    private static bool IsListEnumerator(GenericInstanceTypeAnalysisContext git) =>
        git.GenericType.FullName == "System.Collections.Generic.List`1+Enumerator" && git.GenericArguments.Count == 1;
}
