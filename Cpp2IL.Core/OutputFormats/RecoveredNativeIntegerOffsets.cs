using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Semantics;

namespace Cpp2IL.Core.OutputFormats;

// ILSpy represents CIL byref addition as Unsafe.AddByteOffset. Its synthesized
// call retains the integer operand's type, although older framework references
// require an explicit conversion to IntPtr for the helper's second parameter.
internal sealed class RecoveredNativeIntegerOffsets : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var call in root.DescendantsAndSelf.OfType<InvocationExpression>().ToArray())
        {
            if (call.Target is not MemberReferenceExpression
                {
                    MemberName: "AddByteOffset",
                    Target: TypeReferenceExpression target,
                }
                || target.Type.GetResolveResult() is not TypeResolveResult
                { Type.FullName: "System.Runtime.CompilerServices.Unsafe" }
                || call.GetResolveResult() is InvocationResolveResult
                || call.Arguments.Count != 2)
                continue;

            var offset = call.Arguments.Last();
            if (offset.GetResolveResult()?.Type.FullName is not ("System.Int32" or "System.Int64"))
                continue;

            // Conversion to the native pointer width preserves CIL add's low
            // bits, including negative offsets. Keep evaluation exactly once.
            offset.ReplaceWith(new UncheckedExpression(new CastExpression(new PrimitiveType("nint"), offset.Clone())));
        }
    }
}
