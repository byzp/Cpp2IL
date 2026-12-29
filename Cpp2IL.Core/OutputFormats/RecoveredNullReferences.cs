using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.Semantics;

namespace Cpp2IL.Core.OutputFormats;

// ILSpy can synthesize Unsafe.NullRef for null managed pointers even when the
// target framework has no such API. Use the portable reference DLL's exact
// null pointer operation, retaining reads, writes and ref reassignments.
internal sealed class RecoveredNullReferences : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var call in root.DescendantsAndSelf.OfType<InvocationExpression>())
        {
            if (call.Target is not MemberReferenceExpression
                { MemberName: "NullRef", TypeArguments.Count: 1, Target: TypeReferenceExpression target } member
                || call.Arguments.Count != 0 || call.GetResolveResult() is InvocationResolveResult
                || target.Type.GetResolveResult() is not TypeResolveResult { Type.FullName: "System.Runtime.CompilerServices.Unsafe" }) continue;
            AstType scope = new MemberType(new SimpleType("global"), "Cpp2ILInjected") { IsDoubleColon = true };
            scope = new MemberType(scope, "NativeReferenceStorage");
            member.Target = new TypeReferenceExpression(scope);
            member.MemberName = "NullReference";
        }
        foreach (var cast in root.DescendantsAndSelf.OfType<CastExpression>())
        {
            if (cast.Expression is not NullReferenceExpression
                || cast.Annotation<Conv>() is not { Argument: LdNull, IsLifted: false, CheckForOverflow: false } conversion
                || conversion.TargetType is not (ICSharpCode.Decompiler.IL.PrimitiveType.I or ICSharpCode.Decompiler.IL.PrimitiveType.U)
                || !(cast.Type is ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveType { Keyword: "nint" or "nuint" }
                    || cast.Type.GetResolveResult() is TypeResolveResult { Type.FullName: "System.IntPtr" or "System.UIntPtr" })) continue;
            // Older recovered graphs used ldnull followed by conv.i/conv.u for
            // a zero address. Require that exact operation; unbox.any on null
            // and user-defined conversions must retain their failures/effects.
            cast.Expression = new PrimitiveExpression(0);
        }
    }
}
