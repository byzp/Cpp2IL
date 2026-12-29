using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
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
    }
}
