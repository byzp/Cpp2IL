using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// ILSpy can generate a value-returning forwarding statement for a ref-returning
// explicit interface implementation. Keep the returned storage as an alias.
internal sealed class RecoveredRefReturns : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var method in root.DescendantsAndSelf.OfType<MethodDeclaration>())
        {
            if (method.PrivateImplementationType == null
                || method.ReturnType is not ComposedType { HasRefSpecifier: true }
                || method.Body is not { } body) continue;
            foreach (var statement in body.Statements.OfType<ReturnStatement>())
            {
                if (statement.Expression is not InvocationExpression invocation
                    || invocation.GetSymbol() is not IMethod { ReturnType: ByReferenceType }
                    && !GeneratedForwarder(method, invocation)) continue;
                statement.Expression = new DirectionExpression(FieldDirection.Ref, invocation.Detach());
            }
        }
    }

    // ILSpy's MethodImpl forwarders have no symbol annotations. Resolve their
    // exact sibling declaration rather than treating every invocation as a ref.
    private static bool GeneratedForwarder(MethodDeclaration method, InvocationExpression invocation)
    {
        if (method.GetSymbol() != null || invocation.GetSymbol() != null
            || method.Parent is not TypeDeclaration owner
            || method.Body!.Statements.Count(statement => statement is not EmptyStatement) != 1
            || invocation.Target is not MemberReferenceExpression { Target: ThisReferenceExpression } target
            || invocation.Arguments.Count != method.Parameters.Count
            || !target.TypeArguments.Select(type => type is SimpleType simple ? simple.Identifier : null)
                .SequenceEqual(method.TypeParameters.Select(parameter => parameter.Name))) return false;
        var declarations = owner.Members.OfType<MethodDeclaration>().Where(candidate => candidate.Name == target.MemberName
            && candidate.PrivateImplementationType == null
            && candidate.GetSymbol() is IMethod { IsStatic: false, ReturnType: ByReferenceType }
            && candidate.ReturnType.Match(method.ReturnType).Success
            && candidate.TypeParameters.Count == method.TypeParameters.Count
            && candidate.Parameters.Count == method.Parameters.Count
            && candidate.Parameters.Zip(method.Parameters, (a, b) => a.Type is { } type && b.Type != null && type.Match(b.Type).Success
                && a.ParameterModifier == b.ParameterModifier).All(equal => equal)).ToArray();
        if (declarations.Length != 1) return false;
        return invocation.Arguments.Zip(method.Parameters, (argument, parameter) => parameter.ParameterModifier switch
        {
            ReferenceKind.Ref or ReferenceKind.RefReadOnly => argument is DirectionExpression { FieldDirection: FieldDirection.Ref, Expression: IdentifierExpression identifier }
                && identifier.Identifier == parameter.Name,
            ReferenceKind.Out => argument is DirectionExpression { FieldDirection: FieldDirection.Out, Expression: IdentifierExpression identifier }
                && identifier.Identifier == parameter.Name,
            ReferenceKind.In => argument is DirectionExpression { FieldDirection: FieldDirection.In, Expression: IdentifierExpression identifier }
                && identifier.Identifier == parameter.Name,
            ReferenceKind.None => argument is IdentifierExpression identifier && identifier.Identifier == parameter.Name,
            _ => false,
        }).All(equal => equal);
    }
}
