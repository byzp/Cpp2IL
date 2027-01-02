using System;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// CLR comparison operators need not have the partner required by C#.
// Their named-method representation must also retain named calls: ILSpy's
// default transform recognizes operator names without checking the flag.
internal sealed class RecoveredOperatorCalls : ReplaceMethodCallsWithOperators
{
    public override void VisitInvocationExpression(InvocationExpression invocation)
    {
        if (invocation.GetSymbol() is IMethod { IsOperator: false } method
            && method.Name.StartsWith("op_", StringComparison.Ordinal))
        {
            foreach (var child in invocation.Children.ToArray()) child.AcceptVisitor(this);
            return;
        }
        base.VisitInvocationExpression(invocation);
    }
}
