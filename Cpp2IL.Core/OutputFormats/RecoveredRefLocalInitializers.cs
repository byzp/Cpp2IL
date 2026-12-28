using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// CIL initlocals initializes managed references to null. C# requires an
// initializer even when every path assigns the ref before reading it.
internal sealed class RecoveredRefLocalInitializers : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var declaration in root.DescendantsAndSelf.OfType<VariableDeclarationStatement>())
        {
            if (declaration.Type is not ComposedType { HasRefSpecifier: true } referenceType) continue;
            foreach (var variable in declaration.Variables)
            {
                if (variable.Initializer != null || variable.GetILVariable() is not
                    { InitialValueIsInitialized: true, Type: ByReferenceType }) continue;
                var elementType = (ComposedType)referenceType.Clone();
                elementType.HasRefSpecifier = false;
                elementType.HasReadOnlySpecifier = false;
                var system = new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true };
                var helper = new MemberType(new MemberType(new MemberType(system, "Runtime"), "CompilerServices"), "Unsafe");
                variable.Initializer = new DirectionExpression(FieldDirection.Ref,
                    new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(helper), "NullRef", elementType)));
            }
        }
    }
}
