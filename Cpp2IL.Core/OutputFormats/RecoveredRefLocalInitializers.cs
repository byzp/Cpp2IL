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
                if (variable.Initializer is not (null or DefaultValueExpression) || variable.GetILVariable() is not
                    { InitialValueIsInitialized: true, Type: ByReferenceType }) continue;
                if (declaration.Variables.Count == 1 && DoesNotEscape(variable, declaration)) declaration.Modifiers |= Modifiers.Scoped;
                var elementType = (ComposedType)referenceType.Clone();
                elementType.HasRefSpecifier = false;
                elementType.HasReadOnlySpecifier = false;
                var scope = new MemberType(new SimpleType("global"), "Cpp2ILInjected") { IsDoubleColon = true };
                var helper = new MemberType(scope, "NativeReferenceStorage");
                variable.Initializer = new DirectionExpression(FieldDirection.Ref,
                    new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(helper), "NullReference", elementType)));
            }
        }
    }

    private static bool DoesNotEscape(VariableInitializer variable, VariableDeclarationStatement declaration)
    {
        var owner = declaration.Ancestors.OfType<EntityDeclaration>().FirstOrDefault();
        if (owner == null) return false;
        foreach (var identifier in owner.Descendants.OfType<IdentifierExpression>().Where(identifier => identifier.Identifier == variable.Name))
        {
            AstNode expression = identifier;
            while (expression.Parent is ParenthesizedExpression parentheses) expression = parentheses;
            if (expression.Parent is DirectionExpression or UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf }) return false;
        }
        return true;
    }
}
