using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// Inlined field accesses need not resemble compiler-generated property calls.
// When ILSpy has proved and emitted an automatic property, its hidden backing
// field must be accessed through that same, effect-free property in C#.
internal sealed class RecoveredAutomaticPropertyAccess : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        var visible = new HashSet<IField>(root.DescendantsAndSelf.OfType<VariableInitializer>().Select(variable => variable.GetSymbol()).OfType<IField>());
        var properties = new Dictionary<IField, PropertyDeclaration>();
        foreach (var property in root.DescendantsAndSelf.OfType<PropertyDeclaration>())
        {
            if (property.Getter == null || property.Getter.Body != null || property.Setter?.Body != null
                || property.GetSymbol() is not IProperty { IsAbstract: false } symbol) continue;
            if (symbol.DeclaringTypeDefinition?.IsSealed != true
                && (symbol.Getter?.IsOverridable == true || symbol.Setter?.IsOverridable == true)) continue;
            var fields = symbol.DeclaringTypeDefinition?.Fields.Where(field => field.Name == "<" + symbol.Name + ">k__BackingField").ToArray();
            if (fields is [var field] && !visible.Contains(field)) properties[field] = property;
        }
        foreach (var expression in root.DescendantsAndSelf.OfType<Expression>())
        {
            if (expression.GetSymbol() is not IField field || !properties.TryGetValue(field, out var property)) continue;
            AstNode receiverNode = expression;
            while (receiverNode.Parent is ParenthesizedExpression parentheses && ReferenceEquals(parentheses.Expression, receiverNode))
                receiverNode = parentheses;
            if (receiverNode.Parent is DirectionExpression or UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf }) continue;
            // A value-type property returns a copy. Keep address-bearing member
            // receivers explicit rather than change mutation or aliasing.
            if (field.Type.IsReferenceType != true && receiverNode.Parent is MemberReferenceExpression receiver
                && ReferenceEquals(receiver.Target, receiverNode)) continue;
            switch (expression)
            {
                case IdentifierExpression identifier: identifier.Identifier = property.Name; break;
                case MemberReferenceExpression member: member.MemberName = property.Name; break;
                case NamedExpression named when property.Setter != null: named.Name = property.Name; break;
            }
        }
    }
}
