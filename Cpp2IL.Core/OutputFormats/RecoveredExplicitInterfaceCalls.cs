using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// C# cannot directly name an explicit interface implementation. Keep direct
// calls direct by sharing its body with a private, nonvirtual method. Casting
// the receiver to its interface would dispatch to a derived reimplementation.
internal sealed class RecoveredExplicitInterfaceCalls : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var owner in root.DescendantsAndSelf.OfType<TypeDeclaration>().ToArray())
        {
            if (owner.ClassType != ClassType.Class) continue;
            var directMethods = new HashSet<IMethod>(owner.Descendants.OfType<InvocationExpression>()
                .Where(call => SelfTarget(call.Target) && call.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() == owner)
                .Select(call => call.GetSymbol()).OfType<IMethod>());
            var directProperties = new HashSet<IProperty>(owner.Descendants.OfType<Expression>()
                .Where(expression => SelfTarget(expression) && expression.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() == owner)
                .Select(expression => expression.GetSymbol()).OfType<IProperty>());
            var methods = new Dictionary<IMethod, string>();
            var properties = new Dictionary<IProperty, string>();
            var names = new HashSet<string>(owner.Members.OfType<EntityDeclaration>().Select(member => member.Name));
            names.UnionWith(owner.TypeParameters.Select(parameter => parameter.Name));
            names.UnionWith(owner.Descendants.OfType<IdentifierExpression>().Select(identifier => identifier.Identifier));
            names.UnionWith(owner.Descendants.OfType<MemberReferenceExpression>().Select(member => member.MemberName));
            names.Add(owner.Name);
            var ordinal = 0;
            string Name()
            {
                string name;
                do name = "Cpp2ILExplicitImplementation_" + ordinal++; while (!names.Add(name));
                return name;
            }

            foreach (var method in owner.Members.OfType<MethodDeclaration>().ToArray())
            {
                if (method.PrivateImplementationType == null || method.GetSymbol() is not IMethod symbol
                    || !directMethods.Contains(symbol)
                    || method.Attributes.Count != 0
                    || !Supported(symbol, method.Modifiers) || method.ReturnType == null
                    || method.Parameters.Any(parameter => parameter.Name == null)
                    || method.Body is not { } methodBody
                    || !SupportedBody(methodBody)) continue;
                var name = Name();
                var alias = new MethodDeclaration
                {
                    Name = name, ReturnType = method.ReturnType.Clone(),
                    Modifiers = Modifiers.Private | (method.Modifiers & Modifiers.Unsafe),
                    Body = (BlockStatement)methodBody.Clone(),
                };
                foreach (var parameter in method.Parameters) alias.Parameters.Add(parameter.Clone());
                var call = new InvocationExpression(new MemberReferenceExpression(new ThisReferenceExpression(), name));
                foreach (var parameter in method.Parameters) call.Arguments.Add(ParameterValue(parameter));
                method.Body = new BlockStatement(symbol.ReturnType.Kind == TypeKind.Void
                    ? new ExpressionStatement(call) : new ReturnStatement(call));
                methods.Add(symbol, name);
                owner.Members.Add(alias);
            }

            foreach (var property in owner.Members.OfType<PropertyDeclaration>().ToArray())
            {
                if (property.PrivateImplementationType == null || property.Setter != null
                    || property.GetSymbol() is not IProperty { Getter: { } getter } symbol
                    || !directProperties.Contains(symbol) && !directMethods.Contains(getter)
                    || !Supported(getter, property.Modifiers) || property.ReturnType == null
                    || property.ExpressionBody == null && property.Getter?.Body == null
                    || !SupportedBody((AstNode?)property.ExpressionBody ?? property.Getter!.Body!)) continue;
                var name = Name();
                var alias = new MethodDeclaration
                {
                    Name = name, ReturnType = property.ReturnType.Clone(),
                    Modifiers = Modifiers.Private | (property.Modifiers & Modifiers.Unsafe),
                    Body = property.Getter?.Body is { } body ? (BlockStatement)body.Clone()
                        : new BlockStatement(new ReturnStatement(property.ExpressionBody!.Clone())),
                };
                var call = new InvocationExpression(new MemberReferenceExpression(new ThisReferenceExpression(), name));
                if (property.ExpressionBody != null) property.ExpressionBody = call;
                else property.Getter!.Body = new BlockStatement(new ReturnStatement(call));
                properties.Add(symbol, name);
                methods.Add(getter, name);
                owner.Members.Add(alias);
            }

            foreach (var expression in owner.Descendants.OfType<Expression>().ToArray())
            {
                if (expression.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() != owner) continue;
                if (expression is InvocationExpression invocation && invocation.GetSymbol() is IMethod method
                    && SelfTarget(invocation.Target)
                    && methods.TryGetValue(method, out var methodName))
                {
                    switch (invocation.Target)
                    {
                        case IdentifierExpression: invocation.Target = new MemberReferenceExpression(new ThisReferenceExpression(), methodName); break;
                        case MemberReferenceExpression member: member.MemberName = methodName; break;
                    }
                }
                else if (SelfTarget(expression) && expression.GetSymbol() is IProperty property && properties.TryGetValue(property, out var propertyName))
                {
                    Expression? target = expression switch
                    {
                        IdentifierExpression => new MemberReferenceExpression(new ThisReferenceExpression(), propertyName),
                        MemberReferenceExpression { Target: { } receiver } => new MemberReferenceExpression(receiver.Clone(), propertyName),
                        _ => null,
                    };
                    if (target != null) expression.ReplaceWith(new InvocationExpression(target));
                }
            }
        }
    }

    // Body-only helpers cannot reproduce method entry synchronization/security
    // or compiler-supplied caller identity in a moved body.
    private static bool Supported(IMethod method, Modifiers modifiers) => method.IsExplicitInterfaceImplementation
        && !method.IsStatic && !method.IsAbstract && method.TypeParameters.Count == 0
        && !method.GetAttributes().Any()
        && method.ReturnType.Kind != TypeKind.ByReference && (modifiers & Modifiers.Async) == 0;

    private static bool SupportedBody(AstNode body) => !body.DescendantsAndSelf.OfType<YieldReturnStatement>().Any()
        && !body.DescendantsAndSelf.OfType<InvocationExpression>().Any(call => call.GetSymbol() is IMethod method
            && method.Parameters.Any(parameter => parameter.GetAttributes().Any(attribute => attribute.AttributeType.FullName == "System.Runtime.CompilerServices.CallerMemberNameAttribute")));

    private static bool SelfTarget(Expression? target) => target is IdentifierExpression
        || target is MemberReferenceExpression { Target: { } receiver } && Self(receiver);

    private static bool Self(Expression receiver) => receiver switch
    {
        ThisReferenceExpression => true,
        ParenthesizedExpression { Expression: { } inner } => Self(inner),
        _ => false,
    };

    private static Expression ParameterValue(ParameterDeclaration parameter) => parameter.ParameterModifier switch
    {
        ReferenceKind.Ref => new DirectionExpression(FieldDirection.Ref, new IdentifierExpression(parameter.Name!)),
        ReferenceKind.Out => new DirectionExpression(FieldDirection.Out, new IdentifierExpression(parameter.Name!)),
        ReferenceKind.In => new DirectionExpression(FieldDirection.In, new IdentifierExpression(parameter.Name!)),
        _ => new IdentifierExpression(parameter.Name!),
    };
}
