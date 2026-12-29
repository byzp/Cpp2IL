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
            if (owner.ClassType is not (ClassType.Class or ClassType.Struct)) continue;
            var directMethods = new HashSet<IMember>(owner.Descendants.OfType<InvocationExpression>()
                .Where(call => SelfTarget(call.Target) && call.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() == owner)
                .Select(call => call.GetSymbol()).OfType<IMethod>().Select(method => method.MemberDefinition));
            var directProperties = new HashSet<IMember>(owner.Descendants.OfType<Expression>()
                .Where(expression => SelfTarget(expression) && expression.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() == owner)
                .Select(expression => expression.GetSymbol()).OfType<IProperty>().Select(property => property.MemberDefinition));
            var methods = new Dictionary<IMember, string>();
            var properties = new Dictionary<IMember, string>();
            var names = new HashSet<string>(owner.Members.OfType<EntityDeclaration>().Select(member => member.Name));
            names.UnionWith(owner.TypeParameters.Select(parameter => parameter.Name));
            names.UnionWith(owner.Descendants.OfType<TypeParameterDeclaration>().Select(parameter => parameter.Name));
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
                    || !directMethods.Contains(symbol.MemberDefinition)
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
                foreach (var parameter in method.TypeParameters) alias.TypeParameters.Add((TypeParameterDeclaration)parameter.Clone());
                foreach (var parameter in symbol.TypeParameters)
                {
                    var constraint = new Constraint { TypeParameter = new SimpleType(parameter.Name) };
                    if (parameter.HasUnmanagedConstraint) constraint.BaseTypes.Add(new PrimitiveType("unmanaged"));
                    else if (parameter.HasValueTypeConstraint) constraint.BaseTypes.Add(new PrimitiveType("struct"));
                    else if (parameter.HasReferenceTypeConstraint) constraint.BaseTypes.Add(new PrimitiveType("class"));
                    foreach (var type in parameter.DirectBaseTypes.Where(type => type.FullName is not ("System.Object" or "System.ValueType")))
                        constraint.BaseTypes.Add(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(type));
                    if (parameter.HasDefaultConstructorConstraint && !parameter.HasValueTypeConstraint && !parameter.HasUnmanagedConstraint) constraint.BaseTypes.Add(new PrimitiveType("new"));
                    if (constraint.BaseTypes.Count != 0) alias.Constraints.Add(constraint);
                }
                var target = new MemberReferenceExpression(new ThisReferenceExpression(), name);
                foreach (var parameter in method.TypeParameters) target.TypeArguments.Add(new SimpleType(parameter.Name));
                var call = new InvocationExpression(target);
                foreach (var parameter in method.Parameters) call.Arguments.Add(ParameterValue(parameter));
                method.Body = new BlockStatement(symbol.ReturnType.Kind == TypeKind.Void
                    ? new ExpressionStatement(call) : new ReturnStatement(call));
                methods.Add(symbol.MemberDefinition, name);
                owner.Members.Add(alias);
            }

            foreach (var property in owner.Members.OfType<PropertyDeclaration>().ToArray())
            {
                if (property.PrivateImplementationType == null || property.Setter != null
                    || property.GetSymbol() is not IProperty { Getter: { } getter } symbol
                    || !directProperties.Contains(symbol.MemberDefinition) && !directMethods.Contains(getter.MemberDefinition)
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
                properties.Add(symbol.MemberDefinition, name);
                methods.Add(getter.MemberDefinition, name);
                owner.Members.Add(alias);
            }

            foreach (var expression in owner.Descendants.OfType<Expression>().ToArray())
            {
                if (expression.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() != owner) continue;
                if (expression is InvocationExpression invocation && invocation.GetSymbol() is IMethod method
                    && SelfTarget(invocation.Target)
                    && methods.TryGetValue(method.MemberDefinition, out var methodName))
                {
                    switch (invocation.Target)
                    {
                        case IdentifierExpression identifier:
                            var target = new MemberReferenceExpression(new ThisReferenceExpression(), methodName);
                            foreach (var argument in identifier.TypeArguments) target.TypeArguments.Add(argument.Clone());
                            invocation.Target = target;
                            break;
                        case MemberReferenceExpression member: member.MemberName = methodName; break;
                    }
                }
                else if (SelfTarget(expression) && expression.GetSymbol() is IProperty property && properties.TryGetValue(property.MemberDefinition, out var propertyName))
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
        && !method.IsStatic && !method.IsAbstract && method.TypeParameters.All(parameter => !parameter.AllowsRefLikeType)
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
