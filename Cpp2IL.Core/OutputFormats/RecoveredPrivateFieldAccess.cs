using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// Native recovery already provides exact field-storage accessors. Use those
// public methods when an inlined access cannot name a private field in C#.
// A store helper evaluates both operands before addressing the receiver.
internal sealed class RecoveredPrivateFieldAccess : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        if (context?.TypeSystem.MainModule.MetadataFile is not { } image) return;
        var proven = new Dictionary<IField, (string? Copy, string? Address)>();
        foreach (var owner in root.DescendantsAndSelf.OfType<TypeDeclaration>().ToArray())
        {
            var names = new HashSet<string>(owner.DescendantsAndSelf.OfType<EntityDeclaration>().Select(member => member.Name));
            names.UnionWith(owner.TypeParameters.Select(parameter => parameter.Name));
            names.Add(owner.Name);
            var ordinal = 0; string helperName;
            do helperName = "Cpp2ILPrivateFields_" + ordinal++; while (!names.Add(helperName));
            var helper = new TypeDeclaration { Name = helperName, ClassType = ClassType.Class, Modifiers = Modifiers.Private | Modifiers.Static };
            var writers = new Dictionary<IField, string>();
            foreach (var expression in owner.Descendants.OfType<Expression>().Reverse().ToArray())
            {
                if (expression is not (IdentifierExpression or MemberReferenceExpression)
                    || expression.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() != owner
                    || expression.GetSymbol() is not IField { Accessibility: Accessibility.Private, IsStatic: false, IsVolatile: false, IsReadOnly: false } field
                    || field.ParentModule != context.TypeSystem.MainModule
                    || field.DeclaringTypeDefinition is not { Kind: TypeKind.Class, TypeParameterCount: 0, Accessibility: Accessibility.Public, DeclaringTypeDefinition: null } declaration
                    || field.Type.Kind is TypeKind.Pointer or TypeKind.ByReference
                    || expression.Ancestors.OfType<TypeDeclaration>().Any(type => Equals(type.GetSymbol(), declaration))) continue;
                AstNode storage = expression;
                while (storage.Parent is ParenthesizedExpression parentheses) storage = parentheses;
                var assignment = storage.Parent as AssignmentExpression;
                var store = assignment != null && ReferenceEquals(assignment.Left, storage);
                if (store && assignment!.Operator != AssignmentOperatorType.Assign
                    || !store && (storage.Parent is DirectionExpression or UnaryOperatorExpression
                        || field.Type.IsReferenceType != true && storage.Parent is MemberReferenceExpression)) continue;
                Expression receiver = expression is MemberReferenceExpression access ? access.Target : new ThisReferenceExpression();
                var receiverType = receiver is ThisReferenceExpression or BaseReferenceExpression
                    ? (owner.GetSymbol() as ITypeDefinition) : receiver.GetResolveResult()?.Type;
                if (receiverType == null || !receiverType.GetAllBaseTypes().Any(type => Equals(type.GetDefinition(), declaration))) continue;
                if (!proven.TryGetValue(field, out var methods))
                {
                    string? copy = null, address = null;
                    foreach (var method in declaration.Methods.Where(method => method.Accessibility == Accessibility.Public && !method.IsStatic
                                 && !method.IsOverridable && method.TypeParameters.Count == 0 && method.Parameters.Count == 0))
                    {
                        if (method.MetadataToken.Kind != HandleKind.MethodDefinition || field.MetadataToken.Kind != HandleKind.FieldDefinition) continue;
                        var definition = image.Metadata.GetMethodDefinition((MethodDefinitionHandle)method.MetadataToken);
                        if (definition.RelativeVirtualAddress == 0 || (definition.ImplAttributes & System.Reflection.MethodImplAttributes.Synchronized) != 0) continue;
                        var body = image.GetMethodBody(definition.RelativeVirtualAddress);
                        var il = body.GetILBytes();
                        if (body.ExceptionRegions.Length != 0 || il == null || il.Length != 7 || il[0] != 0x02 || il[6] != 0x2A
                            || (il[2] | il[3] << 8 | il[4] << 16 | il[5] << 24) != MetadataTokens.GetToken(field.MetadataToken)) continue;
                        if (il[1] == 0x7B && method.ReturnType.Equals(field.Type)
                            && method.Name.StartsWith("Cpp2IL_CopyPrivateStorage_", StringComparison.Ordinal)) copy = method.Name;
                        if (il[1] == 0x7C && method.ReturnType is ByReferenceType reference && reference.ElementType.Equals(field.Type)
                            && method.Name.StartsWith("Cpp2IL_AddressPrivateStorage_", StringComparison.Ordinal)) address = method.Name;
                    }
                    methods = (copy, address); proven.Add(field, methods);
                }
                var methodName = store ? methods.Address : methods.Copy;
                if (methodName == null) continue;
                var type = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(field.DeclaringType);
                var value = receiver is BaseReferenceExpression ? new ThisReferenceExpression() : receiver.Clone();
                var target = new CastExpression(type.Clone(), value);
                if (!store)
                {
                    expression.ReplaceWith(new InvocationExpression(new MemberReferenceExpression(new ParenthesizedExpression(target), methodName)));
                    continue;
                }
                if (!writers.TryGetValue(field, out var writer))
                {
                    writer = "Write_" + writers.Count; writers.Add(field, writer);
                    var method = new MethodDeclaration
                    {
                        Name = writer, Modifiers = Modifiers.Public | Modifiers.Static,
                        ReturnType = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(field.Type),
                    };
                    method.Parameters.Add(new ParameterDeclaration { Name = "receiver", Type = type.Clone() });
                    method.Parameters.Add(new ParameterDeclaration { Name = "value", Type = method.ReturnType.Clone() });
                    method.Body = new BlockStatement(new ReturnStatement(new AssignmentExpression(
                        new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("receiver"), methodName)),
                        new IdentifierExpression("value"))));
                    helper.Members.Add(method);
                }
                assignment!.ReplaceWith(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression(helperName), writer),
                    target, assignment.Right.Clone()));
            }
            if (helper.Members.Count != 0) owner.Members.Add(helper);
        }
    }
}
