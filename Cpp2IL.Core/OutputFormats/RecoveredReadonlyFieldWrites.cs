using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// Inlined constructors may write init-only fields outside their declaring
// constructor. Evaluate the receiver and value before addressing the field,
// and pass value-type receivers by reference to retain their original storage.
// A nested helper has no cctor and does not initialize its enclosing type.
internal sealed class RecoveredReadonlyFieldWrites : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        var visible = new HashSet<IMember>(root.DescendantsAndSelf.OfType<FieldDeclaration>()
            .SelectMany(declaration => declaration.Variables.Select(variable => variable.GetSymbol() ?? declaration.GetSymbol()))
            .OfType<IField>().Select(field => field.MemberDefinition));
        foreach (var owner in root.DescendantsAndSelf.OfType<TypeDeclaration>().ToArray())
        {
            if (owner.ClassType is not (ClassType.Class or ClassType.Struct)
                || owner.GetSymbol() is not ITypeDefinition ownType) continue;
            var names = new HashSet<string>(owner.DescendantsAndSelf.OfType<EntityDeclaration>().Select(member => member.Name));
            names.UnionWith(owner.TypeParameters.Select(parameter => parameter.Name));
            names.UnionWith(owner.Descendants.OfType<IdentifierExpression>().Select(identifier => identifier.Identifier));
            names.UnionWith(owner.Descendants.OfType<MemberReferenceExpression>().Select(member => member.MemberName));
            var ordinal = 0;
            string name;
            do name = "Cpp2ILReadonlyFields_" + ordinal++; while (!names.Add(name));
            var helper = new TypeDeclaration { Name = name, ClassType = ClassType.Class, Modifiers = Modifiers.Private | Modifiers.Static };
            var writers = new Dictionary<(IField Field, IType? Receiver, string Name), string>();
            foreach (var assignment in owner.Descendants.OfType<AssignmentExpression>().ToArray())
            {
                if (assignment.Operator != AssignmentOperatorType.Assign
                    || assignment.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() != owner
                    || assignment.Left.GetSymbol() is not IField { IsReadOnly: true, IsVolatile: false } field
                    || field.Type.Kind is TypeKind.Pointer or TypeKind.ByReference || field.Type.IsByRefLike
                    || !Accessible(field, ownType)) continue;
                var fieldName = assignment.Left switch
                {
                    IdentifierExpression identifier => identifier.Identifier,
                    MemberReferenceExpression member => member.MemberName,
                    _ => null,
                };
                // An automatic property still carries its backing-field symbol,
                // but cannot supply an address to that hidden field in C#.
                if (fieldName == null || field.Name.Contains('<') && !visible.Contains(field.MemberDefinition)) continue;
                Expression? receiver = assignment.Left is MemberReferenceExpression access ? access.Target : new ThisReferenceExpression();
                var self = receiver is ThisReferenceExpression or BaseReferenceExpression;
                var constructor = assignment.Ancestors.OfType<ConstructorDeclaration>().FirstOrDefault();
                if (field.DeclaringTypeDefinition == ownType && constructor?.Parent == owner
                    && (field.IsStatic ? (constructor.Modifiers & Modifiers.Static) != 0 : self)) continue;
                IType? receiverType = null;
                if (!field.IsStatic)
                {
                    receiverType = self ? SelfType(ownType) : receiver?.GetResolveResult()?.Type;
                    if (receiverType is ByReferenceType byReference) receiverType = byReference.ElementType;
                    if (receiverType == null || receiverType.Kind is not (TypeKind.Class or TypeKind.Struct)) continue;
                    if (receiverType.GetMembers().Any(member => member.Name == field.Name && !Equals(member.MemberDefinition, field.MemberDefinition))) continue;
                    if (receiverType.IsReferenceType != true && !WritableStorage(receiver!, assignment, ownType)) continue;
                }
                else if (assignment.Left is MemberReferenceExpression { Target: not TypeReferenceExpression }) continue;
                var key = (field, receiverType, fieldName);
                if (!writers.TryGetValue(key, out var writer))
                {
                    writer = "Write_" + writers.Count;
                    writers.Add(key, writer);
                    var method = new MethodDeclaration
                    {
                        Name = writer, Modifiers = Modifiers.Public | Modifiers.Static,
                        ReturnType = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(field.Type),
                    };
                    if (receiverType != null)
                        method.Parameters.Add(new ParameterDeclaration
                        {
                            Type = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(receiverType), Name = "receiver",
                            ParameterModifier = receiverType.IsReferenceType == true ? ReferenceKind.None : ReferenceKind.Ref,
                        });
                    method.Parameters.Add(new ParameterDeclaration { Type = method.ReturnType.Clone(), Name = "value" });
                    var target = receiverType == null
                        ? (Expression)new TypeReferenceExpression(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(field.DeclaringType))
                        : new IdentifierExpression("receiver");
                    var storage = new MemberReferenceExpression(target, fieldName);
                    AstType api = new MemberType(new SimpleType("global"), "Cpp2ILInjected") { IsDoubleColon = true };
                    api = new MemberType(api, "NativeReferenceStorage");
                    var writable = new InvocationExpression(new MemberReferenceExpression(
                        new TypeReferenceExpression(api), "WritableReference"),
                        new DirectionExpression(FieldDirection.In, storage));
                    method.Body = new BlockStatement(new ReturnStatement(new AssignmentExpression(writable, new IdentifierExpression("value"))));
                    helper.Members.Add(method);
                }
                var call = new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType(name)), writer));
                if (receiverType != null)
                {
                    var value = receiver is BaseReferenceExpression ? new ThisReferenceExpression() : receiver!.Clone();
                    call.Arguments.Add(receiverType.IsReferenceType == true ? value : new DirectionExpression(FieldDirection.Ref, value));
                }
                call.Arguments.Add(assignment.Right.Clone());
                assignment.ReplaceWith(call);
            }
            if (helper.Members.Count != 0) owner.Members.Add(helper);
        }
    }

    private static bool Accessible(IField field, ITypeDefinition owner) => field.Accessibility switch
    {
        Accessibility.Public => true,
        Accessibility.Internal or Accessibility.ProtectedOrInternal => field.ParentModule == owner.ParentModule || Derived(owner, field.DeclaringTypeDefinition),
        Accessibility.Protected or Accessibility.ProtectedAndInternal => Derived(owner, field.DeclaringTypeDefinition)
            && (field.Accessibility != Accessibility.ProtectedAndInternal || field.ParentModule == owner.ParentModule),
        Accessibility.Private => Enclosing(owner, field.DeclaringTypeDefinition) || Enclosing(field.DeclaringTypeDefinition, owner),
        _ => false,
    };

    private static bool Enclosing(ITypeDefinition? type, ITypeDefinition? other)
    {
        for (; type != null; type = type.DeclaringTypeDefinition)
            if (type == other) return true;
        return false;
    }

    private static bool Derived(ITypeDefinition owner, ITypeDefinition? type) => owner.GetAllBaseTypes().Any(candidate => candidate.GetDefinition() == type);

    private static IType SelfType(ITypeDefinition type) => type.TypeParameterCount == 0 ? type
        : new ParameterizedType(type, type.TypeParameters.Cast<IType>().ToArray());

    private static bool WritableStorage(Expression receiver, AssignmentExpression assignment, ITypeDefinition owner)
    {
        if (receiver is ThisReferenceExpression) return !owner.IsReadOnly
            && assignment.Ancestors.OfType<EntityDeclaration>().FirstOrDefault()?.GetSymbol() is not IMethod { ThisIsRefReadOnly: true };
        if (receiver is not IdentifierExpression identifier
            || identifier.GetResolveResult() is not ILVariableResolveResult { Variable.IsRefReadOnly: false }) return false;
        var method = assignment.Ancestors.OfType<EntityDeclaration>().FirstOrDefault();
        var parameters = method switch
        {
            MethodDeclaration declaration => declaration.Parameters,
            ConstructorDeclaration declaration => declaration.Parameters,
            _ => null,
        };
        return parameters?.Any(parameter => parameter.Name == identifier.Identifier && parameter.ParameterModifier is ReferenceKind.In or ReferenceKind.Out) != true;
    }
}
