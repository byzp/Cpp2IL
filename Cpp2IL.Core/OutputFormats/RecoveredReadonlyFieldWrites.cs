using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// Inlined constructors may write another object's init-only field. Keep its
// metadata and managed storage, and evaluate both operands before addressing
// the field, as stfld does. A nested helper does not initialize the owner type.
internal sealed class RecoveredReadonlyFieldWrites : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var owner in root.DescendantsAndSelf.OfType<TypeDeclaration>().ToArray())
        {
            if (owner.ClassType != ClassType.Class) continue;
            var fields = owner.Members.OfType<FieldDeclaration>()
                .SelectMany(declaration => declaration.Variables.Select(variable => (Declaration: declaration, Variable: variable)))
                .Select(pair => (pair.Declaration, pair.Variable, Field: (pair.Variable.GetSymbol() ?? pair.Declaration.GetSymbol()) as IField))
                .Where(pair => pair.Field is { IsStatic: false, IsReadOnly: true })
                .ToDictionary(pair => pair.Field!.MemberDefinition, pair => pair);
            if (fields.Count == 0) continue;
            var names = new HashSet<string>(owner.DescendantsAndSelf.OfType<EntityDeclaration>().Select(member => member.Name));
            names.UnionWith(owner.TypeParameters.Select(parameter => parameter.Name));
            names.UnionWith(owner.Descendants.OfType<IdentifierExpression>().Select(identifier => identifier.Identifier));
            names.UnionWith(owner.Descendants.OfType<MemberReferenceExpression>().Select(member => member.MemberName));
            var ordinal = 0;
            string name;
            do name = "Cpp2ILReadonlyFields_" + ordinal++; while (!names.Add(name));
            var helper = new TypeDeclaration { Name = name, ClassType = ClassType.Class, Modifiers = Modifiers.Private | Modifiers.Static };
            var writers = new Dictionary<IField, string>();
            foreach (var assignment in owner.Descendants.OfType<AssignmentExpression>().ToArray())
            {
                if (assignment.Operator != AssignmentOperatorType.Assign
                    || assignment.Left is not MemberReferenceExpression { Target: { } receiver } member
                    || member.GetSymbol() is not IField field
                    || !fields.TryGetValue(field.MemberDefinition, out var pair)
                    || (pair.Declaration.Modifiers & Modifiers.Volatile) != 0
                    || field.Type.Kind is TypeKind.Pointer or TypeKind.ByReference
                    || receiver is ThisReferenceExpression && assignment.Ancestors.OfType<ConstructorDeclaration>().FirstOrDefault()?.Parent == owner) continue;
                if (!writers.TryGetValue(field, out var writer))
                {
                    writer = "Write_" + writers.Count;
                    writers.Add(field, writer);
                    var method = new MethodDeclaration
                    {
                        Name = writer, Modifiers = Modifiers.Public | Modifiers.Static,
                        ReturnType = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(field.Type),
                    };
                    method.Parameters.Add(new ParameterDeclaration { Type = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(field.DeclaringType), Name = "receiver" });
                    method.Parameters.Add(new ParameterDeclaration { Type = method.ReturnType.Clone(), Name = "value" });
                    var storage = new MemberReferenceExpression(new IdentifierExpression("receiver"), pair.Variable.Name);
                    AstType api = new MemberType(new SimpleType("global"), "Cpp2ILInjected") { IsDoubleColon = true };
                    api = new MemberType(api, "NativeReferenceStorage");
                    var writable = new InvocationExpression(new MemberReferenceExpression(
                        new TypeReferenceExpression(api), "WritableReference"),
                        new DirectionExpression(FieldDirection.In, storage));
                    method.Body = new BlockStatement(new ReturnStatement(new AssignmentExpression(writable, new IdentifierExpression("value"))));
                    helper.Members.Add(method);
                }
                assignment.ReplaceWith(new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType(name)), writer),
                    receiver.Clone(), assignment.Right.Clone()));
            }
            if (helper.Members.Count != 0) owner.Members.Add(helper);
        }
    }
}
