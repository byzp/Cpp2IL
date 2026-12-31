using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// Pure inlined accesses can use a proved automatic property. Addresses,
// mutable value receivers and direct virtual-property storage need the
// original backing field, exposed by an exact reference-image bridge.
internal sealed class RecoveredAutomaticPropertyAccess : IAstTransform
{
    private static readonly ConditionalWeakTable<ICompilation, HashSet<string>> PreparedBridges = new();
    private sealed record StorageType(IType Type);

    public void Run(AstNode root, TransformContext context)
    {
        var visible = new HashSet<IField>(root.DescendantsAndSelf.OfType<VariableInitializer>().Select(variable => variable.GetSymbol()).OfType<IField>());
        var properties = new Dictionary<IField, PropertyDeclaration>();
        var bridges = context == null ? new HashSet<string>() : PreparedBridges.GetValue(context.TypeSystem, compilation => new HashSet<string>(compilation
            .FindType(new FullTypeName(CSharpAutomaticPropertyStorage.HelperType)).GetMethods().Select(method => method.Name)));
        foreach (var property in root.DescendantsAndSelf.OfType<PropertyDeclaration>())
        {
            if (property.Getter == null || property.Getter.Body != null || property.Setter?.Body != null
                || property.GetSymbol() is not IProperty { IsAbstract: false } symbol) continue;
            if (symbol.DeclaringTypeDefinition?.IsSealed != true
                && (symbol.Getter?.IsOverridable == true || symbol.Setter?.IsOverridable == true)) continue;
            var fields = symbol.DeclaringTypeDefinition?.Fields.Where(field => field.Name == "<" + symbol.Name + ">k__BackingField").ToArray();
            if (fields is [var field] && !visible.Contains(field)) properties[field] = property;
        }
        foreach (var expression in root.DescendantsAndSelf.OfType<Expression>().Reverse().ToArray())
        {
            if (expression.GetSymbol() is not IField field || visible.Contains(field)) continue;
            properties.TryGetValue(field, out var property);
            AstNode receiverNode = expression;
            while (receiverNode.Parent is ParenthesizedExpression parentheses && ReferenceEquals(parentheses.Expression, receiverNode))
                receiverNode = parentheses;
            var address = receiverNode.Parent is DirectionExpression or UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf };
            // A value-type property returns a copy. Keep address-bearing member
            // receivers explicit rather than change mutation or aliasing.
            address |= field.Type.IsReferenceType != true && receiverNode.Parent is MemberReferenceExpression receiver
                && ReferenceEquals(receiver.Target, receiverNode);
            var assignment = receiverNode.Parent as AssignmentExpression;
            var store = assignment is { Operator: AssignmentOperatorType.Assign } && ReferenceEquals(assignment.Left, receiverNode);
            if (property == null || address)
            {
                if (expression is not (IdentifierExpression or MemberReferenceExpression)
                    || !CSharpAutomaticPropertyStorage.IsBackingField(field.Name)
                    || field.DeclaringTypeDefinition is not { } owner || field.ParentModule?.AssemblyName is not { } assembly) continue;
                var name = CSharpAutomaticPropertyStorage.BridgeName(assembly, owner.ReflectionName, field.Name);
                if (store) name = "Write_" + name["Address_".Length..];
                if (!bridges.Contains(name)) continue;
                AstType helper = new MemberType(new SimpleType("global"), "Cpp2ILInjected") { IsDoubleColon = true };
                helper = new MemberType(helper, "AutomaticPropertyStorage");
                var target = new MemberReferenceExpression(new TypeReferenceExpression(helper), name);
                var typeArguments = field.DeclaringType.TypeArguments;
                foreach (var argument in typeArguments.Count == 0 ? owner.TypeParameters.Cast<IType>() : typeArguments)
                    target.TypeArguments.Add(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(argument));
                var call = new InvocationExpression(target);
                if (!store) call.AddAnnotation(new StorageType(field.Type));
                if (!field.IsStatic)
                {
                    var instance = expression is MemberReferenceExpression access ? access.Target.Clone() : new ThisReferenceExpression();
                    if (instance is BaseReferenceExpression) instance = new ThisReferenceExpression();
                    call.Arguments.Add(field.DeclaringType.IsReferenceType == true ? instance : new DirectionExpression(FieldDirection.In, instance));
                }
                if (store)
                {
                    call.Arguments.Add(assignment!.Right.Clone());
                    assignment.ReplaceWith(call);
                }
                else expression.ReplaceWith(call);
                continue;
            }
            switch (expression)
            {
                case IdentifierExpression identifier: identifier.Identifier = property.Name; break;
                case MemberReferenceExpression member: member.MemberName = property.Name; break;
                case NamedExpression named when property.Setter != null: named.Name = property.Name; break;
            }
        }
        foreach (var call in root.DescendantsAndSelf.OfType<InvocationExpression>().Reverse().ToArray())
        {
            var storage = call.Annotation<StorageType>()?.Type;
            if (storage == null && call.GetSymbol() is IMethod { ReturnType: ByReferenceType reference } method
                && method.DeclaringTypeDefinition?.FullName == CSharpAutomaticPropertyStorage.HelperType
                && method.Name.StartsWith("Address_", System.StringComparison.Ordinal)) storage = reference.ElementType;
            if (storage != null) RewritePointerRead(call, storage);
        }
    }

    private static void RewritePointerRead(InvocationExpression storage, IType type)
    {
        // A bridge returns managed storage, including storage on the heap.
        // Load the same scalar bits through a byref instead of taking an
        // unpinned pointer to that returned reference.
        if (type.IsReferenceType != false
            || Parenthesized(storage).Parent is not UnaryOperatorExpression { Operator: UnaryOperatorType.AddressOf } address
            || Parenthesized(address).Parent is not CastExpression { Type: ComposedType { PointerRank: 1, ArraySpecifiers.Count: 0, BaseType: PrimitiveType scalar } } cast
            || scalar.Keyword is not ("byte" or "sbyte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "float" or "double" or "nint" or "nuint" or "char" or "bool")
            || Parenthesized(cast).Parent is not UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference } load) return;
        AstType helper = new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true };
        helper = new MemberType(new MemberType(new MemberType(helper, "Runtime"), "CompilerServices"), "Unsafe");
        var target = new MemberReferenceExpression(new TypeReferenceExpression(helper), "As");
        target.TypeArguments.Add(new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(type));
        target.TypeArguments.Add(scalar.Clone());
        var read = new InvocationExpression(target, new DirectionExpression(FieldDirection.Ref, storage.Clone()));
        read.AddAnnotation(new RecoveredReferenceArithmetic.Reinterpretation());
        load.ReplaceWith(read);
    }

    private static AstNode Parenthesized(AstNode node)
    {
        while (node.Parent is ParenthesizedExpression parentheses && ReferenceEquals(parentheses.Expression, node)) node = parentheses;
        return node;
    }
}
