using System.Linq;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

internal sealed class RecoveredExistingObjectConstructors : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var call in root.DescendantsAndSelf.OfType<InvocationExpression>().ToArray())
        {
            if (call.Target is not MemberReferenceExpression { Target: { } receiver }
                || call.GetSymbol() is not IMethod { IsConstructor: true, IsStatic: false, Accessibility: Accessibility.Public, DeclaringType.IsReferenceType: true } constructor
                || constructor.DeclaringTypeDefinition is not { Accessibility: Accessibility.Public, IsAbstract: false, TypeParameterCount: 0 } owner
                || owner.DeclaringTypeDefinition != null || owner.FullName == "System.String" || owner.Kind != TypeKind.Class
                || constructor.ParentModule?.AssemblyName is not ("mscorlib" or "System.Private.CoreLib")
                || constructor.Parameters.Any(parameter => !PublicParameter(parameter.Type, constructor.ParentModule.AssemblyName))
                || call.Arguments.Count != constructor.Parameters.Count || IsConstructorChain(receiver)) continue;
            var arguments = call.Arguments.ToArray();
            if (arguments.Select((argument, index) => (argument, index)).Any(pair => pair.argument is NamedArgumentExpression named
                && named.Name != constructor.Parameters[pair.index].Name)) continue;
            AstType type = new MemberType(new SimpleType("global"), "Cpp2ILInjected") { IsDoubleColon = true };
            type = new MemberType(type, "NativeConstructorCalls");
            var name = CSharpExistingObjectConstructors.BridgeName(owner.FullName, constructor.Parameters.Select(parameter => parameter.Type.FullName));
            call.ReplaceWith(new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(type), name),
                new[] { receiver.Clone() }.Concat(arguments.Select(argument => argument is NamedArgumentExpression named ? named.Expression.Clone() : argument.Clone()))));
        }
    }

    private static bool PublicParameter(IType type, string coreName) => type switch
    {
        ArrayType array => PublicParameter(array.ElementType, coreName),
        _ => type.Kind is not (TypeKind.ByReference or TypeKind.Pointer or TypeKind.TypeParameter)
            && type.GetDefinition() is { Accessibility: Accessibility.Public, TypeParameterCount: 0, DeclaringTypeDefinition: null } definition
            && definition.ParentModule?.AssemblyName == coreName,
    };

    private static bool IsConstructorChain(Expression receiver)
    {
        while (true)
            switch (receiver)
            {
                case ParenthesizedExpression parentheses: receiver = parentheses.Expression; continue;
                case CastExpression cast: receiver = cast.Expression; continue;
                default: return receiver is ThisReferenceExpression or BaseReferenceExpression or TypeReferenceExpression;
            }
    }
}
