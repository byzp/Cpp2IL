using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// Native stores can initialize an out value through overlapping field/byte
// views. C# cannot prove assignment through those aliases. Taking its address
// in a fixed statement establishes storage without reading or zeroing it.
internal sealed class RecoveredOutParameterStorage : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var method in root.DescendantsAndSelf.OfType<MethodDeclaration>().ToArray())
        {
            if (method.Body is not { } originalBody) continue;
            var parameters = method.Parameters.Where(parameter => parameter.ParameterModifier == ReferenceKind.Out
                && parameter.Name is { Length: > 0 }
                && parameter.Type is { } type && IsUnmanaged(type.GetResolveResult()?.Type, new HashSet<IType>(), 0)).ToArray();
            if (parameters.Length == 0) continue;
            var names = new HashSet<string>(method.Descendants.OfType<IdentifierExpression>().Select(identifier => identifier.Identifier)
                .Concat(method.Parameters.Select(parameter => parameter.Name))
                .Concat(method.Descendants.OfType<VariableInitializer>().Select(variable => variable.Name)).OfType<string>());
            var body = originalBody.Detach();
            foreach (var parameter in parameters.Reverse())
            {
                var suffix = 0;
                string name;
                do { name = "__cpp2il_out_storage_" + suffix++; } while (!names.Add(name));
                var pin = new FixedStatement
                {
                    Type = parameter.Type!.Clone().MakePointerType(),
                    EmbeddedStatement = body,
                };
                pin.Variables.Add(new VariableInitializer(name,
                    new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new IdentifierExpression(parameter.Name!))));
                body = new BlockStatement(pin);
            }
            method.Body = body;
            method.Modifiers |= Modifiers.Unsafe;
        }
    }

    private static bool IsUnmanaged(IType? type, HashSet<IType> path, int depth)
    {
        if (type == null || depth > 16) return false;
        if (type.Kind is TypeKind.Pointer or TypeKind.Enum) return true;
        if (type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char"
            or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double"
            or "System.IntPtr" or "System.UIntPtr" or "System.Decimal") return true;
        if (type.Kind != TypeKind.Struct || type.GetDefinition() == null
            || type.FullName is "System.TypedReference" or "System.ArgIterator" or "System.RuntimeArgumentHandle"
            || !path.Add(type)) return false;
        var result = type.GetFields().Where(field => !field.IsStatic).All(field => IsUnmanaged(field.Type, path, depth + 1));
        path.Remove(type);
        return result;
    }
}
