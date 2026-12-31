using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;

namespace Cpp2IL.Core.OutputFormats;

// A primitive keyword cannot qualify a nested type in C#. ILSpy can still
// choose that spelling for implementation types such as Decimal.DecCalc.
internal sealed class RecoveredNestedPrimitiveTypes : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var member in root.DescendantsAndSelf.OfType<MemberType>().ToArray())
        {
            if (member.Target is not PrimitiveType primitive) continue;
            var name = primitive.Keyword switch
            {
                "bool" => "Boolean", "byte" => "Byte", "sbyte" => "SByte",
                "short" => "Int16", "ushort" => "UInt16", "int" => "Int32", "uint" => "UInt32",
                "long" => "Int64", "ulong" => "UInt64", "char" => "Char",
                "float" => "Single", "double" => "Double", "decimal" => "Decimal",
                "string" => "String", "object" => "Object", "nint" => "IntPtr", "nuint" => "UIntPtr",
                _ => null,
            };
            if (name == null) continue;
            var replacement = new MemberType(new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true }, name);
            replacement.CopyAnnotationsFrom(primitive);
            member.Target = replacement;
        }
    }
}
