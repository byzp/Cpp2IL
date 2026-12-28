using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;

namespace Cpp2IL.Core.OutputFormats;

// ILSpy can print initobj + tuple field stores as `new (T1, T2) { ... }`,
// which is not a CSharp object creation. Name the same underlying value type
// without changing the initializer order, omitted defaults or tuple API names.
internal sealed class RecoveredTupleInitializers : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var creation in root.DescendantsAndSelf.OfType<ObjectCreateExpression>().ToArray())
        {
            if (creation.Type is not TupleAstType tuple || tuple.Elements.Count < 2 || creation.Arguments.Count != 0) continue;
            var elements = tuple.Elements.ToArray();
            var names = new List<(NamedExpression Expression, string Name)>();
            var valid = true;
            foreach (var initializer in creation.Initializer?.Elements.AsEnumerable() ?? Enumerable.Empty<Expression>())
            {
                if (initializer is not NamedExpression named) { valid = false; break; }
                var index = Enumerable.Range(0, System.Math.Min(7, elements.Length))
                    .Where(index => named.Name == "Item" + (index + 1)
                        || !string.IsNullOrEmpty(elements[index].Name) && named.Name == elements[index].Name).ToArray();
                if (index.Length == 1) names.Add((named, "Item" + (index[0] + 1)));
                else if (named.Name == "Rest" && elements.Length > 7) names.Add((named, "Rest"));
                else { valid = false; break; }
            }
            if (!valid) continue;
            creation.Type = Underlying(elements.Select(element => element.Type.Clone()).ToArray());
            foreach (var (expression, name) in names) expression.Name = name;
        }
    }

    private static AstType Underlying(IReadOnlyList<AstType> elements)
    {
        var arguments = elements.Take(7).ToList();
        if (elements.Count > 7) arguments.Add(Underlying(elements.Skip(7).ToArray()));
        return new MemberType(new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true }, "ValueTuple", arguments);
    }
}
