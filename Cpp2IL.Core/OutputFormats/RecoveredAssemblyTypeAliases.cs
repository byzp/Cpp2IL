using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// The compiler references the whole assembly graph, including DLLs not loaded
// by the decompiler. Preserve every external named type's original scope.
internal sealed class RecoveredAssemblyTypeAliases : IAstTransform
{
    private static readonly ConditionalWeakTable<ICompilation, HashSet<string>> ReferenceNames = new();

    public void Run(AstNode root, TransformContext context)
    {
        if (root is not SyntaxTree tree) return;
        var compilation = context.TypeSystem;
        var references = ReferenceNames.GetValue(compilation, value =>
            value.MainModule.MetadataFile?.FileName is { } file && File.Exists(file)
                && Path.GetDirectoryName(file) is { Length: > 0 } directory
                ? new HashSet<string>(Directory.GetFiles(directory, "*.dll").Select(path => Path.GetFileNameWithoutExtension(path)!))
                : new HashSet<string>(value.Modules.Select(module => module.AssemblyName)));
        var aliases = new HashSet<string>();
        foreach (var syntax in root.DescendantsAndSelf.OfType<AstType>().Reverse().ToArray())
        {
            if (syntax.Parent == null || syntax is PrimitiveType || syntax.GetResolveResult()?.Type is not { } type
                || type.Kind == TypeKind.Void || type.FullName == "System.Void"
                || type.GetDefinition() is not { ParentModule: { } module }
                || module == compilation.MainModule || !references.Contains(module.AssemblyName)) continue;
            // Keep the existing C# spelling and generic arguments. Rebuilding
            // a type from metadata can reintroduce illegal compiler-generated
            // identifiers which earlier decompiler transforms already fixed.
            AstType prefix = syntax;
            while (prefix is MemberType member) prefix = member.Target;
            if (prefix is not SimpleType { Identifier: "global" } global) continue;
            var alias = CSharpAssemblyAliases.Name(module.AssemblyName);
            global.Identifier = alias;
            aliases.Add(alias);
        }
        var preparedAliases = new HashSet<string>(references.Select(CSharpAssemblyAliases.Name));
        foreach (var member in root.DescendantsAndSelf.OfType<MemberType>())
            if (member.IsDoubleColon && member.Target is SimpleType { Identifier: { } identifier } && preparedAliases.Contains(identifier))
                aliases.Add(identifier);
        foreach (var alias in aliases.OrderBy(value => value))
            if (!tree.Children.OfType<ExternAliasDeclaration>().Any(existing => existing.Name == alias))
            {
                var declaration = new ExternAliasDeclaration { Name = alias };
                if (tree.Members.FirstOrDefault() is { } first) tree.Members.InsertBefore(first, declaration);
                else tree.Members.Add(declaration);
            }
    }
}
