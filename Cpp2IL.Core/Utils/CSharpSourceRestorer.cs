using System;
using System.IO;
using System.Linq;
using Cpp2IL.Core.Logging;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Cpp2IL.Core.Utils;

/// <summary>Validates recovered source without replacing instructions or method behavior.</summary>
public static class CSharpSourceRestorer
{
    public static int ValidateProject(string projectRoot, string referencesRoot, TextWriter report)
    {
        var name = Path.GetFileName(projectRoot);
        var references = Directory.GetFiles(referencesRoot, "*.dll").Where(p => Path.GetFileNameWithoutExtension(p) != name)
            .Select(p => MetadataReference.CreateFromFile(p));
        var trees = Directory.GetFiles(projectRoot, "*.cs", SearchOption.AllDirectories)
            .Where(p => !p.Contains(Path.DirectorySeparatorChar + "obj" + Path.DirectorySeparatorChar)
                && !p.Contains(Path.DirectorySeparatorChar + "bin" + Path.DirectorySeparatorChar))
            .Select(p => CSharpSyntaxTree.ParseText(File.ReadAllText(p), path: p)).ToList();
        // Large recovered bodies need the complete project graph, but binding
        // them concurrently also retains several temporary graphs at once.
        var compilation = CSharpCompilation.Create(name, trees, references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true,
                concurrentBuild: false,
                assemblyIdentityComparer: DesktopAssemblyIdentityComparer.Default));
        var errors = compilation.GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error).ToList();
        foreach (var error in errors)
            report.WriteLine($"{name}\tUnrecovered\t{Escape(error.ToString())}");
        var semanticFailures = 0;
        foreach (var tree in trees)
        {
            var calls = tree.GetRoot().DescendantNodes().OfType<InvocationExpressionSyntax>().Where(call =>
                call.Expression is IdentifierNameSyntax { Identifier.ValueText: "NoteDecompilerIssue" }
                    or MemberAccessExpressionSyntax { Name.Identifier.ValueText: "NoteDecompilerIssue" }).ToArray();
            if (calls.Length == 0) continue;
            var model = compilation.GetSemanticModel(tree);
            foreach (var call in calls)
            {
                if (model.GetSymbolInfo(call).Symbol is not IMethodSymbol { ContainingType.Name: "Cpp2ILHelpers" } method
                    || method.ContainingNamespace.ToDisplayString() != "Cpp2ILInjected") continue;
                semanticFailures++;
                report.WriteLine($"{name}\tSemanticFailure\t{Escape(call.GetLocation().GetLineSpan().ToString())}\t{Escape(call.ToString())}");
            }
        }
        report.Flush();
        Logger.InfoNewline($"{name}: unmodified C# validation: {errors.Count} compiler errors, {semanticFailures} unresolved semantic paths", "CsRecovery");
        return errors.Count + semanticFailures;
    }

    private static string Escape(string text) => text.Replace("\\", "\\\\").Replace("\t", "\\t").Replace("\r", "\\r").Replace("\n", "\\n");
}
