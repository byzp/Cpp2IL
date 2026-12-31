using System;
using System.IO;
using System.Linq;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class RecoveredNestedPrimitiveTypesTests
{
    [Test]
    public void NestedDecimalStorageRecompilesAndPreservesItsValue()
    {
        var original = Compile("""
            namespace System { public struct Decimal { public struct Storage { public int Value; } } }
            public static class Calls {
                public static int Run(int value) {
                    var storage = new global::System.Decimal.Storage { Value = value };
                    return storage.Value;
                }
            }
            """);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("NestedPrimitive.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("NestedPrimitive.dll", new MemoryStream(original));
        var settings = CsRecoveryOutputFormat.CreateDecompilerSettings();
        settings.FileScopedNamespaces = false;
        var decompiler = new CSharpDecompiler(pe, resolver, settings);
        var tree = decompiler.DecompileWholeModuleAsSingleFile();
        foreach (var attribute in tree.Children.OfType<AttributeSection>().ToArray()) attribute.Remove();
        var before = tree.ToString();
        Assert.That(before, Does.Contain("decimal.Storage"));
        Assert.That(CSharpSyntaxTree.ParseText(before).GetDiagnostics().Any(d => d.Severity == DiagnosticSeverity.Error), Is.True, before);
        new RecoveredNestedPrimitiveTypes().Run(tree, null!);
        var source = tree.ToString();
        Assert.That(source, Does.Contain("global::System.Decimal.Storage"));
        var rebuilt = Compile(source);
        foreach (var bytes in new[] { original, rebuilt })
        {
            var run = System.Reflection.Assembly.Load(bytes).GetType("Calls")!.GetMethod("Run")!;
            foreach (var value in new[] { int.MinValue, -1, 0, 91, int.MaxValue })
                Assert.That(run.Invoke(null, [value]), Is.EqualTo(value));
        }
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("NestedPrimitive" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream();
        var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics));
        return output.ToArray();
    }
}
