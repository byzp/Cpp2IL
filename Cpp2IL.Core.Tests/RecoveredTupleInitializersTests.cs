using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class RecoveredTupleInitializersTests
{
    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void TupleFieldInitializersPreserveNativeBitsDefaultsNamesAndEvaluationOrder(bool named, bool omitted)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var tuple = named ? "(bool left, bool right)" : "(bool, bool)";
        var first = named ? "left" : "Item1"; var second = named ? "right" : "Item2";
        var originalSource = $$"""
            namespace Tests {
                public static class Calls {
                    public static int Trace;
                    public static int ThrowAt;
                    public static bool Next(int id, bool value) {
                        Trace = Trace * 10 + id;
                        if (ThrowAt == id) throw new System.InvalidOperationException();
                        return value;
                    }
                    public static {{tuple}} Run(bool first, bool second) {
                        var value = default({{tuple}});
                        {{(omitted ? "" : $"value.{second} = Next(2, second);")}}
                        value.{{first}} = Next(1, first);
                        return value;
                    }
                }
            }
            """;
        var original = Compile(originalSource);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("TupleInit.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("TupleInit.dll", new MemoryStream(original));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        var tree = decompiler.DecompileType(new FullTypeName("Tests.Calls"));
        var creations = tree.Descendants.OfType<ObjectCreateExpression>().Where(creation => creation.Type is TupleAstType).ToArray();
        Assert.That(creations, Is.Not.Empty, tree.ToString());
        Assert.That(CSharpSyntaxTree.ParseText(tree.ToString()).GetDiagnostics().Any(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error), Is.True);
        new RecoveredTupleInitializers().Run(tree, null!);
        Assert.That(creations.All(creation => creation.Type is not TupleAstType), Is.True);
        var source = tree.ToString();
        Assert.That(source, Does.Contain("global::System.ValueTuple<bool, bool>"));
        var rebuilt = Compile(source);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("88C888D4C3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeTuple>(cpu.Address);
        foreach (var binary in new[] { original, rebuilt })
        {
            var type = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!;
            var run = type.GetMethod("Run")!;
            foreach (var left in new[] { false, true })
            foreach (var right in new[] { false, true })
            foreach (var throws in new[] { 0, 1, 2 })
            {
                type.GetField("Trace")!.SetValue(null, 0); type.GetField("ThrowAt")!.SetValue(null, throws);
                if (throws != 0 && !(throws == 2 && omitted))
                {
                    var exception = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [left, right]));
                    Assert.That(exception!.InnerException, Is.TypeOf<InvalidOperationException>());
                }
                else
                {
                    var actual = ((bool, bool))run.Invoke(null, [left, right])!;
                    var bits = (actual.Item1 ? 1 : 0) | ((actual.Item2 ? 1 : 0) << 8);
                    Assert.That(bits, Is.EqualTo(native(left ? (byte)1 : (byte)0, !omitted && right ? (byte)1 : (byte)0)));
                }
                Assert.That(type.GetField("Trace")!.GetValue(null), Is.EqualTo(omitted ? 1 : throws == 2 ? 2 : 21));
            }
            var names = run.ReturnParameter.GetCustomAttribute<TupleElementNamesAttribute>()?.TransformNames;
            Assert.That(names, named ? Is.EqualTo(new[] { "left", "right" }) : Is.Null);
        }
    }

    [Test]
    public void NamedTupleAstFieldsKeepInitializerOrderAndPartialDefaults()
    {
        var tuple = new TupleAstType(new TupleTypeElement(new PrimitiveType("int"), "left"), new TupleTypeElement(new PrimitiveType("int"), "right"));
        var creation = new ObjectCreateExpression(tuple) { Initializer = new ArrayInitializerExpression
            { Elements = { new NamedExpression("right", new InvocationExpression(new IdentifierExpression("Next"), new PrimitiveExpression(2))) } } };
        new RecoveredTupleInitializers().Run(creation, null!);
        Assert.That(creation.Type.ToString(), Is.EqualTo("global::System.ValueTuple<int, int>"));
        Assert.That(creation.Initializer.Elements.Single(), Is.TypeOf<NamedExpression>().With.Property("Name").EqualTo("Item2"));
        var source = "public static class Calls { public static int Trace; public static int Next(int id) { Trace = Trace * 10 + id; return id; } "
            + "public static (int left, int right) Run() { return " + creation + "; } }";
        var type = System.Reflection.Assembly.Load(Compile(source)).GetType("Calls")!;
        Assert.That(type.GetMethod("Run")!.Invoke(null, null), Is.EqualTo((0, 2)));
        Assert.That(type.GetField("Trace")!.GetValue(null), Is.EqualTo(2));
    }

    [Test]
    public void WideTupleUsesTheSameNestedRestStorage()
    {
        var tuple = new TupleAstType(Enumerable.Range(0, 9).Select(index => new TupleTypeElement(new PrimitiveType("int"), "value" + index)));
        var rest = new ObjectCreateExpression(new SimpleType("ValueTuple", new PrimitiveType("int"), new PrimitiveType("int")))
            { Initializer = new ArrayInitializerExpression { Elements = { new NamedExpression("Item2", new PrimitiveExpression(9)) } } };
        var creation = new ObjectCreateExpression(tuple) { Initializer = new ArrayInitializerExpression { Elements = { new NamedExpression("Rest", rest) } } };
        new RecoveredTupleInitializers().Run(creation, null!);
        Assert.That(creation.Type.ToString(), Is.EqualTo("global::System.ValueTuple<int, int, int, int, int, int, int, global::System.ValueTuple<int, int>>"));
        Assert.That(((NamedExpression)creation.Initializer.Elements.Single()).Expression, Is.SameAs(rest));
        var source = "using System; public static class Calls { public static (int, int, int, int, int, int, int, int, int) Run() { return " + creation + "; } }";
        var type = System.Reflection.Assembly.Load(Compile(source)).GetType("Calls")!;
        Assert.That(type.GetMethod("Run")!.Invoke(null, null), Is.EqualTo((0, 0, 0, 0, 0, 0, 0, 0, 9)));
    }

    [Test]
    public void TupleCreationWithoutAnInitializerKeepsItsDefaultFields()
    {
        var creation = new ObjectCreateExpression(new TupleAstType(new TupleTypeElement(new PrimitiveType("bool"), ""),
            new TupleTypeElement(new PrimitiveType("bool"), "")));
        new RecoveredTupleInitializers().Run(creation, null!);
        var source = "public static class Calls { public static (bool, bool) Run() { return " + creation + "; } }";
        var type = System.Reflection.Assembly.Load(Compile(source)).GetType("Calls")!;
        Assert.That(type.GetMethod("Run")!.Invoke(null, null), Is.EqualTo((false, false)));
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("TupleInit" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.CSharp10))],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ushort NativeTuple(byte first, byte second);
}
