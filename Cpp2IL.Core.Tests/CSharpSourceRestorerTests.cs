using System;
using System.IO;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests;

public class CSharpSourceRestorerTests
{
    [Test]
    public void UnresolvedArrayElementTypeDoesNotBecomeAnExpression()
    {
        var root = Path.Combine(Path.GetTempPath(), "cpp2il-array-" + Guid.NewGuid().ToString("N"));
        var sources = Path.Combine(root, "ArrayTest");
        var references = Path.Combine(root, "References");
        Directory.CreateDirectory(sources);
        Directory.CreateDirectory(references);
        try
        {
            File.Copy(typeof(object).Assembly.Location, Path.Combine(references, "System.Private.CoreLib.dll"));
            File.WriteAllText(Path.Combine(sources, "Array.cs"), "public class Methods { public static int Broken() { UnknownElement[] values = null; return 7; } public static int BrokenOut() { Try(out Missing.Namespace.Element value); return 7; } private static void Try(out object value) { value = null; } public static int Valid() { return 7; } }");
            using var report = new StringWriter();
            Assert.That(CSharpSourceRestorer.RestoreProject(sources, references, report), Is.Zero);
            Assert.That(report.ToString(), Does.Contain("GuardBody"));
            Assert.That(File.ReadAllText(Path.Combine(sources, "Array.cs")), Does.Contain("return 7;").And.Not.Contain("UnknownElement[]"));
        }
        finally
        {
            Directory.Delete(root, true);
        }
    }

    [Test]
    public void KeepsValidBranchesAndRecoversPackedValues()
    {
        var root = Path.Combine(Path.GetTempPath(), "cpp2il-source-" + Guid.NewGuid().ToString("N"));
        var sourceRoot = Path.Combine(root, "RecoveredTest");
        var references = Path.Combine(root, "References");
        Directory.CreateDirectory(sourceRoot);
        Directory.CreateDirectory(references);
        try
        {
            File.Copy(typeof(object).Assembly.Location, Path.Combine(references, "System.Private.CoreLib.dll"));
            File.WriteAllText(Path.Combine(sourceRoot, "Methods.cs"), """
                public struct Pixel { public byte R, G, B, A; }
                public class Parent { public int Value; public Parent(int first, int second) { Value = first + second; } }
                public class Child : Parent { public Child(int first, int second) : base(first) { } }
                public class ValueHolder { private int _value; public int Value => _value; public ValueHolder(int value) { _value = value; } }
                public static class Methods
                {
                    public static int Add(int a, int b) { return a + b; }
                    public static int Branch(bool broken) { if (broken) return (int)"unknown native value"; return 7; }
                    public static Pixel Packed() { return (Pixel)0xff112233u; }
                    public static int Narrow(long value) { return value; }
                    public static System.Type Handle() { return System.Type.GetTypeFromHandle((System.RuntimeTypeHandle)typeof(int)); }
                    public static int Read(ValueHolder holder) { return holder._value; }
                    public static int Default(int value = (int)4294967295u) => value;
                }
                """);
            using var report = new StringWriter();
            Assert.That(CSharpSourceRestorer.RestoreProject(sourceRoot, references, report), Is.Zero);
            var trees = Directory.GetFiles(sourceRoot, "*.cs").Select(p => CSharpSyntaxTree.ParseText(File.ReadAllText(p))).ToList();
            Assert.That(trees.SelectMany(t => t.GetDiagnostics()).Where(d => d.Severity == DiagnosticSeverity.Error), Is.Empty);
            var compilation = CSharpCompilation.Create("RecoveredTest" + Guid.NewGuid().ToString("N"), trees,
                [MetadataReference.CreateFromFile(typeof(object).Assembly.Location)],
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
            using var output = new MemoryStream();
            var emitted = compilation.Emit(output);
            Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics));
            var assembly = System.Reflection.Assembly.Load(output.ToArray());
            var methods = assembly.GetType("Methods")!;
            Assert.That(methods.GetMethod("Add")!.Invoke(null, [3, 4]), Is.EqualTo(7));
            Assert.That(methods.GetMethod("Branch")!.Invoke(null, [false]), Is.EqualTo(7));
            var failure = Assert.Throws<System.Reflection.TargetInvocationException>(() => methods.GetMethod("Branch")!.Invoke(null, [true]));
            Assert.That(failure!.InnerException, Is.TypeOf<NotSupportedException>());
            Assert.That(methods.GetMethod("Narrow")!.Invoke(null, [42L]), Is.EqualTo(42));
            Assert.That(methods.GetMethod("Handle")!.Invoke(null, null), Is.EqualTo(typeof(int)));
            var holder = Activator.CreateInstance(assembly.GetType("ValueHolder")!, [42]);
            Assert.That(methods.GetMethod("Read")!.Invoke(null, [holder]), Is.EqualTo(42));
            var child = Activator.CreateInstance(assembly.GetType("Child")!, [3, 4]);
            Assert.That(child!.GetType().GetField("Value")!.GetValue(child), Is.EqualTo(7));
            Assert.That(methods.GetMethod("Default")!.GetParameters()[0].DefaultValue, Is.EqualTo(-1));
            var pixel = methods.GetMethod("Packed")!.Invoke(null, null)!;
            Assert.That(pixel.GetType().GetField("R")!.GetValue(pixel), Is.EqualTo((byte)0x33));
            Assert.That(pixel.GetType().GetField("A")!.GetValue(pixel), Is.EqualTo((byte)0xff));
            Assert.That(report.ToString(), Does.Contain("GuardExpression").And.Contain("BitCast").And.Contain("Cast"));
            Assert.That(report.ToString(), Does.Not.Contain("GuardBody"));
        }
        finally
        {
            Directory.Delete(root, true);
        }
    }
}
