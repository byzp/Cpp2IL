using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.ProjectDecompiler;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class RecoveredRefReturnTests
{
    private delegate ref int Read(object? receiver, ref int storage, bool fail);

    [TestCase(false, false, false, false)]
    [TestCase(true, false, false, false)]
    [TestCase(false, true, false, false)]
    [TestCase(true, true, false, false)]
    [TestCase(false, false, true, false)]
    [TestCase(true, false, true, false)]
    [TestCase(true, false, false, true)]
    [TestCase(true, true, false, true)]
    public void GeneratedInterfaceForwardersRetainStorageIdentityAndFailures(bool argument, bool readOnly, bool generic, bool valueOwner)
    {
        var reference = readOnly ? "ref readonly int" : "ref int";
        var source = $$"""
            public static class Records {
                public static int Trace;
                public static object Last;
                public static System.Exception Failure;
            }
            public interface IValue { {{reference}} Read(ref int storage, bool fail); }
            public {{(valueOwner ? "struct" : "class")}} Owner{{(generic ? "<T>" : "")}} : IValue {
                public int Value;
                public {{reference}} Read(ref int storage, bool fail) {
                    Records.Trace++;
                    Records.Last = this;
                    if (fail) throw Records.Failure;
                    return ref {{(argument ? "storage" : "Value")}};
                }
            }
            """;
        var module = ModuleDefinition.FromBytes(Compile(source));
        var owner = module.GetAllTypes().Single(type => type.Name!.ToString().StartsWith("Owner", StringComparison.Ordinal));
        var contract = module.GetAllTypes().Single(type => type.Name == "IValue");
        var originalMethod = owner.Methods.Single(method => method.Name == "Read");
        originalMethod.Name = "ReadNative";
        owner.MethodImplementations.Add(new MethodImplementation(contract.Methods.Single(), originalMethod));
        using var originalStream = new MemoryStream(); module.Write(originalStream);
        var original = originalStream.ToArray();
        var tree = Decompile(original);
        var first = tree.ToString();
        RunTransform(tree);
        Assert.That(tree.ToString(), Is.EqualTo(first), "existing ref returns remain unchanged");
        foreach (var section in tree.Children.OfType<AttributeSection>().ToArray()) section.Remove();
        var rebuilt = Compile(tree.ToString());
        Assert.That(tree.ToString(), Does.Contain("return ref this.ReadNative"));

        foreach (var image in new[] { original, rebuilt })
        {
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                var assembly = loader.LoadFromStream(new MemoryStream(image));
                var runtimeOwner = assembly.GetType(generic ? "Owner`1" : "Owner")!;
                if (generic) runtimeOwner = runtimeOwner.MakeGenericType(typeof(string));
                var receiver = Activator.CreateInstance(runtimeOwner)!;
                var value = runtimeOwner.GetField("Value")!; value.SetValue(receiver, 23);
                var records = assembly.GetType("Records")!;
                var trace = records.GetField("Trace")!;
                var last = records.GetField("Last")!;
                var marker = new InvalidOperationException("marker");
                records.GetField("Failure")!.SetValue(null, marker);
                var runtimeContract = assembly.GetType("IValue")!;
                var method = runtimeContract.GetMethod("Read")!;
                Assert.That(method.ReturnType, Is.EqualTo(typeof(int).MakeByRefType()));
                Assert.That(method.ReturnParameter.GetRequiredCustomModifiers().Contains(typeof(System.Runtime.InteropServices.InAttribute)), Is.EqualTo(readOnly));
                var bridge = new DynamicMethod("ReadInterface", typeof(int).MakeByRefType(),
                    [typeof(object), typeof(int).MakeByRefType(), typeof(bool)], typeof(RecoveredRefReturnTests).Module, true);
                var il = bridge.GetILGenerator();
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Castclass, runtimeContract);
                il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Callvirt, method); il.Emit(OpCodes.Ret);
                var read = (Read)bridge.CreateDelegate(typeof(Read));
                var input = 11;
                ref var result = ref read(receiver, ref input, false);
                Assert.That(result, Is.EqualTo(argument ? 11 : 23));
                if (!readOnly)
                {
                    result = 37;
                    Assert.That(input, Is.EqualTo(argument ? 37 : 11));
                    Assert.That(value.GetValue(receiver), Is.EqualTo(argument ? 23 : 37));
                }
                ref var repeated = ref read(receiver, ref input, false);
                if (argument) input = 41; else value.SetValue(receiver, 41);
                Assert.That(result, Is.EqualTo(41)); Assert.That(repeated, Is.EqualTo(41));
                Assert.That(trace.GetValue(null), Is.EqualTo(2));
                if (!valueOwner) Assert.That(last.GetValue(null), Is.SameAs(receiver));
                Assert.That(Assert.Throws<InvalidOperationException>(() => read(receiver, ref input, true)), Is.SameAs(marker));
                Assert.That(trace.GetValue(null), Is.EqualTo(3));
                Assert.Throws<NullReferenceException>(() => read(null, ref input, false));
                Assert.That(trace.GetValue(null), Is.EqualTo(3), "null dispatch fails before entering the implementation");
                Assert.That(input, Is.EqualTo(argument ? 41 : 11));
                Assert.That(assembly.GetType(generic ? "Owner`1" : "Owner")!.GetMethods().Any(candidate => candidate.Name == "ReadNative"), Is.True);
            }
            finally { loader.Unload(); }
        }
    }

    [Test]
    public void OrdinaryValueAndAlreadyReferencedReturnsKeepTheirSource()
    {
        var tree = Decompile(Compile("""
            public interface IValue { int Read(); ref int Reference(ref int value); }
            public class Owner : IValue {
                int IValue.Read() => Read();
                ref int IValue.Reference(ref int value) => ref value;
                public int Read() => 42;
            }
            """));
        var source = tree.ToString();
        RunTransform(tree);
        Assert.That(tree.ToString(), Is.EqualTo(source));
        foreach (var section in tree.Children.OfType<AttributeSection>().ToArray()) section.Remove();
        _ = Compile(tree.ToString());
    }

    private static void RunTransform(ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree)
    {
        // A missing transform in the previous core must fail on the generated
        // source's compiler diagnostic, rather than a test assembly type load.
        var type = typeof(CsRecoveryOutputFormat).Assembly.GetType("Cpp2IL.Core.OutputFormats.RecoveredRefReturns");
        if (type != null) type.GetMethod("Run")!.Invoke(Activator.CreateInstance(type), [tree, null]);
    }

    private static ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree Decompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ReferenceReturns.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        var settings = CsRecoveryOutputFormat.CreateDecompilerSettings();
        using var pe = new PEFile("ReferenceReturns.dll", new MemoryStream(image));
        var exporter = (WholeProjectDecompiler)Activator.CreateInstance(typeof(CsRecoveryOutputFormat)
            .GetNestedType("ScopedProjectDecompiler", BindingFlags.NonPublic)!, BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance,
            null, [settings, resolver], null)!;
        var decompiler = (CSharpDecompiler)exporter.GetType().GetMethod("CreateDecompiler", BindingFlags.NonPublic | BindingFlags.Instance)!
            .Invoke(exporter, [new DecompilerTypeSystem(pe, resolver, settings)])!;
        return decompiler.DecompileWholeModuleAsSingleFile();
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("ReferenceReturns" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.CSharp10))],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => CSharpAssemblyAliases.Reference(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics));
        return output.ToArray();
    }
}
