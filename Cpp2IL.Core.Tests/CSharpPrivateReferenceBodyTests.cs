using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpPrivateReferenceBodyTests
{
    private const string Source = """
        public static class Records {
            public static int Trace;
            public static object Published;
            public static System.Exception Failure;
            public static int Mark(int value) { Trace = Trace * 10 + value; return value; }
        }
        public interface IWorker { int Read(int extra); }
        public static class PublicApi {
            public static T Identity<T>(T value) { return value; }
            public static int Callback() { return Records.Mark(8); }
            public static int Finish(int first, IWorker item, int last) { Records.Mark(5); return item.Read(first + last); }
        }
        public class Owner {
            private class Hidden : IWorker {
                public int Value;
                public int Read(int extra) { Records.Mark(6); Records.Published = this; if (Records.Failure != null) throw Records.Failure; return Value + extra; }
                public ref int Address() { return ref Value; }
            }
            public static object Create() { return new Hidden(); }
            public static int Run(object candidate, int value) {
                Hidden item = (Hidden)candidate;
                object identity = PublicApi.Identity<object>(item);
                if (!object.ReferenceEquals(identity, item)) throw new System.Exception("identity");
                if (value == 42) { System.Func<int> callback = PublicApi.Callback; return callback(); }
                if (value < 0) return Records.Mark(9);
                item.Value = Records.Mark(value);
                ref int address = ref item.Address(); address++;
                return PublicApi.Finish(Records.Mark(2), item, Records.Mark(4));
            }
        }
        public class Calls {}
        """;

    [TestCase("success")]
    [TestCase("null")]
    [TestCase("wrong type")]
    [TestCase("failure")]
    [TestCase("early return")]
    [TestCase("delegate")]
    public void ErasedLocalsRetainCastFieldAddressInterfaceArgumentsAndFailures(string mode)
    {
        var module = ModuleDefinition.FromBytes(Compile(Source)); var owner = module.GetAllTypes().Single(type => type.Name == "Owner");
        var hidden = owner.NestedTypes.Single(type => type.Name == "Hidden"); var calls = module.GetAllTypes().Single(type => type.Name == "Calls");
        var run = owner.Methods.Single(method => method.Name == "Run"); owner.Methods.Remove(run); calls.Methods.Add(run);
        FrameworkMethodAccessors.AllowAccess(module, module.Assembly!.Name!);
        var original = Image(module); var bodies = hidden.Methods.ToDictionary(method => method.FullName, Body);
        var storage = Storage(module); var report = new List<string>(); CSharpPrivateReferenceBodies.Restore([module, storage], storage, report);
        Assert.That(report, Has.Count.EqualTo(1)); Assert.That(hidden.IsNestedPrivate, Is.True);
        foreach (var method in hidden.Methods) Assert.That(Body(method), Is.EqualTo(bodies[method.FullName]));
        Assert.That(run.CilMethodBody!.LocalVariables.Any(local => local.VariableType.FullName == hidden.FullName), Is.False, string.Join("\n", report));
        var reference = Image(storage); var restored = Image(module); var source = Decompile(module, reference);
        var rebuilt = Compile(source, reference, module.Assembly!.Name!);
        var marker = new InvalidOperationException("marker");
        var outcomes = new List<(int Trace, int? Value, int? Result, bool Published, Exception? Error)>();
        foreach (var image in new[] { original, restored, rebuilt })
        {
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                var library = loader.LoadFromStream(new MemoryStream(reference)); loader.Resolving += (_, name) => name.Name == storage.Assembly!.Name ? library : null;
                var loaded = loader.LoadFromStream(new MemoryStream(image)); var records = loaded.GetType("Records")!;
                var candidate = mode == "null" ? null : mode == "wrong type" ? new object() : loaded.GetType("Owner")!.GetMethod("Create")!.Invoke(null, null);
                records.GetField("Trace")!.SetValue(null, 0); records.GetField("Failure")!.SetValue(null, mode == "failure" ? marker : null);
                int? result = null; Exception? error = null;
                try { result = (int)loaded.GetType("Calls")!.GetMethod("Run")!.Invoke(null, [candidate, mode == "early return" ? -1 : mode == "delegate" ? 42 : 7])!; }
                catch (TargetInvocationException exception) { error = exception.InnerException; }
                outcomes.Add(((int)records.GetField("Trace")!.GetValue(null)!, candidate?.GetType().GetField("Value") is { } field ? (int?)field.GetValue(candidate) : null,
                    result, ReferenceEquals(records.GetField("Published")!.GetValue(null), candidate), error));
            }
            finally { loader.Unload(); }
        }
        foreach (var actual in outcomes.Skip(1))
        {
            Assert.That(actual.Trace, Is.EqualTo(outcomes[0].Trace), actual.Error?.ToString()); Assert.That(actual.Value, Is.EqualTo(outcomes[0].Value));
            Assert.That(actual.Result, Is.EqualTo(outcomes[0].Result)); Assert.That(actual.Published, Is.EqualTo(outcomes[0].Published));
            Assert.That(actual.Error?.GetType(), Is.EqualTo(outcomes[0].Error?.GetType()));
        }
        Assert.That(outcomes[0].Trace, Is.EqualTo(mode == "early return" ? 9 : mode == "delegate" ? 8 : mode == "wrong type" ? 0 : mode == "null" ? 7 : 72456));
        if (mode == "success") { Assert.That(outcomes[0].Result, Is.EqualTo(14)); Assert.That(outcomes[0].Value, Is.EqualTo(8)); }
        if (mode == "failure") foreach (var outcome in outcomes) Assert.That(outcome.Error, Is.SameAs(marker));
        if (mode == "null") Assert.That(outcomes[0].Error, Is.TypeOf<NullReferenceException>());
        if (mode == "wrong type") Assert.That(outcomes[0].Error, Is.TypeOf<InvalidCastException>());
    }

    [TestCase("visible type")]
    [TestCase("value type")]
    [TestCase("private signature")]
    [TestCase("private array")]
    [TestCase("volatile prefix")]
    [TestCase("caller inspection")]
    public void UnprovenPrivateOperationsKeepTheirOriginalBodyAndLocalTypes(string reason)
    {
        var module = ModuleDefinition.FromBytes(Compile(Source)); var owner = module.GetAllTypes().Single(type => type.Name == "Owner"); var hidden = owner.NestedTypes.Single(type => type.Name == "Hidden");
        var calls = module.GetAllTypes().Single(type => type.Name == "Calls"); var run = owner.Methods.Single(method => method.Name == "Run"); owner.Methods.Remove(run); calls.Methods.Add(run);
        if (reason == "visible type") hidden.IsNestedPublic = true;
        if (reason == "value type") hidden.BaseType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType");
        if (reason == "private signature") run.Signature!.ParameterTypes[0] = hidden.ToTypeSignature(false);
        if (reason == "private array") run.CilMethodBody!.LocalVariables.Add(new CilLocalVariable(new AsmResolver.DotNet.Signatures.SzArrayTypeSignature(hidden.ToTypeSignature(false))));
        if (reason == "volatile prefix") run.CilMethodBody!.Instructions.Insert(0, new AsmResolver.PE.DotNet.Cil.CilInstruction(AsmResolver.PE.DotNet.Cil.CilOpCodes.Volatile));
        if (reason == "caller inspection")
        {
            var address = hidden.Methods.Single(method => method.Name == "Address");
            address.CilMethodBody!.Instructions.Insert(0, new AsmResolver.PE.DotNet.Cil.CilInstruction(AsmResolver.PE.DotNet.Cil.CilOpCodes.Call,
                module.DefaultImporter.ImportMethod(typeof(MethodBase).GetMethod(nameof(MethodBase.GetCurrentMethod))!)));
            address.CilMethodBody.Instructions.Insert(1, new AsmResolver.PE.DotNet.Cil.CilInstruction(AsmResolver.PE.DotNet.Cil.CilOpCodes.Pop));
        }
        var before = Body(run); var locals = run.CilMethodBody!.LocalVariables.Select(local => local.VariableType.FullName).ToArray();
        CSharpPrivateReferenceBodies.Restore([module], Storage(module), []);
        Assert.That(Body(run), Is.EqualTo(before)); Assert.That(run.CilMethodBody.LocalVariables.Select(local => local.VariableType.FullName), Is.EqualTo(locals));
    }

    private static ModuleDefinition Storage(ModuleDefinition caller)
    {
        var assembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope); assembly.Modules.Add(module); return module;
    }
    private static string Body(MethodDefinition method) => method.CilMethodBody == null ? "" : string.Join("\n", method.CilMethodBody.Instructions.Select(instruction => instruction.ToString()));
    private static byte[] Image(ModuleDefinition module) { using var output = new MemoryStream(); module.Write(output); return output.ToArray(); }
    private static string Decompile(ModuleDefinition module, byte[] reference)
    {
        var directory = Path.Combine(Path.GetTempPath(), "PrivateReferences" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, "Cpp2IL.NativeReferences.dll"), reference);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(directory);
            resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(Image(module))); var settings = CsRecoveryOutputFormat.CreateDecompilerSettings(); settings.FileScopedNamespaces = false;
            var tree = new CSharpDecompiler(pe, resolver, settings).DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().ToArray()) attribute.Remove(); return tree.ToString();
        }
        finally { Directory.Delete(directory, true); }
    }
    private static byte[] Compile(string source, byte[]? bridge = null, string? name = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))).ToList<MetadataReference>();
        if (bridge != null) references.Add(MetadataReference.CreateFromImage(bridge));
        var compilation = CSharpCompilation.Create(name ?? "PrivateReferences" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output); Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }
}
