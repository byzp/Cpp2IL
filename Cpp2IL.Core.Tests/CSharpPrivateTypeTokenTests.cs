using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class CSharpPrivateTypeTokenTests
{
    private const string Source = """
        public static class Records { public static int Initialized; public static System.Exception Failure; }
        public class Owner {
            private class Hidden {
                static Hidden() { Records.Initialized++; if (Records.Failure != null) throw Records.Failure; }
            }
            public static System.RuntimeTypeHandle Get() { return typeof(Hidden).TypeHandle; }
        }
        public class Calls {}
        """;

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void TokenIdentityAndDeferredInitializationRetainOriginalVisibilityAndFailures(bool valueType, bool fail)
    {
        var (module, target, get) = Fixture(valueType); var before = Body(target.Methods.Single(method => method.Name == ".cctor"));
        var original = Image(module); var storage = Storage(module); var report = new List<string>();
        CSharpPrivateTypeTokens.Restore([module, storage], storage, report); Assert.That(report, Has.Count.EqualTo(1));
        Assert.That(target.IsNestedPrivate, Is.True); Assert.That(Body(target.Methods.Single(method => method.Name == ".cctor")), Is.EqualTo(before));
        var bridge = storage.GetAllTypes().Single(type => type.FullName == CSharpPrivateTypeTokens.HelperType).Methods.Single();
        Assert.That(bridge.Signature!.ReturnType.FullName, Is.EqualTo("System.RuntimeTypeHandle"));
        Assert.That(bridge.CilMethodBody!.Instructions, Has.Count.EqualTo(2));
        Assert.That(bridge.CilMethodBody.Instructions[0].OpCode, Is.EqualTo(CilOpCodes.Ldtoken));
        CSharpPrivateTypeTokens.Restore([module, storage], storage, report); Assert.That(report, Has.Count.EqualTo(1));
        var reference = Image(storage); var restored = Image(module); var source = Decompile(module, reference);
        Assert.That(source, Does.Contain("NativePrivateTypeTokens."));
        var rebuilt = Compile(source, reference, module.Assembly!.Name!);
        var marker = new InvalidOperationException("initializer");
        foreach (var bytes in new[] { original, restored, rebuilt })
        {
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                var referenceAssembly = loader.LoadFromStream(new MemoryStream(reference));
                loader.Resolving += (_, name) => name.Name == storage.Assembly!.Name ? referenceAssembly : null;
                var loaded = loader.LoadFromStream(new MemoryStream(bytes)); var records = loaded.GetType("Records")!; var calls = loaded.GetType("Calls")!;
                records.GetField("Failure")!.SetValue(null, fail ? marker : null);
                var handle = (RuntimeTypeHandle)calls.GetMethod(get.Name!)!.Invoke(null, null)!; var type = Type.GetTypeFromHandle(handle)!;
                Assert.That(type, Is.SameAs(loaded.GetType("Owner+Hidden"))); Assert.That(type.IsNestedPrivate, Is.True);
                Assert.That(type.IsValueType, Is.EqualTo(valueType)); Assert.That(records.GetField("Initialized")!.GetValue(null), Is.Zero);
                Assert.That((RuntimeTypeHandle)calls.GetMethod(get.Name!)!.Invoke(null, null)!, Is.EqualTo(handle));
                for (var repeat = 0; repeat < 2; repeat++)
                {
                    if (fail)
                    {
                        var exception = Assert.Throws<TargetInvocationException>(() => calls.GetMethod("Initialize")!.Invoke(null, null));
                        Assert.That(exception!.InnerException, Is.TypeOf<TypeInitializationException>());
                        Assert.That(exception.InnerException!.InnerException, Is.SameAs(marker));
                    }
                    else calls.GetMethod("Initialize")!.Invoke(null, null);
                    Assert.That(records.GetField("Initialized")!.GetValue(null), Is.EqualTo(1));
                    Assert.That((RuntimeTypeHandle)calls.GetMethod(get.Name!)!.Invoke(null, null)!, Is.EqualTo(handle));
                }
            }
            finally { loader.Unload(); }
        }
    }

    [TestCase("own scope")]
    [TestCase("public type")]
    [TestCase("generic owner")]
    [TestCase("foreign scope")]
    [TestCase("method token")]
    public void ATokenWithoutAnExactInaccessibleClosedTypeRemainsUnchanged(string reason)
    {
        var (module, target, get) = Fixture(false); var storage = Storage(module);
        if (reason == "own scope") { get.DeclaringType!.Methods.Remove(get); target.DeclaringType!.Methods.Add(get); }
        if (reason == "public type") target.IsNestedPublic = true;
        if (reason == "generic owner") target.DeclaringType!.GenericParameters.Add(new GenericParameter("T"));
        if (reason == "foreign scope") get.CilMethodBody!.Instructions[0].Operand = new TypeReference(
            new AsmResolver.DotNet.AssemblyReference("Foreign", new Version(1, 0, 0, 0)), "", "Owner").CreateTypeReference("", "Hidden");
        if (reason == "method token") get.CilMethodBody!.Instructions[0].Operand = target.Methods.Single(method => method.Name == ".cctor");
        var before = Body(get); CSharpPrivateTypeTokens.Restore([module, storage], storage, []);
        Assert.That(Body(get), Is.EqualTo(before)); Assert.That(storage.GetAllTypes().Any(type => type.FullName == CSharpPrivateTypeTokens.HelperType), Is.False);
    }

    private static (ModuleDefinition Module, TypeDefinition Target, MethodDefinition Get) Fixture(bool valueType)
    {
        var module = ModuleDefinition.FromBytes(Compile(valueType ? Source.Replace("private class Hidden", "private struct Hidden") : Source));
        var owner = module.GetAllTypes().Single(type => type.Name == "Owner"); var hidden = owner.NestedTypes.Single();
        var calls = module.GetAllTypes().Single(type => type.Name == "Calls"); var get = owner.Methods.Single(method => method.Name == "Get");
        owner.Methods.Remove(get); calls.Methods.Add(get); get.CilMethodBody = new CilMethodBody();
        get.CilMethodBody.Instructions.Add(CilOpCodes.Ldtoken, hidden); get.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var initialize = new MethodDefinition("Initialize", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        calls.Methods.Add(initialize); initialize.CilMethodBody = new CilMethodBody(); initialize.CilMethodBody.Instructions.Add(CilOpCodes.Call, get);
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(System.Runtime.CompilerServices.RuntimeHelpers).GetMethod("RunClassConstructor")!));
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Ret); return (module, hidden, get);
    }
    private static ModuleDefinition Storage(ModuleDefinition caller)
    {
        var assembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        assembly.Modules.Add(module); return module;
    }
    private static string Body(MethodDefinition method) => string.Join("\n", method.CilMethodBody!.Instructions.Select(instruction => instruction.ToString()));
    private static byte[] Image(ModuleDefinition module) { using var output = new MemoryStream(); module.Write(output); return output.ToArray(); }
    private static string Decompile(ModuleDefinition module, byte[] reference)
    {
        var directory = Path.Combine(Path.GetTempPath(), "PrivateTokens" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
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
        var compilation = CSharpCompilation.Create(name ?? "PrivateTokens" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output); Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }
}
