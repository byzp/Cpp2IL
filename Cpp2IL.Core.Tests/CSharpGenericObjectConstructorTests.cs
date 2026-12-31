using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpGenericObjectConstructorTests
{
    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void GenericListConstructorRetainsReceiverCapacityArgumentsAndFailures(bool genericMethod, bool constructorCaller)
    {
        var sourceDeclaration = constructorCaller
            ? "public class Calls" + (genericMethod ? "<T>" : "") + " { public Calls(System.Collections.Generic.List<"
                + (genericMethod ? "T" : "object") + "> receiver, int capacity) {} }"
            : "public static class Calls { public static void Run"
                + (genericMethod ? "<T>(System.Collections.Generic.List<T>" : "(System.Collections.Generic.List<object>")
                + " receiver, int capacity) {} }";
        var module = ModuleDefinition.FromBytes(Compile(sourceDeclaration));
        var method = module.GetAllTypes().Single(type => type.Name == (constructorCaller && genericMethod ? "Calls`1" : "Calls")).Methods.Single();
        var constructor = module.DefaultImporter.ImportMethod(typeof(List<object>).GetConstructor([typeof(int)])!);
        method.CilMethodBody = new CilMethodBody();
        if (constructorCaller)
        {
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!));
        }
        method.CilMethodBody.Instructions.Add(constructorCaller ? CilOpCodes.Ldarg_1 : CilOpCodes.Ldarg_0);
        method.CilMethodBody.Instructions.Add(constructorCaller ? CilOpCodes.Ldarg_2 : CilOpCodes.Ldarg_1);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Call, new MemberReference(method.Signature!.ParameterTypes[0].ToTypeDefOrRef(), constructor.Name, constructor.Signature));
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray()) module.CustomAttributes.Remove(attribute);
        var original = Image(module);
        var storageAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var storage = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)module.CorLibTypeFactory.CorLibScope);
        storageAssembly.Modules.Add(storage);
        CSharpGenericObjectConstructors.Restore([module, ModuleDefinition.FromFile(typeof(object).Assembly.Location), storage], storage, []);
        var bridge = storage.GetAllTypes().Single(type => type.FullName == CSharpExistingObjectConstructors.HelperType).Methods.Single();
        Assert.That(bridge.GenericParameters, Has.Count.EqualTo(1));
        Assert.That(bridge.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode == CilOpCodes.Call), Is.EqualTo(1));
        Assert.That(bridge.CilMethodBody.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call).Operand,
            Is.InstanceOf<IMethodDescriptor>().With.Property("Name").EqualTo(".ctor"));
        Assert.That(bridge.CilMethodBody.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Newobj), Is.False);
        CSharpGenericObjectConstructors.Restore([module, ModuleDefinition.FromFile(typeof(object).Assembly.Location), storage], storage, []);
        Assert.That(storage.GetAllTypes().Single(type => type.FullName == CSharpExistingObjectConstructors.HelperType).Methods, Has.Count.EqualTo(1));
        var directory = Path.Combine(Path.GetTempPath(), "GenericCtor" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            var bridgeImage = Image(storage); File.WriteAllBytes(Path.Combine(directory, storage.Name!), bridgeImage);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(Image(module)));
            var settings = CsRecoveryOutputFormat.CreateDecompilerSettings(); settings.FileScopedNamespaces = false;
            var tree = new CSharpDecompiler(pe, resolver, settings).DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().ToArray()) attribute.Remove();
            var source = tree.ToString();
            Assert.That(source, Does.Not.Contain("_002Ector"));
            Assert.That(source, Does.Contain("NativeConstructorCalls.Generic_Initialize_"));
            var rebuilt = Compile(source, bridgeImage);
            var value = new object();
            foreach (var capacity in new[] { -1, 0, 1, 31 })
            foreach (var state in new[] { "uninitialized", "initialized", "null" })
            {
                var results = new List<(Type? Failure, string? Parameter, int Count, int Capacity, object? Value)>();
                foreach (var image in new[] { original, Image(module), rebuilt })
                {
                    var loader = new AssemblyLoadContext("GenericCtor" + Guid.NewGuid().ToString("N"), true);
                    try
                    {
                        var loadedBridge = loader.LoadFromStream(new MemoryStream(bridgeImage));
                        loader.Resolving += (_, name) => name.Name == storage.Assembly!.Name ? loadedBridge : null;
                        var api = loader.LoadFromStream(new MemoryStream(image)).GetType(constructorCaller && genericMethod ? "Calls`1" : "Calls")!;
                        if (constructorCaller && genericMethod) api = api.MakeGenericType(typeof(object));
                        MethodBase run = constructorCaller ? api.GetConstructors().Single() : api.GetMethod("Run")!;
                        if (!constructorCaller && genericMethod) run = ((MethodInfo)run).MakeGenericMethod(typeof(object));
                        var receiver = state == "null" ? null : state == "initialized" ? new List<object> { value }
                            : (List<object>)RuntimeHelpers.GetUninitializedObject(typeof(List<object>));
                        Exception? failure = null;
                        try
                        {
                            if (run is ConstructorInfo invoked) invoked.Invoke([receiver, capacity]);
                            else run.Invoke(null, [receiver, capacity]);
                        }
                        catch (TargetInvocationException error) { failure = error.InnerException; }
                        GC.Collect();
                        var count = receiver?.Count ?? -1;
                        var actualCapacity = receiver == null || state == "uninitialized" && failure != null ? -1 : receiver.Capacity;
                        results.Add((failure?.GetType(), (failure as ArgumentException)?.ParamName, count, actualCapacity, count > 0 && actualCapacity > 0 ? receiver![0] : null));
                    }
                    finally { loader.Unload(); }
                }
                Assert.That(results[1], Is.EqualTo(results[0]), state + " " + capacity);
                Assert.That(results[2], Is.EqualTo(results[0]), state + " " + capacity);
                if (capacity < 0 && state == "initialized") Assert.That(results[0].Value, Is.SameAs(value));
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    [Test]
    public void AGenericFrameworkBaseConstructorKeepsItsOriginalChain()
    {
        var module = ModuleDefinition.FromBytes(Compile("public class Derived<T> : System.Collections.Generic.List<T> { public Derived(int capacity) : base(capacity) { } }"));
        var method = module.GetAllTypes().Single(type => type.Name == "Derived`1").Methods.Single();
        var call = method.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call);
        var original = call.Operand;
        var storageAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var storage = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)module.CorLibTypeFactory.CorLibScope);
        storageAssembly.Modules.Add(storage);
        CSharpGenericObjectConstructors.Restore([module, ModuleDefinition.FromFile(typeof(object).Assembly.Location), storage], storage, []);
        Assert.That(call.Operand, Is.SameAs(original));
        Assert.That(storage.GetAllTypes().Any(type => type.FullName == CSharpExistingObjectConstructors.HelperType), Is.False);
    }

    private static byte[] Image(ModuleDefinition module) { using var image = new MemoryStream(); module.Write(image); return image.ToArray(); }
    private static byte[] Compile(string source, byte[]? bridge = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))).ToList<MetadataReference>();
        if (bridge != null) references.Add(MetadataReference.CreateFromImage(bridge));
        var compilation = CSharpCompilation.Create("GenericCtor" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics));
        return output.ToArray();
    }
}
