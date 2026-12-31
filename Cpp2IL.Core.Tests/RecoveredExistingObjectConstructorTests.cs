using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using SignatureComparer = AsmResolver.DotNet.Signatures.SignatureComparer;

namespace Cpp2IL.Core.Tests;

public class RecoveredExistingObjectConstructorTests
{
    [Test]
    public void NamedBaseTypesKeepTheirOriginalCoreScopeDuringConstructorAnalysis()
    {
        var module = ModuleDefinition.FromBytes(Compile("public class Base { } public class Calls : Base { public Calls() { } }"));
        var originalCore = new ModuleDefinition("mscorlib.dll");
        new AssemblyDefinition("mscorlib", new Version(4, 0, 0, 0)).Modules.Add(originalCore);
        var root = new TypeDefinition("System", "Object", A.TypeAttributes.Public, null);
        originalCore.TopLevelTypes.Add(root);
        var parent = module.GetAllTypes().Single(type => type.Name == "Base");
        parent.BaseType = module.DefaultImporter.ImportType(root);
        var child = module.GetAllTypes().Single(type => type.Name == "Calls");
        child.BaseType = parent;
        var method = child.Methods.Single();
        var runtime = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var target = runtime.GetAllTypes().Single(type => type.FullName == "System.InvalidOperationException");
        var definitions = new[] { module, originalCore, runtime }.ToDictionary(assembly => assembly.Assembly!.Name!.ToString(),
            assembly => assembly.GetAllTypes().ToDictionary(type => type.FullName));
        Assert.That(SignatureComparer.Default.Equals(parent.BaseType, root), Is.True);
        Assert.That(CSharpExistingObjectConstructors.IsConstructorChain(method, target, definitions), Is.False);
        Assert.That(parent.BaseType.Scope, Is.TypeOf<AsmResolver.DotNet.AssemblyReference>());
        Assert.That(((AsmResolver.DotNet.AssemblyReference)parent.BaseType.Scope!).Name!.ToString(), Is.EqualTo("mscorlib"));
    }

    [TestCase("Exception")]
    [TestCase("Inner")]
    [TestCase("ArgumentNull")]
    [TestCase("ArgumentNullMessage")]
    [TestCase("InvalidOperation")]
    public void UnmodifiedSourcePreservesExistingReceiverArgumentsAndFailureTiming(string name)
    {
        var module = Fixture();
        var originalImage = Write(module);
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var storage = Storage(module);
        CSharpExistingObjectConstructors.Restore([module, core, storage], storage, []);
        Assert.That(storage.AssemblyReferences.Any(reference => reference.Name == module.Assembly!.Name), Is.False);
        var helpers = storage.GetAllTypes().Single(type => type.FullName == CSharpExistingObjectConstructors.HelperType);
        Assert.That(helpers.Methods, Is.Not.Empty);
        Assert.That(helpers.Methods.All(method => method.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode == CilOpCodes.Call) == 1), Is.True);
        var initialCount = helpers.Methods.Count;
        CSharpExistingObjectConstructors.Restore([module, core, storage], storage, []);
        Assert.That(helpers.Methods, Has.Count.EqualTo(initialCount));
        var root = Path.Combine(Path.GetTempPath(), "cpp2il-existing-ctor-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(root);
        try
        {
            var storageImage = Write(storage);
            var helperPath = Path.Combine(root, storage.Name!);
            File.WriteAllBytes(helperPath, storageImage);
            var resolver = new UniversalAssemblyResolver(Path.Combine(root, module.Name!), false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(Write(module)));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            var source = decompiler.DecompileWholeModuleAsString();
            Assert.That(source, Does.Contain("NativeConstructorCalls.Initialize_"));
            Assert.That(source, Does.Not.Contain("_002Ector"));
            var rebuilt = Compile(source, helperPath);
            foreach (var text in new[] { "message", "", null, "fail" })
            foreach (var scenario in new[] { "uninitialized", "initialized", "subclass", "null", "receiver failure" })
            {
                var results = new List<(Type? Failure, string? Message, string? Param, int HResult, Exception? Inner, int Trace)>();
                var inner = new Exception("inner identity");
                foreach (var image in new[] { originalImage, rebuilt })
                {
                    var loader = new AssemblyLoadContext("ExistingCtor" + Guid.NewGuid().ToString("N"), true);
                    try
                    {
                        loader.LoadFromStream(new MemoryStream(storageImage));
                        var calls = loader.LoadFromStream(new MemoryStream(image)).GetType("Tests.Calls")!;
                        var method = calls.GetMethod(name)!;
                        var receiverType = method.GetParameters()[0].ParameterType;
                        if (scenario == "subclass" && receiverType == typeof(Exception)) receiverType = typeof(InvalidOperationException);
                        Exception? receiver = scenario == "null" ? null : scenario == "initialized"
                            ? (Exception)Activator.CreateInstance(receiverType, "old message")! : (Exception)RuntimeHelpers.GetUninitializedObject(receiverType);
                        calls.GetField("FailReceiver")!.SetValue(null, scenario == "receiver failure");
                        Exception? failure = null;
                        var arguments = name == "Inner" ? new object?[] { receiver, text, inner } : new object?[] { receiver, text };
                        try { method.Invoke(null, arguments); }
                        catch (TargetInvocationException exception) { failure = exception.InnerException; }
                        Assert.That(calls.GetField("Seen")!.GetValue(null), Is.SameAs(receiver));
                        GC.Collect();
                        Assert.That(calls.GetField("Seen")!.GetValue(null), Is.SameAs(receiver));
                        results.Add((failure?.GetType(), receiver?.Message, (receiver as ArgumentException)?.ParamName,
                            receiver?.HResult ?? 0, receiver?.InnerException, (int)calls.GetField("Trace")!.GetValue(null)!));
                        if (receiver != null) Assert.That(receiver.GetType(), Is.EqualTo(receiverType));
                    }
                    finally { loader.Unload(); }
                }
                Assert.That(results[1], Is.EqualTo(results[0]), $"{name}, {scenario}, {text}");
                Assert.That(results[0].Trace, Is.EqualTo(scenario == "receiver failure" ? 1 : 12));
            }
        }
        finally { Directory.Delete(root, true); }
    }

    [Test]
    public void PublicObjectConstructorDoesNotInventANullCheck()
    {
        var module = Fixture();
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var storage = Storage(module);
        CSharpExistingObjectConstructors.Restore([module, core, storage], storage, []);
        var helper = storage.GetAllTypes().Single(type => type.FullName == CSharpExistingObjectConstructors.HelperType).Methods
            .Single(method => method.Signature!.ParameterTypes.Count == 1 && method.Signature.ParameterTypes[0].FullName == "System.Object");
        var loader = new AssemblyLoadContext("ObjectCtor", true);
        try
        {
            var loaded = loader.LoadFromStream(new MemoryStream(Write(storage)));
            loaded.GetType(CSharpExistingObjectConstructors.HelperType)!.GetMethod(helper.Name!)!.Invoke(null, [null]);
        }
        finally { loader.Unload(); }
    }

    [Test]
    public void ArrayConstructorArgumentsRetainTheirStorageAndNullFailureOrder()
    {
        var module = ModuleDefinition.FromBytes(Compile("public static class Calls { public static void Initialize(System.IO.MemoryStream receiver, byte[] data) {} }"));
        var method = module.GetAllTypes().Single(type => type.Name == "Calls").Methods.Single();
        method.CilMethodBody = new CilMethodBody();
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_0);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(MemoryStream).GetConstructor([typeof(byte[]), typeof(bool)])!));
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var original = Write(module);
        var storage = Storage(module);
        CSharpExistingObjectConstructors.Restore([module, ModuleDefinition.FromFile(typeof(object).Assembly.Location), storage], storage, []);
        var root = Path.Combine(Path.GetTempPath(), "cpp2il-array-ctor-" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(root);
        try
        {
            var helper = Path.Combine(root, storage.Name!); var storageImage = Write(storage); File.WriteAllBytes(helper, storageImage);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(Write(module)));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            var source = decompiler.DecompileWholeModuleAsString();
            var rebuilt = Compile(source, helper);
            foreach (var nullReceiver in new[] { false, true })
            foreach (var nullData in new[] { false, true })
            {
                var results = new List<(Type? Failure, long Length, int First)>();
                foreach (var image in new[] { original, rebuilt })
                {
                    var loader = new AssemblyLoadContext("ArrayCtor", true);
                    try
                    {
                        loader.LoadFromStream(new MemoryStream(storageImage));
                        var call = loader.LoadFromStream(new MemoryStream(image)).GetType("Calls")!.GetMethod("Initialize")!;
                        var receiver = nullReceiver ? null : (MemoryStream)RuntimeHelpers.GetUninitializedObject(typeof(MemoryStream));
                        var data = nullData ? null : new byte[] { 11, 23, 37 };
                        Exception? failure = null;
                        try { call.Invoke(null, [receiver, data]); } catch (TargetInvocationException exception) { failure = exception.InnerException; }
                        if (failure == null) { data![0] = 47; Assert.That(receiver!.ReadByte(), Is.EqualTo(47)); receiver.Position = 0; }
                        results.Add((failure?.GetType(), failure == null ? receiver!.Length : -1, failure == null ? receiver!.ReadByte() : -1));
                    }
                    finally { loader.Unload(); }
                }
                Assert.That(results[1], Is.EqualTo(results[0]));
            }
        }
        finally { Directory.Delete(root, true); }
    }

    [Test]
    public void ConstructorChainsAndUnsupportedFrameworkSignaturesStayExplicit()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            public class Middle : System.Exception { public Middle(string message) : base(message) {} }
            public class Derived : Middle { public Derived(string message) : base(message) {} }
            public static class Unsupported {
                public static void Protected(System.Exception receiver, System.Runtime.Serialization.SerializationInfo info, System.Runtime.Serialization.StreamingContext context) {}
                public static void String(string receiver, char[] data) {}
                public static void Generic(System.Collections.Generic.List<object> receiver) {}
            }
            """));
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var derived = module.GetAllTypes().Single(type => type.Name == "Derived").Methods.Single(method => method.Name == ".ctor");
        derived.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call).Operand = module.DefaultImporter.ImportMethod(typeof(Exception).GetConstructor([typeof(string)])!);
        foreach (var method in module.GetAllTypes().Single(type => type.Name == "Unsupported").Methods)
        {
            method.CilMethodBody = new CilMethodBody(); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            var name = method.Name!.ToString();
            if (name != "Generic") method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            if (name == "Protected") method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_2);
            var constructor = name switch {
                "String" => typeof(string).GetConstructor([typeof(char[])])!,
                "Generic" => typeof(List<object>).GetConstructor(Type.EmptyTypes)!,
                _ => typeof(Exception).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic, null,
                    [typeof(System.Runtime.Serialization.SerializationInfo), typeof(System.Runtime.Serialization.StreamingContext)], null)!,
            };
            method.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(constructor)); method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        var beforeImage = Write(module);
        var storage = Storage(module);
        CSharpExistingObjectConstructors.Restore([module, ModuleDefinition.FromFile(typeof(object).Assembly.Location), storage], storage, []);
        Assert.That(Write(module), Is.EqualTo(beforeImage));
        using var pe = new PEFile(module.Name!, new MemoryStream(Write(module)));
        var tree = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsSingleFile();
        var calls = tree.Descendants.OfType<InvocationExpression>().Where(call => call.GetSymbol() is IMethod { IsConstructor: true }).ToArray();
        Assert.That(calls, Has.Length.EqualTo(3));
        var before = calls.Select(call => call.ToString()).ToArray();
        var initializers = tree.Descendants.OfType<ConstructorInitializer>().ToArray();
        var beforeInitializers = initializers.Select(initializer => initializer.ToString()).ToArray();
        Assert.That(initializers, Is.Not.Empty);
        Assert.That(calls.Select(call => call.ToString()), Is.EqualTo(before));
        Assert.That(initializers.Select(initializer => initializer.ToString()), Is.EqualTo(beforeInitializers));
    }

    private static ModuleDefinition Fixture()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public static class Calls {
                    public static System.Exception Seen; public static int Trace; public static bool FailReceiver;
                    private static System.Exception Receiver(System.Exception value) {
                        Seen = value; Trace = Trace * 10 + 1;
                        if (FailReceiver) throw new System.InvalidOperationException("receiver"); return value;
                    }
                    private static string Argument(string value) {
                        Trace = Trace * 10 + 2; if (value == "fail") throw new System.ArgumentException("argument"); return value;
                    }
                    public static void Exception(System.Exception receiver, string message) {}
                    public static void Inner(System.Exception receiver, string message, System.Exception inner) {}
                    public static void ArgumentNull(System.ArgumentNullException receiver, string name) {}
                    public static void ArgumentNullMessage(System.ArgumentNullException receiver, string message) {}
                    public static void InvalidOperation(System.InvalidOperationException receiver, string message) {}
                    public static void Object(object receiver) {}
                }
            }
            """));
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var calls = module.GetAllTypes().Single(type => type.FullName == "Tests.Calls");
        foreach (var method in calls.Methods.Where(method => method.IsPublic))
        {
            var body = method.CilMethodBody = new CilMethodBody();
            body.Instructions.Add(CilOpCodes.Ldarg_0);
            ConstructorInfo constructor;
            if (method.Name == "Object") constructor = typeof(object).GetConstructor(Type.EmptyTypes)!;
            else
            {
                body.Instructions.Add(CilOpCodes.Call, calls.Methods.Single(method => method.Name == "Receiver"));
                if (method.Name == "ArgumentNull" || method.Name == "ArgumentNullMessage") body.Instructions.Add(CilOpCodes.Castclass, module.DefaultImporter.ImportType(typeof(ArgumentNullException)));
                if (method.Name == "InvalidOperation") body.Instructions.Add(CilOpCodes.Castclass, module.DefaultImporter.ImportType(typeof(InvalidOperationException)));
                body.Instructions.Add(CilOpCodes.Ldarg_1);
                body.Instructions.Add(CilOpCodes.Call, calls.Methods.Single(method => method.Name == "Argument"));
                if (method.Name == "Inner") body.Instructions.Add(CilOpCodes.Ldarg_2);
                if (method.Name == "ArgumentNullMessage") body.Instructions.Add(CilOpCodes.Ldstr, "custom message");
                constructor = method.Name!.ToString() switch
                {
                    "Inner" => typeof(Exception).GetConstructor([typeof(string), typeof(Exception)])!,
                    "ArgumentNull" => typeof(ArgumentNullException).GetConstructor([typeof(string)])!,
                    "ArgumentNullMessage" => typeof(ArgumentNullException).GetConstructor([typeof(string), typeof(string)])!,
                    "InvalidOperation" => typeof(InvalidOperationException).GetConstructor([typeof(string)])!,
                    _ => typeof(Exception).GetConstructor([typeof(string)])!,
                };
            }
            body.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(constructor));
            body.Instructions.Add(CilOpCodes.Ret);
        }
        return module;
    }

    private static ModuleDefinition Storage(ModuleDefinition source)
    {
        var assembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)source.CorLibTypeFactory.CorLibScope);
        assembly.Modules.Add(module); return module;
    }

    private static byte[] Write(ModuleDefinition module) { using var stream = new MemoryStream(); module.Write(stream); return stream.ToArray(); }
    private static byte[] Compile(string source, string? helper = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))).ToList();
        if (helper != null) references.Add(MetadataReference.CreateFromFile(helper));
        var compilation = CSharpCompilation.Create("ExistingConstructors" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.CSharp10))], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var stream = new MemoryStream(); var result = compilation.Emit(stream);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics));
        return stream.ToArray();
    }
}
