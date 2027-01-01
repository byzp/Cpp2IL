using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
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

public class CSharpFinalizerCallTests
{
    private const string Source = """
        public static class State {
            public static string Log = "";
            public static object Last;
            public static System.Exception BaseFailure, DerivedFailure;
        }
        public class Base {
            ~Base() { State.Log += "B"; State.Last = this; if (State.BaseFailure != null) throw State.BaseFailure; }
        }
        public class Derived : Base {
            ~Derived() { State.Log += "D"; if (State.DerivedFailure != null) throw State.DerivedFailure; }
        }
        public class Generic<T> : Base where T : class {
            static Generic() { State.Log += "C"; }
            ~Generic() { State.Log += typeof(T).Name; if (State.DerivedFailure != null) throw State.DerivedFailure; }
        }
        public class Any<T> : Base {
            public T Value;
            ~Any() { State.Log += typeof(T).Name; if (State.DerivedFailure != null) throw State.DerivedFailure; }
        }
        """;

    [TestCase(false, false, false, null)]
    [TestCase(false, true, false, null)]
    [TestCase(false, false, true, null)]
    [TestCase(false, true, true, null)]
    [TestCase(true, true, false, null)]
    [TestCase(true, true, true, null)]
    [TestCase(true, true, false, typeof(int))]
    [TestCase(true, true, true, typeof(int))]
    [TestCase(true, true, false, typeof(object))]
    [TestCase(true, true, true, typeof(object))]
    public void ExactReferenceCallsKeepDispatchIdentityNullTimingAndExceptions(bool genericOwner, bool virtualCall, bool nullReceiver, Type? argument)
    {
        var module = ModuleDefinition.FromBytes(Compile(Source));
        var ownerName = genericOwner ? argument == null ? "Generic`1" : "Any`1" : "Base";
        var owner = module.GetAllTypes().Single(type => type.Name == ownerName);
        var target = owner.Methods.Single(method => method.Name == "Finalize");
        var accessor = Accessor(owner, target, virtualCall);
        var bodies = module.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.Name == "Finalize")
            .ToDictionary(method => method.FullName, Body);
        var original = Image(module);
        var storage = Storage(module);
        var report = new List<string>();
        CSharpFinalizerCalls.Restore([module, storage], storage, report);
        var bridge = storage.GetAllTypes().Single(type => type.FullName == CSharpFinalizerCalls.HelperType).Methods.Single();
        Assert.That(bridge.Signature!.ParameterTypes.Single().ElementType, Is.EqualTo(A.ElementType.Object));
        Assert.That(bridge.GenericParameters.Count, Is.EqualTo(genericOwner ? 1 : 0));
        Assert.That(bridge.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == (virtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call)).Operand,
            Is.InstanceOf<IMethodDescriptor>().With.Property("Name").EqualTo("Finalize"));
        foreach (var finalizer in module.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.Name == "Finalize"))
            Assert.That(Body(finalizer), Is.EqualTo(bodies[finalizer.FullName]));
        CSharpFinalizerCalls.Restore([module, storage], storage, report);
        Assert.That(storage.GetAllTypes().Single(type => type.FullName == CSharpFinalizerCalls.HelperType).Methods, Has.Count.EqualTo(1));
        var bridgeImage = Image(storage);
        var restored = Image(module);
        var source = Decompile(module, bridgeImage);
        Assert.That(source, Does.Contain("NativeFinalizerCalls."));
        var rebuilt = Compile(source, bridgeImage, module.Assembly!.Name!);
        foreach (var failure in new[] { "none", "base", "derived", "both" })
        {
            var outcomes = new List<(string Log, Exception? Failure, bool SameReceiver)>();
            var baseFailure = new InvalidOperationException("base");
            var derivedFailure = new ArgumentException("derived");
            foreach (var image in new[] { original, restored, rebuilt })
            {
                var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
                try
                {
                    var reference = loader.LoadFromStream(new MemoryStream(bridgeImage));
                    loader.Resolving += (_, name) => name.Name == storage.Assembly!.Name ? reference : null;
                    var loaded = loader.LoadFromStream(new MemoryStream(image));
                    var state = loaded.GetType("State")!;
                    var runtimeOwner = loaded.GetType(ownerName)!;
                    if (genericOwner) runtimeOwner = runtimeOwner.MakeGenericType(argument ?? typeof(object));
                    var receiver = nullReceiver ? null : Activator.CreateInstance(genericOwner ? runtimeOwner : loaded.GetType("Derived")!);
                    if (receiver != null) GC.SuppressFinalize(receiver);
                    state.GetField("Log")!.SetValue(null, ""); state.GetField("Last")!.SetValue(null, new object());
                    state.GetField("BaseFailure")!.SetValue(null, failure is "base" or "both" ? baseFailure : null);
                    state.GetField("DerivedFailure")!.SetValue(null, failure is "derived" or "both" ? derivedFailure : null);
                    var wrapper = runtimeOwner.GetMethod(accessor.Name!)!;
                    // Invoke the instance wrapper with an exact direct CIL call.
                    // This also observes its legitimate null-this behavior.
                    var invoke = new DynamicMethod("InvokeWrapper", typeof(void), [typeof(object)], typeof(CSharpFinalizerCallTests).Module, true);
                    var il = invoke.GetILGenerator(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Castclass, runtimeOwner); il.Emit(OpCodes.Call, wrapper); il.Emit(OpCodes.Ret);
                    Exception? error = null;
                    try { ((Action<object?>)invoke.CreateDelegate(typeof(Action<object?>)))(receiver); }
                    catch (Exception caught) { error = caught; }
                    outcomes.Add(((string)state.GetField("Log")!.GetValue(null)!, error, ReferenceEquals(state.GetField("Last")!.GetValue(null), receiver)));
                    GC.KeepAlive(receiver);
                }
                finally { loader.Unload(); }
            }
            Assert.That(outcomes[1].Log, Is.EqualTo(outcomes[0].Log), failure);
            Assert.That(outcomes[2].Log, Is.EqualTo(outcomes[0].Log), failure);
            foreach (var actual in outcomes.Skip(1))
            {
                Assert.That(actual.SameReceiver, Is.EqualTo(outcomes[0].SameReceiver), failure);
                Assert.That(actual.Failure?.GetType(), Is.EqualTo(outcomes[0].Failure?.GetType()), failure);
                if (outcomes[0].Failure is not NullReferenceException) Assert.That(actual.Failure, Is.SameAs(outcomes[0].Failure), failure);
            }
        }
    }

    [TestCase("ordinary caller")]
    [TestCase("extra effect")]
    [TestCase("foreign owner")]
    [TestCase("wrong name")]
    public void OnlyAnExactGeneratedOwnerAccessorCanBeMoved(string reason)
    {
        var module = ModuleDefinition.FromBytes(Compile(Source));
        var owner = module.GetAllTypes().Single(type => type.Name == "Base");
        var target = owner.Methods.Single(method => method.Name == "Finalize");
        var wrapper = Accessor(owner, target, false);
        if (reason == "ordinary caller") wrapper.Name = "Ordinary";
        if (reason == "extra effect") wrapper.CilMethodBody!.Instructions.Insert(0, new CilInstruction(CilOpCodes.Call,
            module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!)));
        if (reason == "foreign owner") wrapper.CilMethodBody!.Instructions[1].Operand = module.GetAllTypes().Single(type => type.Name == "Derived").Methods.Single(method => method.Name == "Finalize");
        if (reason == "wrong name") target.Name = "Other";
        var before = Body(wrapper); var storage = Storage(module);
        CSharpFinalizerCalls.Restore([module, storage], storage, []);
        Assert.That(Body(wrapper), Is.EqualTo(before));
        Assert.That(storage.GetAllTypes().Any(type => type.FullName == CSharpFinalizerCalls.HelperType), Is.False);
    }

    [Test]
    public void AGenericDirectCallKeepsItsOriginalNullThisContextAndFinally()
    {
        var module = ModuleDefinition.FromBytes(Compile(Source));
        var owner = module.GetAllTypes().Single(type => type.Name == "Generic`1");
        var target = owner.Methods.Single(method => method.Name == "Finalize");
        var wrapper = Accessor(owner, target, false); var before = Body(wrapper); var storage = Storage(module);
        CSharpFinalizerCalls.Restore([module, storage], storage, []);
        Assert.That(Body(wrapper), Is.EqualTo(before));
        Assert.That(storage.GetAllTypes().Any(type => type.FullName == CSharpFinalizerCalls.HelperType), Is.False);
        var loaded = Assembly.Load(Image(module)); var closed = loaded.GetType("Generic`1")!.MakeGenericType(typeof(object));
        var invoke = new DynamicMethod("NullGenericWrapper", typeof(void), [typeof(object)], typeof(CSharpFinalizerCallTests).Module, true);
        var il = invoke.GetILGenerator(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Castclass, closed);
        il.Emit(OpCodes.Call, closed.GetMethod(wrapper.Name!)!); il.Emit(OpCodes.Ret);
        Assert.Throws<NullReferenceException>(() => ((Action<object?>)invoke.CreateDelegate(typeof(Action<object?>)))(null));
        Assert.That(loaded.GetType("State")!.GetField("Log")!.GetValue(null), Is.EqualTo("B"));
    }

    private static MethodDefinition Accessor(TypeDefinition owner, MethodDefinition target, bool virtualCall)
    {
        var method = new MethodDefinition("Cpp2IL_" + (virtualCall ? "InvokeVirtual" : "Invoke") + "Method_06000001",
            A.MethodAttributes.Public, MethodSignature.CreateInstance(target.Signature!.ReturnType)); owner.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody(); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        IMethodDescriptor called = owner.GenericParameters.Count == 0 ? target
            : new MemberReference(new GenericInstanceTypeSignature(owner, false, owner.GenericParameters.Select((_, index) =>
                (TypeSignature)new GenericParameterSignature(GenericParameterType.Type, index))).ToTypeDefOrRef(), target.Name, target.Signature);
        method.CilMethodBody.Instructions.Add(virtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call, called);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret); return method;
    }

    private static ModuleDefinition Storage(ModuleDefinition caller)
    {
        var assembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        assembly.Modules.Add(module); return module;
    }

    private static string Decompile(ModuleDefinition module, byte[] reference)
    {
        var directory = Path.Combine(Path.GetTempPath(), "FinalizerCalls" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, "Cpp2IL.NativeReferences.dll"), reference);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(Image(module)));
            var settings = CsRecoveryOutputFormat.CreateDecompilerSettings(); settings.FileScopedNamespaces = false;
            var tree = new CSharpDecompiler(pe, resolver, settings).DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().ToArray()) attribute.Remove();
            return tree.ToString();
        }
        finally { Directory.Delete(directory, true); }
    }

    private static string Body(MethodDefinition method) => string.Join("\n", method.CilMethodBody!.Instructions.Select(instruction => instruction.ToString()));
    private static byte[] Image(ModuleDefinition module) { using var output = new MemoryStream(); module.Write(output); return output.ToArray(); }
    private static byte[] Compile(string source, byte[]? bridge = null, string? name = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))).ToList<MetadataReference>();
        if (bridge != null) references.Add(MetadataReference.CreateFromImage(bridge));
        var compilation = CSharpCompilation.Create(name ?? "FinalizerCalls" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }
}
