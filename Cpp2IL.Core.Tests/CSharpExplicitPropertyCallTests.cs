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

public class CSharpExplicitPropertyCallTests
{
    private const string Source = """
        public static class Records {
            public static int Trace;
            public static object Last;
            public static System.Exception Failure;
        }
        public interface IValue { string Value { get; set; } }
        public class Owner : IValue {
            public string BaseValue = "base";
            string IValue.Value {
                get { Records.Trace = Records.Trace * 10 + 1; Records.Last = this; if (Records.Failure != null) throw Records.Failure; return BaseValue; }
                set { Records.Trace = Records.Trace * 10 + 2; Records.Last = this; if (Records.Failure != null) throw Records.Failure; BaseValue = value; }
            }
        }
        public class Derived : Owner, IValue {
            public string DerivedValue = "derived";
            string IValue.Value {
                get { Records.Trace = Records.Trace * 10 + 9; return DerivedValue; }
                set { Records.Trace = Records.Trace * 10 + 8; DerivedValue = value; }
            }
        }
        public class Generic<T> : IValue { string IValue.Value { get { return "generic"; } set {} } }
        public struct ValueOwner : IValue { string IValue.Value { get { return "value"; } set {} } }
        """;

    [TestCase(false, false, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, false)]
    [TestCase(false, true, true)]
    [TestCase(true, false, false)]
    [TestCase(true, false, true)]
    [TestCase(true, true, false)]
    [TestCase(true, true, true)]
    public void ExactBodyCallsRetainReimplementationNullTimingWritesAndExceptions(bool setter, bool virtualCall, bool nullReceiver)
    {
        var module = ModuleDefinition.FromBytes(Compile(Source)); var owner = module.GetAllTypes().Single(type => type.Name == "Owner");
        var target = owner.Methods.Single(method => method.Name == (setter ? "IValue.set_Value" : "IValue.get_Value"));
        var wrapper = Accessor(owner, target, virtualCall); var originalBody = Body(target); var original = Image(module);
        var storage = Storage(module); var report = new List<string>();
        CSharpExplicitPropertyCalls.Restore([module, storage], storage, report);
        Assert.That(report, Has.Count.EqualTo(1)); Assert.That(Body(target), Is.EqualTo(originalBody));
        var bridge = storage.GetAllTypes().Single(type => type.FullName == CSharpExplicitPropertyCalls.HelperType).Methods.Single();
        Assert.That(bridge.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == (virtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call)).Operand,
            Is.InstanceOf<IMethodDescriptor>().With.Property("Name").EqualTo(target.Name));
        CSharpExplicitPropertyCalls.Restore([module, storage], storage, report); Assert.That(report, Has.Count.EqualTo(1));
        var reference = Image(storage); var restored = Image(module); var rebuilt = Compile(Decompile(module, reference), reference, module.Assembly!.Name!);
        foreach (var fail in new[] { false, true })
        {
            var marker = new InvalidOperationException("marker");
            var outcomes = new List<(int Trace, bool SameReceiver, string? Return, string? BaseValue, string? DerivedValue, Exception? Error)>();
            foreach (var bytes in new[] { original, restored, rebuilt })
            {
                var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
                try
                {
                    var referenceAssembly = loader.LoadFromStream(new MemoryStream(reference));
                    loader.Resolving += (_, name) => name.Name == storage.Assembly!.Name ? referenceAssembly : null;
                    var loaded = loader.LoadFromStream(new MemoryStream(bytes)); var records = loaded.GetType("Records")!; var runtimeOwner = loaded.GetType("Owner")!;
                    var receiver = nullReceiver ? null : Activator.CreateInstance(loaded.GetType("Derived")!);
                    if (receiver != null)
                        Assert.That(loaded.GetType("IValue")!.GetProperty("Value")!.GetValue(receiver), Is.EqualTo("derived"));
                    records.GetField("Trace")!.SetValue(null, 0); records.GetField("Last")!.SetValue(null, new object());
                    records.GetField("Failure")!.SetValue(null, fail ? marker : null);
                    var invoke = new DynamicMethod("ExactWrapper", typeof(string), [typeof(object), typeof(string)], typeof(CSharpExplicitPropertyCallTests).Module, true);
                    var il = invoke.GetILGenerator(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Castclass, runtimeOwner);
                    if (setter) il.Emit(OpCodes.Ldarg_1);
                    il.Emit(OpCodes.Call, runtimeOwner.GetMethod(wrapper.Name!)!); if (setter) il.Emit(OpCodes.Ldstr, "set"); il.Emit(OpCodes.Ret);
                    Exception? error = null; string? result = null;
                    try { result = ((Func<object?, string, string>)invoke.CreateDelegate(typeof(Func<object?, string, string>)))(receiver, "updated"); }
                    catch (Exception caught) { error = caught; }
                    outcomes.Add(((int)records.GetField("Trace")!.GetValue(null)!, ReferenceEquals(records.GetField("Last")!.GetValue(null), receiver), result,
                        receiver == null ? null : (string?)runtimeOwner.GetField("BaseValue")!.GetValue(receiver),
                        receiver == null ? null : (string?)receiver.GetType().GetField("DerivedValue")!.GetValue(receiver), error));
                }
                finally { loader.Unload(); }
            }
            foreach (var actual in outcomes.Skip(1))
            {
                Assert.That(actual.Trace, Is.EqualTo(outcomes[0].Trace)); Assert.That(actual.SameReceiver, Is.EqualTo(outcomes[0].SameReceiver));
                Assert.That(actual.Return, Is.EqualTo(outcomes[0].Return)); Assert.That(actual.BaseValue, Is.EqualTo(outcomes[0].BaseValue));
                Assert.That(actual.DerivedValue, Is.EqualTo(outcomes[0].DerivedValue)); Assert.That(actual.Error?.GetType(), Is.EqualTo(outcomes[0].Error?.GetType()));
                if (outcomes[0].Error is not NullReferenceException) Assert.That(actual.Error, Is.SameAs(outcomes[0].Error));
            }
            Assert.That(outcomes[0].Trace, Is.EqualTo(nullReceiver && virtualCall ? 0 : setter ? 2 : 1));
            if (!nullReceiver) { Assert.That(outcomes[0].DerivedValue, Is.EqualTo("derived")); Assert.That(outcomes[0].BaseValue, Is.EqualTo(setter && !fail ? "updated" : "base")); }
            if (fail && !(nullReceiver && virtualCall)) Assert.That(outcomes[0].Error, Is.SameAs(marker));
            if (!fail && !nullReceiver) Assert.That(outcomes[0].Return, Is.EqualTo(setter ? "set" : "base"));
        }
    }

    [TestCase("ordinary helper")]
    [TestCase("extra effect")]
    [TestCase("foreign owner")]
    [TestCase("generic owner")]
    [TestCase("value owner")]
    [TestCase("caller inspection")]
    [TestCase("byref result")]
    public void UnprovenBodiesOrReceiversRetainTheirOriginalAccessors(string reason)
    {
        var module = ModuleDefinition.FromBytes(Compile(Source));
        var owner = module.GetAllTypes().Single(type => type.Name == (reason == "generic owner" ? "Generic`1" : reason == "value owner" ? "ValueOwner" : "Owner"));
        var target = owner.Methods.Single(method => method.Name == "IValue.get_Value"); var wrapper = Accessor(owner, target, false);
        if (reason == "ordinary helper") wrapper.Name = "Ordinary";
        if (reason == "extra effect") wrapper.CilMethodBody!.Instructions.Insert(0, new CilInstruction(CilOpCodes.Call,
            module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!)));
        if (reason == "foreign owner") wrapper.CilMethodBody!.Instructions[1].Operand = module.GetAllTypes().Single(type => type.Name == "Derived").Methods.Single(method => method.Name == "IValue.get_Value");
        if (reason == "caller inspection")
        {
            target.CilMethodBody!.Instructions.Insert(0, new CilInstruction(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(MethodBase).GetMethod(nameof(MethodBase.GetCurrentMethod))!)));
            target.CilMethodBody.Instructions.Insert(1, new CilInstruction(CilOpCodes.Pop));
        }
        if (reason == "byref result") target.Signature!.ReturnType = new ByReferenceTypeSignature(target.Signature.ReturnType);
        var before = Body(wrapper); var targetBefore = Body(target); var storage = Storage(module);
        CSharpExplicitPropertyCalls.Restore([module, storage], storage, []);
        Assert.That(Body(wrapper), Is.EqualTo(before)); Assert.That(Body(target), Is.EqualTo(targetBefore));
        Assert.That(storage.GetAllTypes().Any(type => type.FullName == CSharpExplicitPropertyCalls.HelperType), Is.False);
    }

    private static MethodDefinition Accessor(TypeDefinition owner, MethodDefinition target, bool virtualCall)
    {
        var method = new MethodDefinition("Cpp2IL_" + (virtualCall ? "InvokeVirtual" : "Invoke") + "Method_06000001", A.MethodAttributes.Public, target.Signature);
        owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody(); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        foreach (var parameter in method.Parameters.Where(parameter => !ReferenceEquals(parameter, method.Parameters.ThisParameter))) method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, parameter);
        method.CilMethodBody.Instructions.Add(virtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call, target); method.CilMethodBody.Instructions.Add(CilOpCodes.Ret); return method;
    }
    private static ModuleDefinition Storage(ModuleDefinition caller)
    {
        var assembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope); assembly.Modules.Add(module); return module;
    }
    private static string Decompile(ModuleDefinition module, byte[] reference)
    {
        var directory = Path.Combine(Path.GetTempPath(), "ExplicitCalls" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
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
    private static string Body(MethodDefinition method) => string.Join("\n", method.CilMethodBody!.Instructions.Select(instruction => instruction.ToString()));
    private static byte[] Image(ModuleDefinition module) { using var output = new MemoryStream(); module.Write(output); return output.ToArray(); }
    private static byte[] Compile(string source, byte[]? bridge = null, string? name = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))).ToList<MetadataReference>();
        if (bridge != null) references.Add(MetadataReference.CreateFromImage(bridge));
        var compilation = CSharpCompilation.Create(name ?? "ExplicitCalls" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output); Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }
}
