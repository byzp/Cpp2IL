using System;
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
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class RecoveredObjectConstructorTests
{
    [TestCase("plain")]
    [TestCase("generic cctor")]
    [TestCase("own cctor")]
    [TestCase("inspected caller")]
    [TestCase("inspected generic cctor")]
    [TestCase("copy constructor")]
    [TestCase("wrong generic scope")]
    [TestCase("constructor caller")]
    [TestCase("null tolerant")]
    [TestCase("nonpublic target")]
    [TestCase("fake core type")]
    [TestCase("module initializer")]
    [TestCase("deferred element cctor")]
    [TestCase("native callee")]
    [TestCase("nonvirtual dispatch")]
    [TestCase("final dispatch")]
    [TestCase("sealed dispatch")]
    [TestCase("open virtual dispatch")]
    [TestCase("inspected nonvirtual dispatch")]
    [TestCase("inspected final dispatch")]
    public void ExistingReceiverCallsKeepGenericBaseStateArgumentsAndFailures(string scenario)
    {
        var code = """
            public static class Records {
                public static object Published;
                public static int Trace;
                public static int Initializations;
                public static System.Exception Failure;
                public static System.Reflection.Assembly Caller;
                public static Outer.Value Receiver(Outer.Value value) { Trace = Trace * 10 + 1; return value; }
                public static int Mode(int value) { Trace = Trace * 10 + 2; return value; }
                public static string Text(string value) { Trace = Trace * 10 + 3; return value; }
            }
            public class Base<T> : System.Collections.Generic.Dictionary<string,T> {
                BASECCTOR
                BASEMETHOD
                public System.Collections.Generic.List<T> Items;
                public Base() BASEINITIALIZER {
                    System.Threading.Thread.MemoryBarrier();
                    Items = new System.Collections.Generic.List<T>();
                }
            }
            public class Outer {
                public class Value : Base<string> {
                    OWNCCTOR
                    EXTRAMETHOD
                    public int Count;
                    public string Name;
                    public Value(int mode, string text) {
                        INSPECT
                        Records.Trace = Records.Trace * 10 + 4;
                        Records.Published = this;
                        Count = mode;
                        Name = text;
                        if (mode < 0) throw Records.Failure;
                    }
                }
            }
            public static class Calls {
                public static void Initialize(Outer.Value value, int mode, string text) { }
            }
            """.Replace("BASECCTOR", scenario switch
            {
                "generic cctor" => "static Base() { Records.Initializations++; }",
                "inspected generic cctor" => "static Base() { Records.Caller = System.Reflection.Assembly.GetCallingAssembly(); }",
                _ => "",
            }).Replace("OWNCCTOR", scenario == "own cctor" ? "static Value() { Records.Initializations++; }" : "")
            .Replace("INSPECT", scenario == "inspected caller" ? "Records.Caller = System.Reflection.Assembly.GetCallingAssembly();" : "")
            .Replace("BASEINITIALIZER", scenario == "copy constructor" ? ": base(new System.Collections.Generic.Dictionary<string,T>())" : "")
            .Replace("BASEMETHOD", scenario is "final dispatch" or "sealed dispatch" or "inspected final dispatch"
                ? "public virtual int CopyCount(int value) { return value + 100; }" : "")
            .Replace("EXTRAMETHOD", scenario.EndsWith("dispatch", StringComparison.Ordinal)
                ? "public " + (scenario is "final dispatch" or "inspected final dispatch" ? "sealed override "
                    : scenario == "sealed dispatch" ? "override " : scenario == "open virtual dispatch" ? "virtual " : "")
                    + "int CopyCount(int value) { "
                    + (scenario.StartsWith("inspected", StringComparison.Ordinal) ? "Records.Caller = System.Reflection.Assembly.GetCallingAssembly(); " : "")
                    + "return value; }" : "");
        if (scenario.EndsWith("dispatch", StringComparison.Ordinal)) code = code.Replace("Count = mode;", "Count = CopyCount(mode);");
        if (scenario == "sealed dispatch") code = code.Replace("public class Value :", "public sealed class Value :");
        if (scenario == "constructor caller") code = code.Replace("public static class Calls", "public class Calls")
            .Replace("public static void Initialize(Outer.Value value, int mode, string text)", "public Calls(Outer.Value value, int mode, string text)");
        if (scenario == "null tolerant") code = code.Replace("public class Value : Base<string>", "public class Value")
            .Replace("Count = mode;", "").Replace("Name = text;", "");
        if (scenario == "nonpublic target") code = code.Replace("public Value(int mode", "internal Value(int mode");
        if (scenario == "fake core type") code += "namespace System.Collections.Generic { public class List<T> { public List() { Records.Caller = System.Reflection.Assembly.GetCallingAssembly(); } } }";
        if (scenario == "deferred element cctor") code = code.Replace("Value : Base<string>", "Value : Base<Deferred>")
            .Replace("Dictionary<string,T>", "Dictionary<T,T>")
            + "public class Deferred { static Deferred() { Records.Initializations += 101; Records.Caller = System.Reflection.Assembly.GetCallingAssembly(); } }";
        var name = "RecoveredCtor" + Guid.NewGuid().ToString("N");
        var module = ModuleDefinition.FromBytes(Compile(name, code));
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var valueType = module.GetAllTypes().Single(type => type.FullName == "Outer+Value");
        var ctor = valueType.Methods.Single(method => method.Name == ".ctor");
        if (scenario.EndsWith("dispatch", StringComparison.Ordinal))
        {
            var dispatch = ctor.CilMethodBody!.Instructions.Single(instruction => instruction.Operand is IMethodDescriptor { Name: var member } && member == "CopyCount");
            dispatch.OpCode = CilOpCodes.Callvirt;
            dispatch.Operand = valueType.Methods.Single(method => method.Name == "CopyCount");
        }
        var records = module.GetAllTypes().Single(type => type.Name == "Records");
        if (scenario == "module initializer")
        {
            var initializer = new MethodDefinition(".cctor", A.MethodAttributes.Static | A.MethodAttributes.Private | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            module.GetAllTypes().Single(type => type.Name == "<Module>").Methods.Add(initializer);
            initializer.CilMethodBody = new CilMethodBody();
            initializer.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(Assembly).GetMethod("GetCallingAssembly")!));
            initializer.CilMethodBody.Instructions.Add(CilOpCodes.Pop); initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var initialize = module.GetAllTypes().Single(type => type.Name == "Calls").Methods.Single();
        initialize.CilMethodBody = new CilMethodBody();
        var il = initialize.CilMethodBody.Instructions;
        if (scenario == "constructor caller")
        { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!)); }
        il.Add(scenario == "constructor caller" ? CilOpCodes.Ldarg_1 : CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Receiver"));
        il.Add(scenario == "constructor caller" ? CilOpCodes.Ldarg_2 : CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Mode"));
        il.Add(scenario == "constructor caller" ? CilOpCodes.Ldarg_3 : CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Text"));
        il.Add(CilOpCodes.Call, ctor); il.Add(CilOpCodes.Ret);
        if (scenario == "wrong generic scope")
        {
            var parent = module.GetAllTypes().Single(type => type.Name == "Base`1");
            var wrongAssembly = new AsmResolver.DotNet.AssemblyReference(module.Assembly!.Name, new Version(9, 0, 0, 0));
            module.AssemblyReferences.Add(wrongAssembly);
            var wrong = new GenericInstanceTypeSignature(wrongAssembly.CreateTypeReference("", parent.Name!.ToString()), false, [module.CorLibTypeFactory.String]);
            ctor.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call && instruction.Operand is IMethodDescriptor { Name: var member } && member == ".ctor")
                .Operand = new MemberReference(wrong.ToTypeDefOrRef(), ".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        }
        if (scenario == "native callee") ctor.IsInternalCall = true;
        var original = Write(module);
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var storage = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)module.CorLibTypeFactory.CorLibScope);
        new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0)).Modules.Add(storage);
        var targetBody = ctor.CilMethodBody!.Instructions.Select(instruction => instruction.ToString()).ToArray();
        CSharpRecoveredObjectConstructors.Restore([module, core, storage], storage, []);
        Assert.That(ctor.CilMethodBody.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(targetBody));
        if (scenario is "inspected caller" or "inspected generic cctor" or "copy constructor" or "wrong generic scope" or "nonpublic target" or "fake core type" or "module initializer" or "native callee"
            or "open virtual dispatch" or "inspected nonvirtual dispatch" or "inspected final dispatch")
        {
            Assert.That(storage.GetAllTypes().Any(type => type.FullName == CSharpExistingObjectConstructors.HelperType), Is.False);
            Assert.That(initialize.CilMethodBody.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call && instruction.Operand is IMethodDescriptor { Name: var member } && member == ".ctor").Operand, Is.SameAs(ctor));
            return;
        }
        var helper = storage.GetAllTypes().Single(type => type.FullName == CSharpExistingObjectConstructors.HelperType);
        Assert.That(helper.Methods, Has.Count.EqualTo(1));
        Assert.That(helper.Methods.Single().CilMethodBody!.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Newobj), Is.False);
        var restored = Write(module);
        CSharpRecoveredObjectConstructors.Restore([module, core, storage], storage, []);
        Assert.That(Write(module), Is.EqualTo(restored));
        var directory = Path.Combine(Path.GetTempPath(), name); Directory.CreateDirectory(directory);
        try
        {
            var storageBytes = Write(storage); var path = Path.Combine(directory, storage.Name!); File.WriteAllBytes(path, storageBytes);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(restored));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredConstructorFieldInitializers());
            decompiler.AstTransforms.Add(new RecoveredConstructorInitializers());
            var source = decompiler.DecompileWholeModuleAsString();
            Assert.That(source, Does.Contain("NativeConstructorCalls.Initialize_"));
            var rebuilt = Compile(name, source, storageBytes);
            foreach (var image in new[] { original, restored, rebuilt })
            {
                var loader = new AssemblyLoadContext(name + Guid.NewGuid().ToString("N"), true);
                try
                {
                    loader.LoadFromStream(new MemoryStream(storageBytes));
                    var assembly = loader.LoadFromStream(new MemoryStream(image));
                    var type = assembly.GetType("Outer+Value")!; var state = assembly.GetType("Records")!;
                    var instance = RuntimeHelpers.GetUninitializedObject(type);
                    var marker = new InvalidOperationException("same failure"); state.GetField("Failure")!.SetValue(null, marker);
                    var calls = assembly.GetType("Calls")!;
                    Func<object?[], object?> invoke = scenario == "constructor caller" ? arguments => calls.GetConstructors().Single().Invoke(arguments)
                        : arguments => calls.GetMethod("Initialize")!.Invoke(null, arguments);
                    foreach (var mode in new[] { 1, 2, -1, 3 })
                    {
                        var previous = type.GetField("Items")?.GetValue(instance);
                        state.GetField("Trace")!.SetValue(null, 0);
                        if (mode < 0)
                        {
                            var exception = Assert.Throws<TargetInvocationException>(() => invoke([instance, mode, "name" + mode]));
                            Assert.That(exception!.InnerException, Is.SameAs(marker));
                        }
                        else invoke([instance, mode, "name" + mode]);
                        if (scenario != "null tolerant") Assert.That(type.GetField("Items")!.GetValue(instance), Is.Not.Null.And.Not.SameAs(previous));
                        Assert.That(type.GetField("Count")!.GetValue(instance), Is.EqualTo(scenario == "null tolerant" ? 0 : mode));
                        Assert.That(type.GetField("Name")!.GetValue(instance), Is.EqualTo(scenario == "null tolerant" ? null : "name" + mode));
                        Assert.That(state.GetField("Trace")!.GetValue(null), Is.EqualTo(1234));
                        Assert.That(state.GetField("Published")!.GetValue(null), Is.SameAs(instance));
                        Assert.That(state.GetField("Initializations")!.GetValue(null), Is.EqualTo(scenario is "generic cctor" or "own cctor" ? 1 : 0));
                        Assert.That(state.GetField("Caller")!.GetValue(null), Is.Null);
                    }
                    state.GetField("Trace")!.SetValue(null, 0);
                    if (scenario == "null tolerant") invoke([null, 0, "null"]);
                    else Assert.Throws<TargetInvocationException>(() => invoke([null, 0, "null"]));
                    Assert.That(state.GetField("Trace")!.GetValue(null), Is.EqualTo(scenario == "null tolerant" ? 1234 : 123));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    private static byte[] Compile(string name, string source, byte[]? storage = null)
    {
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }
            .Select(file => (MetadataReference)MetadataReference.CreateFromFile(Path.Combine(root, file))).ToList();
        if (storage != null) references.Add(MetadataReference.CreateFromImage(storage));
        var compilation = CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)], references, new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var stream = new MemoryStream(); var result = compilation.Emit(stream);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + source);
        return stream.ToArray();
    }

    private static byte[] Write(ModuleDefinition module) { using var stream = new MemoryStream(); module.Write(stream); return stream.ToArray(); }
}
