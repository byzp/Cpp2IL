using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class RecoveredConstructorScalarFieldTests
{
    [TestCase("constants", false)]
    [TestCase("constants", true)]
    [TestCase("bits", false)]
    [TestCase("bits", true)]
    [TestCase("indirect bits", false)]
    [TestCase("indirect bits", true)]
    [TestCase("trailing failure", false)]
    [TestCase("partial bits", false)]
    [TestCase("parameter", false)]
    [TestCase("field read", false)]
    [TestCase("different plans", false)]
    public void ScalarPreparationsKeepBitsBaseObservationsAndFailures(string scenario, bool generic)
    {
        var state = Compile("Cpp2IL.NativeState", "namespace Cpp2ILInjected { public static class MetadataInitializationFlags { public static byte Flag_0010; } }");
        var first = scenario switch
        {
            "bits" or "indirect bits" => "System.Runtime.CompilerServices.Unsafe.As<float, int>(ref First) = unchecked((int)0x80000000);",
            "partial bits" => "System.Runtime.CompilerServices.Unsafe.As<float, short>(ref First) = 1;",
            "parameter" => "First = mode;",
            "field read" => "First = (float)Second;",
            _ => "First = -0.0f;",
        };
        var second = scenario is "bits" or "indirect bits"
            ? "System.Runtime.CompilerServices.Unsafe.As<double, long>(ref Second) = unchecked((long)0x7ff8123456789abc);"
            : "Second = 1.0;";
        var source = """
            public static class Records {
                public static object Published;
                public static bool Prepared;
                public static int FlagAtBase;
                public static System.Exception Failure;
            }
            public class Base {
                public virtual bool IsPrepared { get { return false; } }
                public Base(int mode) {
                    Records.Published = this;
                    Records.Prepared = IsPrepared;
                    Records.FlagAtBase = Cpp2ILInjected.MetadataInitializationFlags.Flag_0010;
                    if (mode < 0) throw Records.Failure;
                }
            }
            public enum State { Ready = 7 }
            public class DerivedTYPE : Base {
                public float First;
                public double Second;
                public State Status;
                public bool Ready;
                public override bool IsPrepared { get { return Ready && Status == State.Ready &&
                    System.BitConverter.SingleToInt32Bits(First) == unchecked((int)0x80000000) &&
                    System.BitConverter.DoubleToInt64Bits(Second) == SECOND_BITS; } }
                public Derived() : base(0) { FIRST SECOND Status = State.Ready; Ready = true; }
                public Derived(int mode) : base(mode) { FIRST SECOND Status = State.Ready; Ready = true; }
            }
            """.Replace("TYPE", generic ? "<T>" : "")
            .Replace("SECOND_BITS", scenario is "bits" or "indirect bits" ? "unchecked((long)0x7ff8123456789abc)" : "0x3ff0000000000000L")
            .Replace("FIRST", first).Replace("SECOND", second);
        // Only the parameterized overload uses its argument.
        source = source.Replace("public Derived() : base(0) { First = mode;", "public Derived() : base(0) { First = 0;");
        if (scenario == "different plans")
            source = source.Replace("public Derived(int mode) : base(mode) { First = -0.0f;", "public Derived(int mode) : base(mode) { First = 2.0f;");
        var module = ModuleDefinition.FromBytes(Compile("ScalarFields" + Guid.NewGuid().ToString("N"), source, state));
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.Name == (generic ? "Derived`1" : "Derived"));
        var flag = module.AssemblyReferences.Single(reference => reference.Name == "Cpp2IL.NativeState")
            .CreateTypeReference("Cpp2ILInjected", "MetadataInitializationFlags")
            .CreateMemberReference("Flag_0010", new AsmResolver.DotNet.Signatures.FieldSignature(module.CorLibTypeFactory.Byte));
        foreach (var constructor in owner.Methods.Where(method => method.Name == ".ctor"))
        {
            var il = constructor.CilMethodBody!.Instructions;
            var original = il.ToArray();
            var baseIndex = Array.FindIndex(original, instruction => instruction.OpCode == CilOpCodes.Call
                && instruction.Operand is IMethodDescriptor { Name: var name } target && name == ".ctor" && target.DeclaringType!.Name == "Base");
            Assert.That(baseIndex, Is.EqualTo(2));
            il.Clear();
            var start = new CilInstruction(CilOpCodes.Nop);
            il.Add(CilOpCodes.Ldsfld, flag); il.Add(CilOpCodes.Brtrue, start.CreateLabel());
            il.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(System.Threading.Thread).GetMethod("MemoryBarrier")!));
            il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, flag); il.Add(start);
            foreach (var instruction in original.Skip(baseIndex + 1).Take(original.Length - baseIndex - 2))
            {
                if (scenario == "indirect bits" && instruction.OpCode == CilOpCodes.Call
                    && instruction.Operand is MethodSpecification { Method.Name: var name } && name == "As")
                    continue; // Native recovery also emits the same typed address with stind directly.
                il.Add(instruction);
            }
            foreach (var instruction in original.Take(baseIndex + 1)) il.Add(instruction);
            if (scenario == "trailing failure")
            {
                il.Add(CilOpCodes.Newobj, module.DefaultImporter.ImportMethod(typeof(NullReferenceException).GetConstructor(Type.EmptyTypes)!));
                il.Add(CilOpCodes.Throw);
            }
            il.Add(CilOpCodes.Ret);
        }
        var image = Write(module);
        var directory = Path.Combine(Path.GetTempPath(), "ScalarConstructorFields" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, "Cpp2IL.NativeState.dll"), state);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(image));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredConstructorFieldInitializers());
            decompiler.AstTransforms.Add(new RecoveredConstructorInitializers());
            var recovered = decompiler.DecompileWholeModuleAsString();
            if (scenario is "partial bits" or "parameter" or "field read" or "different plans")
            {
                Assert.That(recovered, Does.Not.Contain("Cpp2ILConstructorFields_"));
                Assert.That(recovered, Does.Contain("base..ctor"));
                return;
            }
            Assert.That(recovered, Does.Contain("Cpp2ILConstructorFields_"), recovered);
            var rebuilt = Compile("ScalarFieldSource" + Guid.NewGuid().ToString("N"), recovered, state);
            foreach (var bytes in new[] { image, rebuilt })
            {
                var loader = new AssemblyLoadContext("ScalarConstructorFields" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var flags = loader.LoadFromStream(new MemoryStream(state));
                    loader.Resolving += (_, name) => name.Name == "Cpp2IL.NativeState" ? flags : null;
                    var assembly = loader.LoadFromStream(new MemoryStream(bytes));
                    var type = assembly.GetType(generic ? "Derived`1" : "Derived")!;
                    if (generic) type = type.MakeGenericType(typeof(string));
                    var records = assembly.GetType("Records")!;
                    var marker = new InvalidOperationException("original failure"); records.GetField("Failure")!.SetValue(null, marker);
                    var instance = RuntimeHelpers.GetUninitializedObject(type);
                    foreach (var arguments in new object[][] { [], [1], [-1], [2] })
                    {
                        type.GetField("First")!.SetValue(instance, 12.0f); type.GetField("Second")!.SetValue(instance, 13.0);
                        type.GetField("Ready")!.SetValue(instance, false);
                        var constructor = type.GetConstructor(arguments.Length == 0 ? Type.EmptyTypes : [typeof(int)])!;
                        if (arguments.Length != 0 && (int)arguments[0] < 0)
                        {
                            var failure = Assert.Throws<TargetInvocationException>(() => constructor.Invoke(instance, BindingFlags.Default, null, arguments, null));
                            Assert.That(failure!.InnerException, Is.SameAs(marker));
                        }
                        else if (scenario == "trailing failure")
                        {
                            var failure = Assert.Throws<TargetInvocationException>(() => constructor.Invoke(instance, BindingFlags.Default, null, arguments, null));
                            Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
                        }
                        else constructor.Invoke(instance, BindingFlags.Default, null, arguments, null);
                        Assert.That(records.GetField("Published")!.GetValue(null), Is.SameAs(instance));
                        Assert.That(records.GetField("Prepared")!.GetValue(null), Is.True);
                        Assert.That(records.GetField("FlagAtBase")!.GetValue(null), Is.EqualTo(1));
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    private static byte[] Compile(string name, string source, byte[]? state = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(file => (MetadataReference)MetadataReference.CreateFromFile(Path.Combine(runtime, file)))
            .ToList();
        if (state != null) references.Add(MetadataReference.CreateFromImage(state));
        var compilation = CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, optimizationLevel: OptimizationLevel.Release));
        using var stream = new MemoryStream(); var result = compilation.Emit(stream);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + source);
        return stream.ToArray();
    }

    private static byte[] Write(ModuleDefinition module) { using var stream = new MemoryStream(); module.Write(stream); return stream.ToArray(); }
}
