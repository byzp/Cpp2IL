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
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class RecoveredConstructorFieldInitializerTests
{
    [TestCase(false, "matching")]
    [TestCase(true, "matching")]
    [TestCase(false, "constant")]
    [TestCase(true, "constant")]
    [TestCase(false, "fallthrough failure")]
    [TestCase(true, "fallthrough failure")]
    [TestCase(true, "type parameter collision")]
    [TestCase(false, "helper name collision")]
    [TestCase(true, "helper name collision")]
    [TestCase(false, "field order")]
    [TestCase(true, "field order")]
    [TestCase(false, "different plans")]
    [TestCase(true, "different plans")]
    [TestCase(false, "parameter prelude")]
    [TestCase(true, "parameter prelude")]
    [TestCase(false, "unexpected call")]
    [TestCase(true, "unexpected call")]
    [TestCase(false, "escaping local")]
    [TestCase(true, "escaping local")]
    [TestCase(false, "base argument local")]
    [TestCase(true, "base argument local")]
    [TestCase(false, "unexpected cctor")]
    [TestCase(true, "unexpected cctor")]
    public void FieldFactoriesKeepBaseObservationsFailuresAndRepeatedInitialization(bool generic, string scenario)
    {
        var state = Compile("Cpp2IL.NativeState", "namespace Cpp2ILInjected { public static class MetadataInitializationFlags { public static byte Flag_0010; } }");
        var code = """
            public static class Records {
                public static object Published;
                public static bool Prepared;
                public static int FlagAtBase;
                public static System.Exception Failure;
                public static object Last;
                public static void Tick() { Prepared = true; }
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
            public class DerivedTYPE : Base {
                LABEL
                public System.Collections.Generic.List<ELEMENT> First;
                public System.Collections.Generic.List<string> Second;
                public override bool IsPrepared { get { return First != null && Second != null LABELTEST; } }
                public Derived() : base(0) { }
                public Derived(int mode) : base(mode) { }
            }
            """.Replace("TYPE", generic ? "<T>" : "").Replace("ELEMENT", generic ? "T" : "int")
            .Replace("LABELTEST", scenario == "constant" ? "&& Label == \"ready\"" : "")
            .Replace("LABEL", scenario == "constant" ? "public string Label;" : "");
        if (scenario == "type parameter collision") code = code.Replace("<T>", "<__cpp2ilFieldValue0>");
        var firstName = scenario == "helper name collision" ? "Cpp2ILConstructorFields_0" : "First";
        code = code.Replace("First", firstName);
        var module = ModuleDefinition.FromBytes(Compile("FieldInitializer" + Guid.NewGuid().ToString("N"), code, state));
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.Name == (generic ? "Derived`1" : "Derived"));
        var flag = module.AssemblyReferences.Single(reference => reference.Name == "Cpp2IL.NativeState")
            .CreateTypeReference("Cpp2ILInjected", "MetadataInitializationFlags")
            .CreateMemberReference("Flag_0010", new FieldSignature(module.CorLibTypeFactory.Byte));
        foreach (var constructor in owner.Methods.Where(method => method.Name == ".ctor"))
        {
            var target = (IMethodDescriptor)constructor.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call).Operand!;
            constructor.CilMethodBody = new CilMethodBody { InitializeLocals = true };
            var il = constructor.CilMethodBody.Instructions;
            var start = new CilInstruction(CilOpCodes.Nop);
            var failure = new CilInstruction(CilOpCodes.Newobj, module.DefaultImporter.ImportMethod(typeof(NullReferenceException).GetConstructor(Type.EmptyTypes)!));
            il.Add(CilOpCodes.Ldsfld, flag); il.Add(CilOpCodes.Brtrue, start.CreateLabel());
            il.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(System.Threading.Thread).GetMethod("MemoryBarrier")!));
            il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, flag); il.Add(start);
            if (scenario == "parameter prelude" && constructor.Signature!.ParameterTypes.Count != 0)
            { il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Conv_U1); il.Add(CilOpCodes.Stsfld, flag); }
            if (scenario == "unexpected call") il.Add(CilOpCodes.Call, module.GetAllTypes().Single(type => type.Name == "Records").Methods.Single(method => method.Name == "Tick"));
            var fields = scenario == "field order" || scenario == "different plans" && constructor.Signature!.ParameterTypes.Count != 0
                ? owner.Fields.Reverse() : owner.Fields.AsEnumerable();
            CilLocalVariable? firstLocal = null;
            foreach (var field in fields)
            {
                IFieldDescriptor reference = generic
                    ? new MemberReference(new GenericInstanceTypeSignature(owner, false, [new GenericParameterSignature(GenericParameterType.Type, 0)]).ToTypeDefOrRef(), field.Name, field.Signature) : field;
                if (field.Signature!.FieldType.ElementType == ElementType.String)
                { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldstr, "ready"); il.Add(CilOpCodes.Stfld, reference); continue; }
                var type = field.Signature!.FieldType;
                var local = new CilLocalVariable(type); constructor.CilMethodBody.LocalVariables.Add(local);
                il.Add(CilOpCodes.Ldtoken, scenario == "unexpected cctor" ? module.GetAllTypes().Single(type => type.Name == "Records") : type.ToTypeDefOrRef());
                il.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(RuntimeHelpers).GetMethod("RunClassConstructor")!));
                il.Add(CilOpCodes.Newobj, new MemberReference(type.ToTypeDefOrRef(), ".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
                firstLocal ??= local;
                il.Add(CilOpCodes.Stloc, local); il.Add(CilOpCodes.Ldloc, local); il.Add(CilOpCodes.Ldnull); il.Add(CilOpCodes.Ceq);
                il.Add(CilOpCodes.Brtrue, failure.CreateLabel());
                il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldloc, local); il.Add(CilOpCodes.Stfld, reference);
            }
            il.Add(CilOpCodes.Ldarg_0);
            if (scenario == "base argument local")
            {
                il.Add(CilOpCodes.Ldloc, firstLocal!);
                il.Add(CilOpCodes.Callvirt, new MemberReference(firstLocal!.VariableType.ToTypeDefOrRef(), "get_Count", MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32)));
            }
            else if (constructor.Signature!.ParameterTypes.Count == 0) il.Add(CilOpCodes.Ldc_I4_0); else il.Add(CilOpCodes.Ldarg_1);
            il.Add(CilOpCodes.Call, target);
            if (scenario == "escaping local")
            { il.Add(CilOpCodes.Ldloc, firstLocal!); il.Add(CilOpCodes.Stsfld, module.GetAllTypes().Single(type => type.Name == "Records").Fields.Single(field => field.Name == "Last")); }
            if (scenario != "fallthrough failure") il.Add(CilOpCodes.Ret);
            il.Add(failure); il.Add(CilOpCodes.Throw);
        }
        var original = Write(module);
        var root = Path.Combine(Path.GetTempPath(), "ConstructorFields" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(root);
        try
        {
            File.WriteAllBytes(Path.Combine(root, "Cpp2IL.NativeState.dll"), state);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(original));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredConstructorFieldInitializers());
            decompiler.AstTransforms.Add(new RecoveredConstructorInitializers());
            var source = decompiler.DecompileWholeModuleAsString();
            if (scenario is not ("matching" or "constant" or "type parameter collision" or "helper name collision" or "fallthrough failure"))
            {
                Assert.That(source, Does.Not.Contain("Cpp2ILConstructorFields_"));
                Assert.That(source, Does.Contain("base..ctor"));
                return;
            }
            Assert.That(source, Does.Contain("Cpp2ILConstructorFields_"));
            Assert.That(source, Does.Not.Contain("_002Ector"));
            var rebuilt = Compile("FieldInitializerSource" + Guid.NewGuid().ToString("N"), source, state);
            foreach (var bytes in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext("FieldInitializers" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var flags = loader.LoadFromStream(new MemoryStream(state));
                    loader.Resolving += (_, name) => name.Name == "Cpp2IL.NativeState" ? flags : null;
                    var assembly = loader.LoadFromStream(new MemoryStream(bytes));
                    var type = assembly.GetType(generic ? "Derived`1" : "Derived")!;
                    if (generic) type = type.MakeGenericType(typeof(string));
                    var records = assembly.GetType("Records")!;
                    var marker = new InvalidOperationException("original marker"); records.GetField("Failure")!.SetValue(null, marker);
                    var instance = RuntimeHelpers.GetUninitializedObject(type);
                    foreach (var arguments in new object[][] { [], [1], [-1], [2] })
                    {
                        var first = type.GetField(firstName)!.GetValue(instance); var second = type.GetField("Second")!.GetValue(instance);
                        var ctor = type.GetConstructor(arguments.Length == 0 ? Type.EmptyTypes : [typeof(int)])!;
                        if (arguments.Length != 0 && (int)arguments[0] < 0)
                        {
                            var error = Assert.Throws<TargetInvocationException>(() => ctor.Invoke(instance, BindingFlags.Default, null, arguments, null));
                            Assert.That(error!.InnerException, Is.SameAs(marker));
                        }
                        else if (scenario == "fallthrough failure")
                        {
                            var error = Assert.Throws<TargetInvocationException>(() => ctor.Invoke(instance, BindingFlags.Default, null, arguments, null));
                            Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                        }
                        else ctor.Invoke(instance, BindingFlags.Default, null, arguments, null);
                        Assert.That(type.GetField(firstName)!.GetValue(instance), Is.Not.Null.And.Not.SameAs(first));
                        Assert.That(type.GetField("Second")!.GetValue(instance), Is.Not.Null.And.Not.SameAs(second));
                        Assert.That(records.GetField("Published")!.GetValue(null), Is.SameAs(instance));
                        Assert.That(records.GetField("Prepared")!.GetValue(null), Is.True);
                        Assert.That(records.GetField("FlagAtBase")!.GetValue(null), Is.EqualTo(1));
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(root, true); }
    }

    private static byte[] Compile(string name, string code, byte[]? state = null)
    {
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }
            .Select(file => (MetadataReference)MetadataReference.CreateFromFile(Path.Combine(root, file))).ToList();
        if (state != null) references.Add(MetadataReference.CreateFromImage(state));
        var compilation = CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(code)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var image = new MemoryStream(); var result = compilation.Emit(image);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + code); return image.ToArray();
    }

    private static byte[] Write(ModuleDefinition module) { using var stream = new MemoryStream(); module.Write(stream); return stream.ToArray(); }
}
