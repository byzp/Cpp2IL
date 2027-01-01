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
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class RecoveredConstructorInitializerTests
{
    [TestCase(0, "success", false)]
    [TestCase(0, "base failure", false)]
    [TestCase(0, "class failure", false)]
    [TestCase(1, "success", false)]
    [TestCase(1, "base failure", false)]
    [TestCase(1, "class failure", false)]
    [TestCase(2, "success", false)]
    [TestCase(2, "base failure", false)]
    [TestCase(2, "class failure", false)]
    [TestCase(1, "this", false)]
    [TestCase(1, "ref parameter", false)]
    [TestCase(2, "null overload", false)]
    [TestCase(0, "success", true)]
    [TestCase(1, "success", true)]
    [TestCase(1, "base failure", true)]
    [TestCase(1, "class failure", true)]
    [TestCase(2, "success", true)]
    public void PreludeInitializerPreservesClassInitializationPublicationWritesAndFailures(int arguments, string mode, bool castBase)
    {
        var fixture = new Fixture(arguments, mode, castBase: castBase);
        var directory = Path.Combine(Path.GetTempPath(), "ConstructorPrelude" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, "Cpp2IL.NativeState.dll"), fixture.StateImage);
            var source = fixture.Decompile(directory, transform: true);
            Assert.That(source, Does.Contain("Cpp2ILConstructorPrelude_"));
            Assert.That(source, Does.Not.Contain("_002Ector"));
            var syntax = CSharpSyntaxTree.ParseText(source);
            var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            var compilation = CSharpCompilation.Create("ConstructorPreludeSource" + Guid.NewGuid().ToString("N"), [syntax],
                new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name)))
                    .Append(MetadataReference.CreateFromImage(fixture.StateImage)), new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var image = new MemoryStream(); var emit = compilation.Emit(image);
            Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
            foreach (var bytes in new[] { fixture.Image, image.ToArray() })
                Verify(bytes, fixture.StateImage, arguments, mode);
        }
        finally { Directory.Delete(directory, true); }
    }

    [TestCase("user call")]
    [TestCase("user field")]
    [TestCase("instance")]
    [TestCase("live local")]
    [TestCase("cycle")]
    [TestCase("foreign receiver")]
    [TestCase("foreign base")]
    public void AnUnprovenPreludeRemainsAnExplicitConstructorCall(string kind)
    {
        var fixture = new Fixture(1, "success", kind, castBase: kind is "foreign receiver" or "foreign base");
        var directory = Path.Combine(Path.GetTempPath(), "ConstructorRefusal" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, "Cpp2IL.NativeState.dll"), fixture.StateImage);
            var source = fixture.Decompile(directory, transform: true);
            Assert.That(source, Does.Contain("_002Ector"));
            Assert.That(source, Does.Not.Contain("Cpp2ILConstructorPrelude_"));
        }
        finally { Directory.Delete(directory, true); }
    }

    private static void Verify(byte[] image, byte[] stateImage, int arguments, string mode)
    {
        var loader = new AssemblyLoadContext("ConstructorPrelude" + Guid.NewGuid().ToString("N"), true);
        try
        {
            var state = loader.LoadFromStream(new MemoryStream(stateImage));
            loader.Resolving += (_, name) => name.Name == "Cpp2IL.NativeState" ? state : null;
            var assembly = loader.LoadFromStream(new MemoryStream(image)); var type = assembly.GetType("Tests.Derived")!;
            var records = assembly.GetType("Tests.Records")!; var flag = state.GetType("Cpp2ILInjected.MetadataInitializationFlags")!.GetField("Flag_1234")!;
            var parameterTypes = Enumerable.Repeat(typeof(int), arguments).ToArray();
            if (mode == "ref parameter") parameterTypes[0] = typeof(int).MakeByRefType();
            var constructor = type.GetConstructor(parameterTypes)!;
            var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
            object[] values = arguments switch { 0 => [], 1 => [13], _ => [13, 17] };
            if (mode is "base failure" or "class failure")
            {
                var failure = Assert.Throws<TargetInvocationException>(() => constructor.Invoke(instance, BindingFlags.Default, null, values, null));
                if (mode == "class failure")
                {
                    Assert.That(failure!.InnerException, Is.TypeOf<TypeInitializationException>());
                    Assert.That(failure.InnerException!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("class failure"));
                    Assert.That(records.GetField("Trace")!.GetValue(null), Is.EqualTo(2));
                    Assert.That(records.GetField("Published")!.GetValue(null), Is.Null);
                    Assert.That(type.GetField("Value")!.GetValue(instance), Is.Zero);
                }
                else
                {
                    Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("base failure"));
                    Assert.That(records.GetField("Trace")!.GetValue(null), Is.EqualTo(23));
                    Assert.That(records.GetField("Published")!.GetValue(null), Is.SameAs(instance));
                    Assert.That(type.GetField("Value")!.GetValue(instance), Is.EqualTo(arguments == 0 ? 7 : arguments == 1 ? 13 : 47));
                }
                Assert.That(type.GetField("After")!.GetValue(instance), Is.Zero);
            }
            else
            {
                constructor.Invoke(instance, BindingFlags.Default, null, values, null);
                Assert.That(records.GetField("Trace")!.GetValue(null), Is.EqualTo(mode == "this" ? 2345 : 234));
                Assert.That(records.GetField("Published")!.GetValue(null), Is.SameAs(instance));
                Assert.That(type.GetField("Value")!.GetValue(instance), Is.EqualTo(mode == "this" ? 27 : arguments == 0 ? 7 : arguments == 1 || mode == "null overload" ? 13 : 47));
                Assert.That(type.GetField("After")!.GetValue(instance), Is.EqualTo(234));
                constructor.Invoke(instance, BindingFlags.Default, null, values, null);
                Assert.That(records.GetField("Trace")!.GetValue(null), Is.EqualTo(mode == "this" ? 2345345 : 23434));
                Assert.That(records.GetField("Published")!.GetValue(null), Is.SameAs(instance));
            }
            Assert.That(flag.GetValue(null), Is.EqualTo((byte)1));
            Assert.That(records.GetField("FlagAtDependency")!.GetValue(null), Is.EqualTo(1));
            if (mode != "class failure") Assert.That(records.GetField("FlagAtBase")!.GetValue(null), Is.EqualTo(1));
        }
        finally { loader.Unload(); }
    }

    private sealed class Fixture
    {
        public byte[] Image { get; }
        public byte[] StateImage { get; }
        public Fixture(int arguments, string mode, string? refusal = null, bool castBase = false)
        {
            var state = Assembly("Cpp2IL.NativeState"); var stateModule = state.ManifestModule!;
            var flags = new TypeDefinition("Cpp2ILInjected", "MetadataInitializationFlags", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, stateModule.CorLibTypeFactory.Object.Type); stateModule.TopLevelTypes.Add(flags);
            var flag = new FieldDefinition("Flag_1234", A.FieldAttributes.Public | A.FieldAttributes.Static, stateModule.CorLibTypeFactory.Byte); flags.Fields.Add(flag); StateImage = Serialize(state);
            var assembly = Assembly("ConstructorPrelude" + Guid.NewGuid().ToString("N")); var module = assembly.ManifestModule!;
            var stateType = new TypeReference(stateModule.Assembly!.ToAssemblyReference(), flags.Namespace, flags.Name);
            var importedFlag = new MemberReference(stateType, flag.Name, flag.Signature!);
            var records = new TypeDefinition("Tests", "Records", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(records);
            FieldDefinition Static(string name, TypeSignature type) { var field = new FieldDefinition(name, A.FieldAttributes.Public | A.FieldAttributes.Static, type); records.Fields.Add(field); return field; }
            var trace = Static("Trace", module.CorLibTypeFactory.Int32); var published = Static("Published", module.CorLibTypeFactory.Object);
            var atDependency = Static("FlagAtDependency", module.CorLibTypeFactory.Int32); var atBase = Static("FlagAtBase", module.CorLibTypeFactory.Int32);
            void Record(CilInstructionCollection il, int value) { il.Add(CilOpCodes.Ldsfld, trace); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul); il.Add(CilOpCodes.Ldc_I4, value); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, trace); }
            void Throw(CilInstructionCollection il, string message) { il.Add(CilOpCodes.Ldstr, message); il.Add(CilOpCodes.Newobj, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException").CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]))); il.Add(CilOpCodes.Throw); }
            var dependency = new TypeDefinition("Tests", "Dependency", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(dependency);
            var cctor = new MethodDefinition(".cctor", A.MethodAttributes.Private | A.MethodAttributes.Static | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); dependency.Methods.Add(cctor); cctor.CilMethodBody = new CilMethodBody();
            cctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldsfld, importedFlag); cctor.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, atDependency); Record(cctor.CilMethodBody.Instructions, 2);
            if (mode == "class failure") Throw(cctor.CilMethodBody.Instructions, "class failure"); else cctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            var baseType = new TypeDefinition("Tests", "Base", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(baseType);
            var valueField = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); baseType.Fields.Add(valueField);
            var baseArguments = mode == "this" ? 2 : arguments;
            var baseCtor = Constructor(baseType, baseArguments, module);
            MethodDefinition? foreignCtor = null;
            if (refusal == "foreign base")
            {
                var other = new TypeDefinition("Tests", "Other", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
                module.TopLevelTypes.Add(other); foreignCtor = Constructor(other, baseArguments, module);
                foreignCtor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
                foreignCtor.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
                foreignCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            }
            if (mode == "null overload")
            {
                baseCtor.Signature!.ParameterTypes[1] = module.CorLibTypeFactory.String;
                var overload = Constructor(baseType, 2, module);
                overload.Signature!.ParameterTypes[1] = module.CorLibTypeFactory.Object;
                overload.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
                overload.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
                Record(overload.CilMethodBody.Instructions, 9);
                overload.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            }
            var baseIl = baseCtor.CilMethodBody!.Instructions;
            baseIl.Add(CilOpCodes.Ldarg_0); baseIl.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
            baseIl.Add(CilOpCodes.Ldsfld, importedFlag); baseIl.Add(CilOpCodes.Stsfld, atBase); Record(baseIl, 3);
            baseIl.Add(CilOpCodes.Ldarg_0); if (baseArguments == 0) baseIl.Add(CilOpCodes.Ldc_I4, 7); else baseIl.Add(CilOpCodes.Ldarg_1);
            if (baseArguments == 2 && mode != "null overload") { baseIl.Add(CilOpCodes.Ldarg_2); baseIl.Add(CilOpCodes.Ldc_I4_2); baseIl.Add(CilOpCodes.Mul); baseIl.Add(CilOpCodes.Add); }
            baseIl.Add(CilOpCodes.Stfld, valueField); baseIl.Add(CilOpCodes.Ldarg_0); baseIl.Add(CilOpCodes.Stsfld, published);
            if (mode == "base failure") Throw(baseIl, "base failure"); else baseIl.Add(CilOpCodes.Ret);
            var derived = new TypeDefinition("Tests", "Derived", A.TypeAttributes.Public, baseType); module.TopLevelTypes.Add(derived);
            var after = new FieldDefinition("After", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); derived.Fields.Add(after);
            var ctor = Constructor(derived, arguments, module);
            if (mode == "ref parameter") ctor.Signature!.ParameterTypes[0] = new ByReferenceTypeSignature(module.CorLibTypeFactory.Int32);
            var il = ctor.CilMethodBody!.Instructions;
            var initialized = new CilInstruction(CilOpCodes.Ldtoken, dependency); il.Add(CilOpCodes.Ldsfld, importedFlag); il.Add(CilOpCodes.Brtrue, initialized.CreateLabel());
            var barrier = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Thread").CreateMemberReference("MemoryBarrier", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            il.Add(CilOpCodes.Call, barrier); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, importedFlag); il.Add(CilOpCodes.Call, barrier); il.Add(initialized);
            il.Add(CilOpCodes.Call, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers").CreateMemberReference("RunClassConstructor", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)])));
            CilLocalVariable? local = null;
            if (refusal == "user field") { il.Add(CilOpCodes.Ldc_I4_5); il.Add(CilOpCodes.Stsfld, trace); }
            if (refusal == "user call")
            {
                var observe = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); records.Methods.Add(observe); observe.CilMethodBody = new CilMethodBody(); Record(observe.CilMethodBody.Instructions, 5); observe.CilMethodBody.Instructions.Add(CilOpCodes.Ret); il.Add(CilOpCodes.Call, observe);
            }
            if (refusal == "instance") { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4_5); il.Add(CilOpCodes.Stfld, after); }
            if (refusal == "live local") { local = new CilLocalVariable(module.CorLibTypeFactory.Int32); ctor.CilMethodBody!.LocalVariables.Add(local); il.Add(CilOpCodes.Ldsfld, importedFlag); il.Add(CilOpCodes.Stloc, local); }
            il.Add(refusal == "foreign receiver" ? CilOpCodes.Ldnull : CilOpCodes.Ldarg_0);
            if (castBase) il.Add(CilOpCodes.Castclass, foreignCtor?.DeclaringType ?? baseType);
            for (var i = 1; i <= arguments; i++)
            {
                if (mode == "null overload" && i == 2) il.Add(CilOpCodes.Ldnull);
                else il.Add(CilOpCodes.Ldarg, ctor.Parameters.GetBySignatureIndex(i));
                if (mode == "ref parameter") il.Add(CilOpCodes.Ldind_I4);
            }
            if (mode == "this")
            {
                var other = Constructor(derived, 2, module); var otherIl = other.CilMethodBody!.Instructions;
                otherIl.Add(CilOpCodes.Ldarg_0); otherIl.Add(CilOpCodes.Ldarg_1); otherIl.Add(CilOpCodes.Ldarg_2); otherIl.Add(CilOpCodes.Call, baseCtor); Record(otherIl, 4);
                otherIl.Add(CilOpCodes.Ldarg_0); otherIl.Add(CilOpCodes.Ldsfld, trace); otherIl.Add(CilOpCodes.Stfld, after); otherIl.Add(CilOpCodes.Ret);
                il.Add(CilOpCodes.Ldc_I4_7); il.Add(CilOpCodes.Call, other); Record(il, 5);
            }
            else
            {
                il.Add(CilOpCodes.Call, refusal == "cycle" ? ctor : foreignCtor ?? baseCtor); Record(il, 4); il.Add(CilOpCodes.Ldarg_0);
                if (local != null) il.Add(CilOpCodes.Ldloc, local); else il.Add(CilOpCodes.Ldsfld, trace);
                il.Add(CilOpCodes.Stfld, after);
            }
            il.Add(CilOpCodes.Ret); Image = Serialize(assembly);
        }

        public string Decompile(string directory, bool transform)
        {
            var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            var resolver = new UniversalAssemblyResolver(Path.Combine(directory, "ConstructorPrelude.dll"), false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(runtime);
            using var pe = new PEFile("ConstructorPrelude.dll", new MemoryStream(Image));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            if (transform) decompiler.AstTransforms.Add(new RecoveredConstructorInitializers());
            decompiler.AstTransforms.Add(new ICSharpCode.Decompiler.CSharp.Transforms.EscapeInvalidIdentifiers());
            return decompiler.DecompileWholeModuleAsString();
        }
        private static AssemblyDefinition Assembly(string name) { var assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0)); assembly.Modules.Add(new ModuleDefinition(name + ".dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)))); return assembly; }
        private static MethodDefinition Constructor(TypeDefinition owner, int arguments, ModuleDefinition module)
        {
            var method = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Int32, arguments))); owner.Methods.Add(method);
            for (var index = 1; index <= arguments; index++) method.ParameterDefinitions.Add(new ParameterDefinition((ushort)index, "value" + index, (A.ParameterAttributes)0));
            method.CilMethodBody = new CilMethodBody { InitializeLocals = true }; return method;
        }
        private static byte[] Serialize(AssemblyDefinition assembly) { using var stream = new MemoryStream(); assembly.WriteManifest(stream); return stream.ToArray(); }
    }
}
