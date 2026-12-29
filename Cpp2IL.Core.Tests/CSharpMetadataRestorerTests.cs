using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Utils;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpMetadataRestorerTests
{
    private delegate ref T Writable<T>(in T source);
    private delegate ref T NullReference<T>();
    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void PreservesRefOperatorSignaturesAndRepairsTheirReferences(bool strippedHelpersType, bool separateReferenceApi)
    {
        var root = Path.Combine(Path.GetTempPath(), "cpp2il-metadata-" + Guid.NewGuid().ToString("N"));
        var input = Path.Combine(root, "Assemblies");
        var output = Path.Combine(root, "References");
        Directory.CreateDirectory(input);
        try
        {
            using (var framework = typeof(CSharpMetadataRestorer).Assembly.GetManifestResourceStream("Cpp2IL.Core.Framework.mscorlib.dll")!)
            {
                var corlib = ModuleDefinition.FromStream(framework);
                corlib.Name = "mscorlib.dll";
                var helpers = corlib.GetAllTypes().Single(t => t.FullName == "System.Runtime.CompilerServices.RuntimeHelpers");
                foreach (var helperMethod in helpers.Methods.Where(m => m.Name == "RunClassConstructor").ToArray()) helpers.Methods.Remove(helperMethod);
                if (strippedHelpersType)
                {
                    foreach (var fixtureType in corlib.GetAllTypes().ToArray())
                    foreach (var removedField in fixtureType.Fields.Where(f => f.Signature!.FieldType.FullName.StartsWith(helpers.FullName + "+", StringComparison.Ordinal)).ToArray())
                        fixtureType.Fields.Remove(removedField);
                    corlib.TopLevelTypes.Remove(helpers);
                }
                // The fixture uses the framework's metadata, with IL2CPP-style
                // placeholder bodies rather than reference-assembly implementation IL.
                foreach (var definition in corlib.GetAllTypes().SelectMany(t => t.Methods).Where(m => m.CilMethodBody != null))
                {
                    definition.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = false, MaxStack = 1 };
                    definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull);
                    definition.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
                }
                if (separateReferenceApi)
                    corlib.TopLevelTypes.Add(new TypeDefinition("System.Runtime.CompilerServices", "Unsafe",
                        TypeAttributes.NotPublic | TypeAttributes.Abstract | TypeAttributes.Sealed, corlib.CorLibTypeFactory.Object.Type));
                corlib.Write(Path.Combine(input, "mscorlib.dll"));
            }
            const string referenceApiAssembly = "System.Runtime.CompilerServices.Unsafe";
            if (separateReferenceApi)
            {
                var apiAssembly = new AssemblyDefinition(referenceApiAssembly, new Version(1, 0, 0, 0));
                var corlibReference = new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))
                {
                    PublicKeyOrToken = Convert.FromHexString("B77A5C561934E089"),
                };
                var apiModule = new ModuleDefinition(referenceApiAssembly + ".dll", corlibReference);
                apiAssembly.Modules.Add(apiModule);
                apiModule.TopLevelTypes.Add(new TypeDefinition("System.Runtime.CompilerServices", "Unsafe",
                    TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, apiModule.CorLibTypeFactory.Object.Type));
                using var file = File.Create(Path.Combine(input, referenceApiAssembly + ".dll"));
                apiAssembly.WriteManifest(file);
            }
            var assembly = new AssemblyDefinition("MetadataTest", new Version(1, 0));
            var module = new ModuleDefinition("MetadataTest.dll", new AssemblyReference("mscorlib", new Version(4, 0)));
            assembly.Modules.Add(module);
            var type = new TypeDefinition("Tests", "Vector", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(type);
            var signature = MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean,
                [type.ToTypeSignature().MakeByReferenceType(), type.ToTypeSignature().MakeByReferenceType()]);
            var method = new MethodDefinition("op_Equality", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.SpecialName, signature);
            type.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_1);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            using (var file = File.Create(Path.Combine(input, "MetadataTest.dll")))
                assembly.WriteManifest(file);

            var consumer = new AssemblyDefinition("Consumer", new Version(1, 0));
            var consumerModule = new ModuleDefinition("Consumer.dll", new AssemblyReference("mscorlib", new Version(4, 0)));
            consumer.Modules.Add(consumerModule);
            var owner = new TypeDefinition("Tests", "Consumer", TypeAttributes.Public, consumerModule.CorLibTypeFactory.Object.Type);
            consumerModule.TopLevelTypes.Add(owner);
            var imported = consumerModule.DefaultImporter.ImportMethod(method);
            var caller = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
                consumerModule.DefaultImporter.ImportMethodSignature(signature));
            owner.Methods.Add(caller);
            caller.CilMethodBody = new CilMethodBody();
            caller.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            caller.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            caller.CilMethodBody.Instructions.Add(CilOpCodes.Call, imported);
            caller.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            using (var file = File.Create(Path.Combine(input, "Consumer.dll")))
                consumer.WriteManifest(file);

            CSharpMetadataRestorer.Restore(input, output);
            var normalized = ModuleDefinition.FromFile(Path.Combine(output, "MetadataTest.dll"));
            var restored = normalized.GetAllTypes().Single(t => t.FullName == "Tests.Vector").Methods.Single(m => m.Name == "Cpp2IL_op_Equality");
            Assert.That(restored.IsSpecialName, Is.False);
            Assert.That(restored.Signature!.ParameterTypes.All(p => p is ByReferenceTypeSignature), Is.True);
            Assert.That(restored.CilMethodBody!.Instructions[0].OpCode, Is.EqualTo(CilOpCodes.Ldc_I4_1));
            var normalizedConsumer = ModuleDefinition.FromFile(Path.Combine(output, "Consumer.dll"));
            Assert.That(normalizedConsumer.GetImportedMemberReferences().Single(r => r.Name == "Cpp2IL_op_Equality").Signature,
                Is.TypeOf<MethodSignature>());
            var raw = ModuleDefinition.FromFile(Path.Combine(input, "MetadataTest.dll"));
            Assert.That(raw.GetAllTypes().Single(t => t.FullName == "Tests.Vector").Methods.Single(m => m.Name == "op_Equality").IsSpecialName, Is.True);
            var faithful = Path.Combine(root, "FaithfulReferences");
            CSharpMetadataRestorer.Restore(input, faithful, preserveMethodBodies: true);
            var faithfulType = ModuleDefinition.FromFile(Path.Combine(faithful, "MetadataTest.dll")).GetAllTypes().Single(t => t.FullName == "Tests.Vector");
            Assert.That(faithfulType.Methods.Any(m => m.Name == ".ctor"), Is.False, "metadata normalization must not invent a throwing constructor");
            Assert.That(faithfulType.Methods.Single(m => m.Name == "Cpp2IL_op_Equality").CilMethodBody!.Instructions[0].OpCode, Is.EqualTo(CilOpCodes.Ldc_I4_1));
            var faithfulConsumer = ModuleDefinition.FromFile(Path.Combine(faithful, "Consumer.dll"));
            var faithfulCall = faithfulConsumer.GetAllTypes().Single(t => t.FullName == "Tests.Consumer").Methods.Single(m => m.Name == "Run")
                .CilMethodBody!.Instructions.Single(i => i.OpCode == CilOpCodes.Call).Operand;
            Assert.That(faithfulCall, Is.AssignableTo<IMethodDescriptor>());
            Assert.That(((IMethodDescriptor)faithfulCall!).Name!.ToString(), Is.EqualTo("Cpp2IL_op_Equality"));
            var restoredCorlib = Path.Combine(faithful, "mscorlib.dll");
            var source = CSharpSyntaxTree.ParseText("public static class Init { public static void Run() { System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof(object).TypeHandle); } }");
            var compilation = CSharpCompilation.Create("ClassInitialization", [source], [MetadataReference.CreateFromFile(restoredCorlib)],
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var image = new MemoryStream();
            var result = compilation.Emit(image);
            Assert.That(result.Success, Is.True, string.Join("\n", result.Diagnostics));
            var pointerSource = CSharpSyntaxTree.ParseText("public static class Addresses { public static unsafe void* Address(ref int value) => System.Runtime.CompilerServices.Unsafe.AsPointer(ref value); }");
            var apiFile = separateReferenceApi ? referenceApiAssembly + ".dll" : "mscorlib.dll";
            var pointerReferences = new[] { restoredCorlib, Path.Combine(faithful, apiFile) }.Distinct().Select(path => MetadataReference.CreateFromFile(path));
            var pointerCompilation = CSharpCompilation.Create("ReferenceAddresses", [pointerSource], pointerReferences,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
            using var pointerImage = new MemoryStream();
            var pointerResult = pointerCompilation.Emit(pointerImage);
            Assert.That(pointerResult.Success, Is.True, string.Join("\n", pointerResult.Diagnostics));
            var writableSource = CSharpSyntaxTree.ParseText("public static class Writes { public static ref T Address<T>(in T value) => ref Cpp2ILInjected.NativeReferenceStorage.WritableReference(in value); }");
            var writableCompilation = CSharpCompilation.Create("WritableReferences", [writableSource], pointerReferences
                    .Append(MetadataReference.CreateFromFile(Path.Combine(faithful, "Cpp2IL.NativeReferences.dll"))),
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var writableImage = new MemoryStream();
            var writableResult = writableCompilation.Emit(writableImage);
            Assert.That(writableResult.Success, Is.True, string.Join("\n", writableResult.Diagnostics));
            var writableApi = ModuleDefinition.FromFile(Path.Combine(faithful, "Cpp2IL.NativeReferences.dll")).GetAllTypes()
                .Single(t => t.FullName == "Cpp2ILInjected.NativeReferenceStorage").Methods.Single(m => m.Name == "WritableReference");
            Assert.That(writableApi.Signature!.ReturnType, Is.TypeOf<ByReferenceTypeSignature>());
            Assert.That(writableApi.ParameterDefinitions.Single().IsIn, Is.True);
            Assert.That(writableApi.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode), Is.EqualTo(new[] { CilOpCodes.Ldarg_0, CilOpCodes.Ret }));
            var runtimeApi = System.Reflection.Assembly.Load(File.ReadAllBytes(Path.Combine(faithful, "Cpp2IL.NativeReferences.dll")))
                .GetType("Cpp2ILInjected.NativeReferenceStorage")!.GetMethod("WritableReference")!;
            var writableInt = runtimeApi.MakeGenericMethod(typeof(int)).CreateDelegate<Writable<int>>();
            var integer = 11;
            writableInt(in integer) = 37;
            Assert.That(integer, Is.EqualTo(37));
            var writableObject = runtimeApi.MakeGenericMethod(typeof(object)).CreateDelegate<Writable<object>>();
            var referenceValue = new object();
            var replacement = new object();
            writableObject(in referenceValue) = replacement;
            GC.Collect();
            Assert.That(referenceValue, Is.SameAs(replacement));
            var nullSource = CSharpSyntaxTree.ParseText("public static class Nulls { public static ref T Address<T>() => ref Cpp2ILInjected.NativeReferenceStorage.NullReference<T>(); }");
            var nullCompilation = CSharpCompilation.Create("NullReferences", [nullSource], pointerReferences
                .Append(MetadataReference.CreateFromFile(Path.Combine(faithful, "Cpp2IL.NativeReferences.dll"))),
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var nullImage = new MemoryStream();
            var nullResult = nullCompilation.Emit(nullImage);
            Assert.That(nullResult.Success, Is.True, string.Join("\n", nullResult.Diagnostics));
            var nullApi = ModuleDefinition.FromFile(Path.Combine(faithful, "Cpp2IL.NativeReferences.dll")).GetAllTypes()
                .Single(t => t.FullName == "Cpp2ILInjected.NativeReferenceStorage").Methods.Single(m => m.Name == "NullReference");
            Assert.That(nullApi.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode),
                Is.EqualTo(new[] { CilOpCodes.Ldc_I4_0, CilOpCodes.Conv_U, CilOpCodes.Ret }));
            var nullRuntime = runtimeApi.DeclaringType!.GetMethod("NullReference")!;
            var nullInt = nullRuntime.MakeGenericMethod(typeof(int)).CreateDelegate<NullReference<int>>();
            Assert.That(System.Runtime.CompilerServices.Unsafe.IsNullRef(ref nullInt()), Is.True);
            var nullObject = nullRuntime.MakeGenericMethod(typeof(object)).CreateDelegate<NullReference<object>>();
            Assert.That(System.Runtime.CompilerServices.Unsafe.IsNullRef(ref nullObject()), Is.True);
            var pointerApi = ModuleDefinition.FromFile(Path.Combine(faithful, apiFile)).GetAllTypes()
                .Single(t => t.FullName == "System.Runtime.CompilerServices.Unsafe").Methods.Single(m => m.Name == "AsPointer");
            Assert.That(pointerApi.IsPublic && pointerApi.IsStatic, Is.True);
            Assert.That(pointerApi.GenericParameters, Has.Count.EqualTo(1));
            Assert.That(pointerApi.Signature!.ReturnType, Is.TypeOf<PointerTypeSignature>());
            Assert.That(pointerApi.Signature.ParameterTypes.Single(), Is.TypeOf<ByReferenceTypeSignature>());
            Assert.That(pointerApi.CilMethodBody!.Instructions.Select(i => i.OpCode), Is.EqualTo(new[] { CilOpCodes.Ldarg_0, CilOpCodes.Conv_U, CilOpCodes.Ret }));
            Assert.That(ModuleDefinition.FromFile(Path.Combine(input, "mscorlib.dll")).GetAllTypes()
                .Where(t => t.FullName == "System.Runtime.CompilerServices.Unsafe").SelectMany(t => t.Methods).Any(m => m.Name == "AsPointer"), Is.False);
            if (separateReferenceApi)
                Assert.That(ModuleDefinition.FromFile(restoredCorlib).GetAllTypes().Any(t => t.FullName == referenceApiAssembly && t.IsPublic), Is.False,
                    "a reference API must remain in its declaring assembly");
            var idempotent = Path.Combine(root, "RepeatedReferences");
            CSharpMetadataRestorer.Restore(faithful, idempotent, preserveMethodBodies: true);
            Assert.That(ModuleDefinition.FromFile(Path.Combine(idempotent, apiFile)).GetAllTypes()
                .Single(t => t.FullName == "System.Runtime.CompilerServices.Unsafe").Methods.Count(m => m.Name == "AsPointer"), Is.EqualTo(1));
            Assert.That(ModuleDefinition.FromFile(Path.Combine(idempotent, "Cpp2IL.NativeReferences.dll")).GetAllTypes()
                .Single(t => t.FullName == "Cpp2ILInjected.NativeReferenceStorage").Methods.Count(m => m.Name == "WritableReference"), Is.EqualTo(1));
            Assert.That(ModuleDefinition.FromFile(restoredCorlib).GetAllTypes().Any(type => type.FullName == "Cpp2ILInjected.NativeReferenceStorage"), Is.False);
            Assert.That(ModuleDefinition.FromFile(Path.Combine(input, "mscorlib.dll")).GetAllTypes()
                .Where(t => t.FullName == "System.Runtime.CompilerServices.RuntimeHelpers").SelectMany(t => t.Methods).Any(m => m.Name == "RunClassConstructor"), Is.False);
            caller.CilMethodBody.Instructions.Single(i => i.OpCode == CilOpCodes.Call).Operand = new MetadataToken(0u);
            caller.CilMethodBody.ComputeMaxStackOnBuild = false;
            using (var file = File.Create(Path.Combine(input, "Consumer.dll"))) consumer.WriteManifest(file);
            var failure = Assert.Throws<InvalidOperationException>(() => CSharpMetadataRestorer.Restore(input, Path.Combine(root, "InvalidReferences"), preserveMethodBodies: true));
            Assert.That(failure!.Message, Does.Contain("Tests.Consumer::Run").And.Contain("unresolved member token"));
        }
        finally
        {
            Directory.Delete(root, true);
        }
    }
}
