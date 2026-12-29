using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using FieldAttributes = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using MethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;

namespace Cpp2IL.Core.Tests;

public class RecoveredArrayInitializerDataTests
{
    [Test]
    public void OriginalIlRecoveredIlAndUnmodifiedSourceInitializeTheSameObservedArrays()
    {
        var (module, first, second) = Fixture();
        var original = Load(Write(module)).GetType("Tests.Initializer")!;
        var before = module.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.CilMethodBody != null)
            .Select(method => (method, instructions: method.CilMethodBody!.Instructions.ToArray())).ToArray();
        var storage = Storage(module);
        var report = new List<string>();
        CSharpArrayInitializerData.Restore([module, storage], storage, report);
        Assert.That(report, Has.Count.EqualTo(2));
        Assert.That(storage.GetAllTypes().SelectMany(type => type.Fields).Count(), Is.EqualTo(2));
        Assert.That(storage.AssemblyReferences.Any(reference => reference.Name == module.Assembly!.Name), Is.False,
            "The data DLL must not bind to hidden types in the original assembly.");
        foreach (var (method, instructions) in before)
            Assert.That(method.CilMethodBody!.Instructions, Is.EqualTo(instructions), "Branch and exception labels keep their original instruction objects.");
        Assert.That(first.IsInitOnly && first.HasFieldRva, Is.True);
        var originalData = Data(first);
        var root = Path.Combine(Path.GetTempPath(), "cpp2il-array-data-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(root);
        var loader = new AssemblyLoadContext("ArrayInitializer" + Guid.NewGuid().ToString("N"), true);
        try
        {
            var storageImage = Write(storage);
            loader.LoadFromStream(new MemoryStream(storageImage));
            File.WriteAllBytes(Path.Combine(root, storage.Name!), storageImage);
            module.Assembly!.Name += "Recovered";
            var recoveredImage = Write(module);
            var recovered = loader.LoadFromStream(new MemoryStream(recoveredImage)).GetType("Tests.Initializer")!;
            var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            var resolver = new UniversalAssemblyResolver(Path.Combine(root, module.Name!), false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root);
            resolver.AddSearchDirectory(runtime);
            using var pe = new PEFile(module.Name!, new MemoryStream(recoveredImage));
            var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { AlwaysUseGlobal = true })
                .DecompileWholeModuleAsString();
            Assert.That(source, Does.Not.Contain("__ldtoken"));
            Assert.That(source, Does.Contain("NativeArrayData.Handle_"));
            var rebuilt = loader.LoadFromStream(new MemoryStream(Compile(source, Path.Combine(root, storage.Name!)))).GetType("Tests.Initializer")!;
            foreach (var type in new[] { original, recovered, rebuilt })
            foreach (var chooseSecond in new[] { false, true })
            {
                type.GetField("Trace")!.SetValue(null, 0);
                var array = (int[])type.GetMethod("Build")!.Invoke(null, [chooseSecond])!;
                Assert.That(type.GetField("Seen")!.GetValue(null), Is.SameAs(array), "Initialization must keep the array exposed before the branch.");
                Assert.That(type.GetField("Trace")!.GetValue(null), Is.EqualTo(1));
                Assert.That(Bytes(array), Is.EqualTo(chooseSecond ? Data(second) : originalData));
                GC.Collect();
                Assert.That(type.GetField("Seen")!.GetValue(null), Is.SameAs(array));
            }
            foreach (var create in Targets())
            foreach (var chooseSecond in new[] { false, true })
            {
                var results = new List<(Type? Failure, string? Message, byte[]? Data)>();
                foreach (var type in new[] { original, recovered, rebuilt })
                {
                    var array = create();
                    type.GetField("Trace")!.SetValue(null, 0);
                    Exception? failure = null;
                    try { type.GetMethod("Fill")!.Invoke(null, [array, chooseSecond]); }
                    catch (TargetInvocationException exception) { failure = exception.InnerException; }
                    Assert.That(type.GetField("Seen")!.GetValue(null), Is.SameAs(array));
                    Assert.That(type.GetField("Trace")!.GetValue(null), Is.EqualTo(1), "The observation precedes all initializer failures, including a null array.");
                    results.Add((failure?.GetType(), failure?.Message, TryBytes(array)));
                }
                Assert.That(results[1].Failure, Is.EqualTo(results[0].Failure));
                Assert.That(results[2].Failure, Is.EqualTo(results[0].Failure));
                Assert.That(results[1].Message, Is.EqualTo(results[0].Message));
                Assert.That(results[2].Message, Is.EqualTo(results[0].Message));
                Assert.That(results[1].Data, Is.EqualTo(results[0].Data));
                Assert.That(results[2].Data, Is.EqualTo(results[0].Data));
            }
        }
        finally { loader.Unload(); Directory.Delete(root, true); }
    }

    [TestCase("mutable")]
    [TestCase("ordinary owner")]
    [TestCase("static constructor")]
    [TestCase("no rva")]
    [TestCase("address")]
    [TestCase("escaped handle")]
    [TestCase("local handle")]
    [TestCase("custom helper")]
    [TestCase("reference data")]
    [TestCase("wrong data size")]
    public void UnsupportedOrObservableFieldStorageKeepsItsOriginalTokens(string reason)
    {
        var (module, first, _) = Fixture();
        if (reason == "mutable") first.IsInitOnly = false;
        if (reason == "ordinary owner") first.DeclaringType!.Name = "OrdinaryData";
        if (reason == "no rva") first.HasFieldRva = false;
        if (reason == "reference data") first.Signature!.FieldType = module.CorLibTypeFactory.Object;
        if (reason == "wrong data size") first.FieldRva = new DataSegment(new byte[15]);
        if (reason == "static constructor")
        {
            var constructor = new MethodDefinition(".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            first.DeclaringType!.Methods.Add(constructor);
            constructor.CilMethodBody = new CilMethodBody();
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        if (reason is "address" or "escaped handle" or "local handle" or "custom helper")
        {
            var consumer = new MethodDefinition("Unsupported", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            module.GetAllTypes().Single(type => type.FullName == "Tests.Initializer").Methods.Add(consumer);
            var body = consumer.CilMethodBody = new CilMethodBody();
            if (reason == "address") body.Instructions.Add(CilOpCodes.Ldsflda, first);
            else
            {
                if (reason == "custom helper") body.Instructions.Add(CilOpCodes.Ldnull);
                body.Instructions.Add(CilOpCodes.Ldtoken, first);
                if (reason == "local handle")
                {
                    var local = new CilLocalVariable(module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeFieldHandle").ToTypeSignature(true));
                    body.LocalVariables.Add(local);
                    body.Instructions.Add(CilOpCodes.Stloc, local);
                    body.Instructions.Add(CilOpCodes.Ret);
                }
                if (reason == "custom helper")
                {
                    var custom = new TypeDefinition("Tests", "RuntimeHelpers", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
                    module.TopLevelTypes.Add(custom);
                    var helper = new MethodDefinition("InitializeArray", MethodAttributes.Public | MethodAttributes.Static,
                        MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [
                            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Array").ToTypeSignature(false),
                            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeFieldHandle").ToTypeSignature(true)]));
                    custom.Methods.Add(helper);
                    body.Instructions.Add(CilOpCodes.Call, helper);
                    body.Instructions.Add(CilOpCodes.Ret);
                }
            }
            if (reason is "address" or "escaped handle")
            { body.Instructions.Add(CilOpCodes.Pop); body.Instructions.Add(CilOpCodes.Ret); }
        }
        var tokens = module.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.CilMethodBody != null)
            .SelectMany(method => method.CilMethodBody!.Instructions).Where(instruction => ReferenceEquals(instruction.Operand, first)).ToArray();
        var opcodes = tokens.Select(instruction => instruction.OpCode).ToArray();
        var storage = Storage(module);
        CSharpArrayInitializerData.Restore([module, storage], storage, []);
        Assert.That(tokens.Select(instruction => instruction.OpCode), Is.EqualTo(opcodes));
        Assert.That(tokens.All(instruction => ReferenceEquals(instruction.Operand, first)), Is.True);
    }

    [Test]
    public void EqualDataUsesOneImmutableBlobAndRepeatedRestorationAddsNothing()
    {
        var (module, first, second) = Fixture();
        second.FieldRva = new DataSegment(Data(first));
        var storage = Storage(module);
        CSharpArrayInitializerData.Restore([module, storage], storage, []);
        var fields = storage.GetAllTypes().SelectMany(type => type.Fields).ToArray();
        Assert.That(fields, Has.Length.EqualTo(1));
        Assert.That(fields[0].IsStatic && fields[0].IsInitOnly && fields[0].HasFieldRva, Is.True);
        Assert.That(Data(fields[0]), Is.EqualTo(Data(first)));
        Assert.That(storage.GetAllTypes().SelectMany(type => type.Methods).Single().CilMethodBody!.Instructions.Select(instruction => instruction.OpCode),
            Is.EqualTo(new[] { CilOpCodes.Ldtoken, CilOpCodes.Ret }));
        CSharpArrayInitializerData.Restore([module, storage], storage, []);
        Assert.That(storage.GetAllTypes().SelectMany(type => type.Fields).Count(), Is.EqualTo(1));
        Assert.That(storage.GetAllTypes().SelectMany(type => type.Methods).Count(), Is.EqualTo(1));
    }

    private static IEnumerable<Func<Array?>> Targets()
    {
        yield return () => null;
        yield return () => new byte[16]; yield return () => new sbyte[16]; yield return () => new bool[16];
        yield return () => new char[8]; yield return () => new short[8]; yield return () => new ushort[8];
        yield return () => new int[4]; yield return () => new uint[4]; yield return () => new float[4];
        yield return () => new long[2]; yield return () => new ulong[2]; yield return () => new double[2];
        yield return () => new int[2, 2]; yield return () => new int[0]; yield return () => new int[1];
        yield return () => new int[5]; yield return () => new object[4];
    }

    private static byte[] Bytes(Array array)
    { var data = new byte[Buffer.ByteLength(array)]; Buffer.BlockCopy(array, 0, data, 0, data.Length); return data; }
    private static byte[]? TryBytes(Array? array)
    { if (array == null) return null; try { return Bytes(array); } catch (ArgumentException) { return null; } }
    private static byte[] Data(FieldDefinition field) => ((IReadableSegment)field.FieldRva!).ToArray();
    private static byte[] Write(ModuleDefinition module) { using var output = new MemoryStream(); module.Write(output); return output.ToArray(); }
    private static System.Reflection.Assembly Load(byte[] image) => System.Reflection.Assembly.Load(image);

    private static ModuleDefinition Storage(ModuleDefinition source)
    {
        var assembly = new AssemblyDefinition("ArrayData" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition(assembly.Name + ".dll", (AsmResolver.DotNet.AssemblyReference)source.CorLibTypeFactory.CorLibScope);
        assembly.Modules.Add(module);
        return module;
    }

    private static (ModuleDefinition Module, FieldDefinition First, FieldDefinition Second) Fixture()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public static class Initializer {
                    public static System.Array Seen; public static int Trace;
                    public static int[] BlobA() => new int[] { 0x12345678, unchecked((int)0x87654321), int.MinValue, int.MaxValue };
                    public static int[] BlobB() => new int[] { -1, 0, 0x7f800001, unchecked((int)0xff800000) };
                    public static int[] Build(bool second) => new int[4];
                    public static void Fill(System.Array target, bool second) { }
                    private static void Observe(System.Array value) { Seen = value; Trace++; }
                }
            }
            """));
        // Model input metadata predating this compiler-owned module marker.
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var type = module.GetAllTypes().Single(type => type.FullName == "Tests.Initializer");
        var first = (FieldDefinition)type.Methods.Single(method => method.Name == "BlobA").CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Ldtoken).Operand!;
        var second = (FieldDefinition)type.Methods.Single(method => method.Name == "BlobB").CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Ldtoken).Operand!;
        var initialize = (IMethodDescriptor)type.Methods.Single(method => method.Name == "BlobA").CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call).Operand!;
        foreach (var method in type.Methods.Where(method => method.Name == "Build" || method.Name == "Fill"))
        {
            var build = method.Name == "Build";
            var body = method.CilMethodBody = new CilMethodBody();
            var array = new CilLocalVariable(module.CorLibTypeFactory.Int32.MakeSzArrayType());
            if (build)
            {
                body.LocalVariables.Add(array);
                body.Instructions.Add(CilOpCodes.Ldc_I4_4); body.Instructions.Add(CilOpCodes.Newarr, module.CorLibTypeFactory.Int32.Type);
                body.Instructions.Add(CilOpCodes.Stloc, array); body.Instructions.Add(CilOpCodes.Ldloc, array);
            }
            else body.Instructions.Add(CilOpCodes.Ldarg_0);
            body.Instructions.Add(CilOpCodes.Call, type.Methods.Single(method => method.Name == "Observe"));
            body.Instructions.Add(build ? CilOpCodes.Ldarg_0 : CilOpCodes.Ldarg_1);
            var firstTarget = new CilInstruction(build ? CilOpCodes.Ldloc : CilOpCodes.Ldarg_0, build ? array : null);
            var done = new CilInstruction(build ? CilOpCodes.Ldloc : CilOpCodes.Ret, build ? array : null);
            body.Instructions.Add(CilOpCodes.Brfalse, firstTarget.CreateLabel());
            if (build) body.Instructions.Add(CilOpCodes.Ldloc, array); else body.Instructions.Add(CilOpCodes.Ldarg_0);
            body.Instructions.Add(CilOpCodes.Ldtoken, second); body.Instructions.Add(CilOpCodes.Call, initialize);
            body.Instructions.Add(CilOpCodes.Br, done.CreateLabel());
            body.Instructions.Add(firstTarget); body.Instructions.Add(CilOpCodes.Ldtoken, first); body.Instructions.Add(CilOpCodes.Call, initialize);
            body.Instructions.Add(done);
            if (build) body.Instructions.Add(CilOpCodes.Ret);
        }
        return (module, first, second);
    }

    private static byte[] Compile(string source, string? helper = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))).ToList();
        if (helper != null) references.Add(MetadataReference.CreateFromFile(helper));
        var compilation = CSharpCompilation.Create("ArrayInitializer" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.CSharp10))], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics));
        return output.ToArray();
    }
}
