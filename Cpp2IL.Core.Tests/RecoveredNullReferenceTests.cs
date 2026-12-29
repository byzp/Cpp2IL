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
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class RecoveredNullReferenceTests
{
    private delegate ref T Forward<T>(bool bind, ref T value);
    private delegate T Read<T>(bool bind, ref T value);
    private delegate void Write<T>(bool bind, ref T storage, T value);
    private delegate ref T NullReference<T>();
    private sealed class Records { public static int Initialized; }
    private struct InitializedValue
    {
        static InitializedValue() { Records.Initialized++; throw new InvalidOperationException("type initialization"); }
    }

    [Test]
    public void PortableNullReferenceDoesNotAllocateInitializeItsTypeOrReadTheReferencedStorage()
    {
        var image = ReferenceImage();
        var loader = new AssemblyLoadContext("NullReferenceApi", true);
        try
        {
            var type = loader.LoadFromStream(new MemoryStream(image)).GetType("Cpp2ILInjected.NativeReferenceStorage")!;
            Assert.That(type.TypeInitializer, Is.Null);
            var api = type.GetMethod("NullReference")!;
            var integer = api.MakeGenericMethod(typeof(int)).CreateDelegate<NullReference<int>>();
            var objects = api.MakeGenericMethod(typeof(object)).CreateDelegate<NullReference<object>>();
            var arrays = api.MakeGenericMethod(typeof(byte[])).CreateDelegate<NullReference<byte[]>>();
            var initialized = api.MakeGenericMethod(typeof(InitializedValue)).CreateDelegate<NullReference<InitializedValue>>();
            for (var count = 0; count < 4; count++)
            {
                Assert.That(Unsafe.IsNullRef(ref integer()), Is.True);
                Assert.That(Unsafe.IsNullRef(ref objects()), Is.True);
                Assert.That(Unsafe.IsNullRef(ref arrays()), Is.True);
                Assert.That(Unsafe.IsNullRef(ref initialized()), Is.True);
                GC.Collect();
            }
            Assert.That(Records.Initialized, Is.Zero);
            Assert.Throws<NullReferenceException>(() => { _ = System.Threading.Volatile.Read(ref integer()); });
        }
        finally { loader.Unload(); }
    }

    [TestCase("integer")]
    [TestCase("reference")]
    [TestCase("array")]
    [TestCase("structure")]
    public void InitializedRefLocalsKeepNullFailuresReassignmentAliasesAndValueEvaluation(string kind)
    {
        var fixture = ModuleDefinition.FromBytes(Compile("""
            public struct Payload { public int Number; public object Identity; }
            public static class Calls {
                public static int Trace; public static bool Fail;
                public static T Next<T>(T value) {
                    Trace++; if (Fail) throw new System.InvalidOperationException("right value"); return value;
                }
                public static T Read<T>(bool bind, ref T value) { return value; }
                public static void Write<T>(bool bind, ref T storage, T value) {}
                public static ref T Forward<T>(bool bind, ref T value) { return ref value; }
                public static ref T Null<T>() { return ref System.Runtime.CompilerServices.Unsafe.NullRef<T>(); }
            }
            """));
        foreach (var attribute in fixture.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName
                     == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray()) fixture.CustomAttributes.Remove(attribute);
        var calls = fixture.GetAllTypes().Single(type => type.Name == "Calls");
        var argument = new GenericParameterSignature(GenericParameterType.Method, 0);
        foreach (var method in calls.Methods.Where(method => method.Name!.ToString() is "Read" or "Write" or "Forward"))
        {
            var body = method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
            var slot = new CilLocalVariable(argument.MakeByReferenceType()); body.LocalVariables.Add(slot);
            var use = new CilInstruction(CilOpCodes.Ldloc, slot); var il = body.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Brfalse, use.CreateLabel());
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stloc, slot); il.Add(use);
            if (method.Name == "Read") il.Add(CilOpCodes.Ldobj, argument.ToTypeDefOrRef());
            if (method.Name == "Write")
            {
                il.Add(CilOpCodes.Ldarg_2);
                il.Add(CilOpCodes.Call, calls.Methods.Single(method => method.Name == "Next").MakeGenericInstanceMethod([argument]));
                il.Add(CilOpCodes.Stobj, argument.ToTypeDefOrRef());
            }
            il.Add(CilOpCodes.Ret);
        }
        var nullMethod = calls.Methods.Single(method => method.Name == "Null");
        var nullBody = (nullMethod.CilMethodBody = new CilMethodBody()).Instructions;
        nullBody.Add(CilOpCodes.Ldc_I4_0); nullBody.Add(CilOpCodes.Conv_U); nullBody.Add(CilOpCodes.Ret);
        using var originalStream = new MemoryStream(); fixture.Write(originalStream); var original = originalStream.ToArray();
        var references = ReferenceImage();
        var directory = Path.Combine(Path.GetTempPath(), "null-reference-" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            var referenceFile = Path.Combine(directory, "Cpp2IL.NativeReferences.dll"); File.WriteAllBytes(referenceFile, references);
            var resolver = new UniversalAssemblyResolver("NullLocals.dll", false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile("NullLocals.dll", new MemoryStream(original));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredRefLocalInitializers());
            decompiler.AstTransforms.Add(new RecoveredNullReferences());
            var source = decompiler.DecompileWholeModuleAsString();
            Assert.That(source, Does.Contain("NativeReferenceStorage.NullReference"));
            Assert.That(source, Does.Not.Contain("Unsafe.NullRef"));
            var rebuilt = Compile(source, referenceFile);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext("NullLocals" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    loader.LoadFromStream(new MemoryStream(references));
                    var assembly = loader.LoadFromStream(new MemoryStream(image)); var type = assembly.GetType("Calls")!;
                    if (kind == "integer") Verify(type, 11, 37);
                    if (kind == "reference") Verify(type, new object(), new object());
                    if (kind == "array") Verify(type, new byte[] { 11 }, new byte[] { 37 });
                    if (kind == "structure")
                    {
                        var payload = assembly.GetType("Payload")!;
                        var first = Activator.CreateInstance(payload)!; var second = Activator.CreateInstance(payload)!;
                        payload.GetField("Number")!.SetValue(first, 11); payload.GetField("Number")!.SetValue(second, 37);
                        payload.GetField("Identity")!.SetValue(first, new object()); payload.GetField("Identity")!.SetValue(second, new object());
                        typeof(RecoveredNullReferenceTests).GetMethod(nameof(Verify), BindingFlags.Static | BindingFlags.NonPublic)!
                            .MakeGenericMethod(payload).Invoke(null, [type, first, second]);
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    [Test]
    public void OrdinaryUnsafeCallsAndUserMethodsArePreserved()
    {
        var image = Compile("""
            public static class Calls {
                public static ref int Direct() { return ref System.Runtime.CompilerServices.Unsafe.NullRef<int>(); }
            }
            namespace User {
                public static class Unsafe {
                    public static int Value;
                    public static ref T NullRef<T>(ref T value) { Value++; return ref value; }
                }
                public static class Calls { public static ref int Run(ref int value) { return ref Unsafe.NullRef(ref value); } }
            }
            """);
        var resolver = new UniversalAssemblyResolver("OrdinaryNulls.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        using var pe = new PEFile("OrdinaryNulls.dll", new MemoryStream(image));
        var tree = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsSingleFile();
        var before = tree.ToString(); new RecoveredNullReferences().Run(tree, null!);
        Assert.That(tree.ToString(), Is.EqualTo(before));
    }

    private static void Verify<T>(Type type, T first, T second)
    {
        var read = type.GetMethod("Read")!.MakeGenericMethod(typeof(T)).CreateDelegate<Read<T>>();
        var write = type.GetMethod("Write")!.MakeGenericMethod(typeof(T)).CreateDelegate<Write<T>>();
        var forward = type.GetMethod("Forward")!.MakeGenericMethod(typeof(T)).CreateDelegate<Forward<T>>();
        var nullReference = type.GetMethod("Null")!.MakeGenericMethod(typeof(T)).CreateDelegate<NullReference<T>>();
        Assert.That(Unsafe.IsNullRef(ref nullReference()), Is.True);
        foreach (var bind in new[] { false, true })
        {
            var value = first;
            ref var alias = ref forward(bind, ref value);
            Assert.That(Unsafe.IsNullRef(ref alias), Is.EqualTo(!bind));
            if (bind)
            {
                Assert.That(Unsafe.AreSame(ref alias, ref value), Is.True); alias = second;
                GC.Collect(); Assert.That(value, Is.EqualTo(second));
                if (typeof(T).IsClass) Assert.That((object?)value, Is.SameAs((object?)second));
                Assert.That(read(true, ref value), Is.EqualTo(second));
            }
            else Assert.Throws<NullReferenceException>(() => read(false, ref value));
            foreach (var failure in new[] { false, true })
            {
                value = first; type.GetField("Trace")!.SetValue(null, 0); type.GetField("Fail")!.SetValue(null, failure);
                Exception? error = null;
                try { write(bind, ref value, second); } catch (Exception exception) { error = exception; }
                Assert.That(error?.GetType(), Is.EqualTo(failure ? typeof(InvalidOperationException) : bind ? null : typeof(NullReferenceException)));
                Assert.That(type.GetField("Trace")!.GetValue(null), Is.EqualTo(1));
                Assert.That(value, Is.EqualTo(bind && !failure ? second : first));
            }
        }
    }

    private static byte[] Compile(string source, string? reference = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        IEnumerable<MetadataReference> references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name)));
        if (reference != null) references = references.Append(MetadataReference.CreateFromFile(reference));
        var compilation = CSharpCompilation.Create("NullLocals" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var image = new MemoryStream(); var emitted = compilation.Emit(image);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source); return image.ToArray();
    }

    private static byte[] ReferenceImage()
    {
        var core = typeof(object).Assembly.GetName();
        var assembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Cpp2IL.NativeReferences.dll", new AsmResolver.DotNet.AssemblyReference(core.Name!, core.Version!, false, core.GetPublicKeyToken()!)); assembly.Modules.Add(module);
        var type = new TypeDefinition("Cpp2ILInjected", "NativeReferenceStorage", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var report = new List<string>(); var first = CSharpMetadataRestorer.RestoreNullReferenceApi(type, report);
        Assert.That(CSharpMetadataRestorer.RestoreNullReferenceApi(type, report), Is.SameAs(first));
        Assert.That(report, Has.Count.EqualTo(1));
        using var image = new MemoryStream(); module.Write(image); return image.ToArray();
    }
}
