using System;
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

namespace Cpp2IL.Core.Tests;

public class RecoveredReadonlyFieldWriteTests
{
    private static readonly Lazy<byte[]> ReferenceImage = new(CreateReferenceImage);

    [Test]
    public void VisibleBackingFieldsRetainTheirStorageWhenNoAutomaticPropertyWasEmitted()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            public class Item {
                private readonly object Data;
                public static void Write(Item receiver, object value) {}
                public static object Read(Item receiver) { return receiver.Data; }
            }
            """));
        var owner = module.GetAllTypes().Single(type => type.Name == "Item");
        var field = owner.Fields.Single(); field.Name = "<Data>k__BackingField";
        var writer = owner.Methods.Single(method => method.Name == "Write");
        var il = (writer.CilMethodBody = new CilMethodBody()).Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, field); il.Add(CilOpCodes.Ret);
        var original = Write(module); var source = Decompile(original);
        Assert.That(source, Does.Contain("WritableReference"));
        foreach (var image in new[] { original, Compile(source) })
        WithAssembly(image, assembly =>
        {
            var item = assembly.GetType("Item")!;
            Assert.That(item.GetFields(BindingFlags.Instance | BindingFlags.NonPublic).Single().IsInitOnly, Is.True);
            var receiver = Activator.CreateInstance(item); var value = new object();
            item.GetMethod("Write")!.Invoke(null, [receiver, value]);
            GC.Collect(); Assert.That(item.GetMethod("Read")!.Invoke(null, [receiver]), Is.SameAs(value));
            var failure = Assert.Throws<TargetInvocationException>(() => item.GetMethod("Write")!.Invoke(null, [null, value]));
            Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
        });
    }

    [TestCase("in")]
    [TestCase("out")]
    [TestCase("readonly this")]
    [TestCase("pointer")]
    [TestCase("hidden field")]
    public void UnsupportedStorageAndHiddenFieldsStayExplicit(string kind)
    {
        var text = kind == "hidden field" ? """
            public class Base { public readonly object Data; }
            public class Item : Base {
                public new object Data;
                public void Write(object value) {}
            }
            """ : $$"""
            public unsafe struct Item {
                public readonly {{(kind == "pointer" ? "int*" : "int")}} Data;
                {{(kind == "readonly this" ? "public readonly void Write(int value) {}" :
                  kind == "out" ? "public static void Write(out Item receiver, int value) { receiver = default; }" :
                  kind == "in" ? "public static void Write(in Item receiver, int value) {}" :
                  "public static void Write(ref Item receiver, int* value) {}")}}
            }
            """;
        var module = ModuleDefinition.FromBytes(Compile(text));
        var owner = module.GetAllTypes().Single(type => type.Name == "Item");
        var method = owner.Methods.Single(method => method.Name == "Write");
        var field = module.GetAllTypes().Single(type => type.Name == (kind == "hidden field" ? "Base" : "Item")).Fields.Single();
        var il = (method.CilMethodBody = new CilMethodBody()).Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, field); il.Add(CilOpCodes.Ret);
        var source = Decompile(Write(module));
        Assert.That(source, Does.Not.Contain("WritableReference"), source);
        Assert.That(source, Does.Contain("Data ="), source);
    }

    [TestCase("public")]
    [TestCase("protected")]
    [TestCase("implicit")]
    public void InheritedWritesRetainTheOriginalReceiverAndRightHandFailure(string access)
    {
        var module = ModuleDefinition.FromBytes(Compile($$"""
            namespace Tests {
                public class Records {
                    public static int Trace; public static bool Fail;
                    public static Derived Receiver(Derived value) { Trace = Trace * 10 + 1; return value; }
                    public static object Value(object value) {
                        Trace = Trace * 10 + 2;
                        if (Fail) throw new System.InvalidOperationException("right value"); return value;
                    }
                }
                public class Base {
                    {{(access == "public" ? "public" : "protected")}} readonly object Data;
                    public object Read() { return Data; }
                }
                public class Derived : Base {
                    public static object Write(Derived receiver, object value) { return value; }
                    public object WriteImplicit(object value) { return value; }
                }
            }
            """));
        var field = module.GetAllTypes().Single(type => type.Name == "Base").Fields.Single();
        var owner = module.GetAllTypes().Single(type => type.Name == "Derived");
        var method = owner.Methods.Single(method => method.Name == (access == "implicit" ? "WriteImplicit" : "Write"));
        var records = module.GetAllTypes().Single(type => type.Name == "Records");
        var il = (method.CilMethodBody = new CilMethodBody()).Instructions;
        method.CilMethodBody.LocalVariables.Add(new CilLocalVariable(module.CorLibTypeFactory.Object));
        il.Add(CilOpCodes.Ldarg_0);
        if (access != "implicit") il.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Receiver"));
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Value"));
        il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Stloc_0); il.Add(CilOpCodes.Stfld, field); il.Add(CilOpCodes.Ldloc_0); il.Add(CilOpCodes.Ret);
        var original = Write(module); var source = Decompile(original); var rebuilt = Compile(source);
        Assert.That(source, Does.Contain("WritableReference"));
        foreach (var bytes in new[] { original, rebuilt })
        WithAssembly(bytes, assembly =>
        {
            var derived = assembly.GetType("Tests.Derived")!;
            var state = assembly.GetType("Tests.Records")!;
            Assert.That(derived.BaseType!.GetField("Data", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.IsInitOnly, Is.True);
            foreach (var nullReceiver in access == "implicit" ? new[] { false } : new[] { false, true })
            foreach (var failure in new[] { false, true })
            {
                var receiver = nullReceiver ? null : Activator.CreateInstance(derived);
                var value = new object(); state.GetField("Trace")!.SetValue(null, 0); state.GetField("Fail")!.SetValue(null, failure);
                object? returned = null; Exception? thrown = null;
                try { returned = derived.GetMethod(method.Name!)!.Invoke(access == "implicit" ? receiver : null,
                    access == "implicit" ? [value] : [receiver, value]); }
                catch (TargetInvocationException exception) { thrown = exception.InnerException; }
                Assert.That(thrown?.GetType(), Is.EqualTo(failure ? typeof(InvalidOperationException) : nullReceiver ? typeof(NullReferenceException) : null));
                Assert.That(state.GetField("Trace")!.GetValue(null), Is.EqualTo(access == "implicit" ? 2 : 12));
                if (thrown == null)
                {
                    Assert.That(returned, Is.SameAs(value));
                    GC.Collect();
                    Assert.That(derived.GetMethod("Read")!.Invoke(receiver, null), Is.SameAs(value));
                }
                else if (receiver != null) Assert.That(derived.GetMethod("Read")!.Invoke(receiver, null), Is.Null);
            }
        });
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void StructWritesMutateTheSameRefStorageAndRetainUnwrittenFields(bool generic, bool ownMethod)
    {
        var module = ModuleDefinition.FromBytes(Compile($$"""
            namespace Tests {
                public class Records {
                    public static int Trace; public static bool Fail;
                    public static T Value<T>(T value) { Trace++; if (Fail) throw new System.InvalidOperationException("right value"); return value; }
                }
                public struct Item{{(generic ? "<T>" : "")}} {
                    public int Other; public readonly {{(generic ? "T" : "object")}} Data;
                    public void Write({{(generic ? "T" : "object")}} value) {}
                    public static {{(generic ? "T" : "object")}} WriteRef(ref Item{{(generic ? "<T>" : "")}} receiver, {{(generic ? "T" : "object")}} value) { return value; }
                }
            }
            """));
        var owner = module.GetAllTypes().Single(type => type.Name!.ToString().StartsWith("Item"));
        var field = owner.Fields.Single(field => field.Name == "Data");
        var method = owner.Methods.Single(method => method.Name == (ownMethod ? "Write" : "WriteRef"));
        var records = module.GetAllTypes().Single(type => type.Name == "Records");
        var body = method.CilMethodBody = new CilMethodBody();
        body.LocalVariables.Add(new CilLocalVariable(field.Signature!.FieldType));
        var il = body.Instructions; il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1);
        il.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Value").MakeGenericInstanceMethod([field.Signature.FieldType]));
        il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Stloc_0);
        var receiver = generic ? new GenericInstanceTypeSignature(owner, true, [new GenericParameterSignature(GenericParameterType.Type, 0)]) : owner.ToTypeSignature();
        il.Add(CilOpCodes.Stfld, new MemberReference(receiver.ToTypeDefOrRef(), field.Name, field.Signature));
        if (!ownMethod) il.Add(CilOpCodes.Ldloc_0);
        il.Add(CilOpCodes.Ret);
        var original = Write(module); var source = Decompile(original); var rebuilt = Compile(source);
        Assert.That(source, Does.Contain(ownMethod ? "ref this" : "ref receiver"));
        foreach (var bytes in new[] { original, rebuilt })
        WithAssembly(bytes, assembly =>
        {
            var item = assembly.GetType(generic ? "Tests.Item`1" : "Tests.Item")!;
            if (generic) item = item.MakeGenericType(typeof(object));
            var state = assembly.GetType("Tests.Records")!;
            Assert.That(item.GetField("Data")!.IsInitOnly, Is.True);
            foreach (var failure in new[] { false, true })
            {
                var storage = Activator.CreateInstance(item)!; item.GetField("Other")!.SetValue(storage, 47);
                var value = new object(); state.GetField("Trace")!.SetValue(null, 0); state.GetField("Fail")!.SetValue(null, failure);
                object?[] values = ownMethod ? [value] : [storage, value];
                Exception? thrown = null; object? returned = null;
                try { returned = item.GetMethod(method.Name!)!.Invoke(ownMethod ? storage : null, values); }
                catch (TargetInvocationException exception) { thrown = exception.InnerException; }
                if (!ownMethod) storage = values[0]!;
                Assert.That(thrown?.GetType(), Is.EqualTo(failure ? typeof(InvalidOperationException) : null));
                Assert.That(state.GetField("Trace")!.GetValue(null), Is.EqualTo(1));
                Assert.That(item.GetField("Other")!.GetValue(storage), Is.EqualTo(47));
                Assert.That(item.GetField("Data")!.GetValue(storage), failure ? Is.Null : Is.SameAs(value));
                if (!ownMethod && !failure) Assert.That(returned, Is.SameAs(value));
                GC.Collect();
                Assert.That(item.GetField("Data")!.GetValue(storage), failure ? Is.Null : Is.SameAs(value));
            }
        });
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void StaticWritesEvaluateTheValueBeforeInitializingTheFieldOwner(bool valueFailure, bool classFailure)
    {
        var module = ModuleDefinition.FromBytes(Compile($$"""
            namespace Tests {
                public class Records {
                    public static int Trace;
                    public static object Value(object value) {
                        Trace = Trace * 10 + 2;
                        {{(valueFailure ? "throw new System.InvalidOperationException(\"right value\");" : "return value;")}}
                    }
                }
                public class Item {
                    public static readonly object Data;
                    static Item() {
                        Records.Trace = Records.Trace * 10 + 3;
                        {{(classFailure ? "throw new System.ArgumentException(\"class failure\");" : "")}}
                    }
                }
                public class Calls { public static object Write(object value) { return value; } }
            }
            """));
        var field = module.GetAllTypes().Single(type => type.Name == "Item").Fields.Single();
        var method = module.GetAllTypes().Single(type => type.Name == "Calls").Methods.Single(method => method.Name == "Write");
        var valueMethod = module.GetAllTypes().Single(type => type.Name == "Records").Methods.Single(method => method.Name == "Value");
        var body = method.CilMethodBody = new CilMethodBody(); body.LocalVariables.Add(new CilLocalVariable(module.CorLibTypeFactory.Object));
        var il = body.Instructions; il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, valueMethod); il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Stloc_0);
        il.Add(CilOpCodes.Stsfld, field); il.Add(CilOpCodes.Ldloc_0); il.Add(CilOpCodes.Ret);
        var original = Write(module); var source = Decompile(original); var rebuilt = Compile(source);
        Assert.That(source, Does.Contain("WritableReference"));
        foreach (var bytes in new[] { original, rebuilt })
        WithAssembly(bytes, assembly =>
        {
            var value = new object(); var item = assembly.GetType("Tests.Item")!;
            var state = assembly.GetType("Tests.Records")!; var call = assembly.GetType("Tests.Calls")!.GetMethod("Write")!;
            Exception? thrown = null; object? returned = null;
            try { returned = call.Invoke(null, [value]); } catch (TargetInvocationException exception) { thrown = exception.InnerException; }
            Assert.That(thrown?.GetType(), Is.EqualTo(valueFailure ? typeof(InvalidOperationException) : classFailure ? typeof(TypeInitializationException) : null));
            Assert.That(state.GetField("Trace")!.GetValue(null), Is.EqualTo(valueFailure ? 2 : 23));
            if (!valueFailure && !classFailure)
            {
                var stored = item.GetField("Data")!; Assert.That(stored.IsInitOnly, Is.True);
                Assert.That(returned, Is.SameAs(value)); Assert.That(stored.GetValue(null), Is.SameAs(value));
                var next = new object(); Assert.That(call.Invoke(null, [next]), Is.SameAs(next));
                GC.Collect(); Assert.That(stored.GetValue(null), Is.SameAs(next));
            }
        });
    }

    private static byte[] Write(ModuleDefinition module)
    {
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName
                     == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray()) module.CustomAttributes.Remove(attribute);
        using var image = new MemoryStream(); module.Write(image); return image.ToArray();
    }

    private static string Decompile(byte[] image)
    {
        var resolver = new UniversalAssemblyResolver("ReadonlyWrites.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        using var pe = new PEFile("ReadonlyWrites.dll", new MemoryStream(image));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredReadonlyFieldWrites());
        decompiler.AstTransforms.Add(new ICSharpCode.Decompiler.CSharp.Transforms.EscapeInvalidIdentifiers());
        return decompiler.DecompileWholeModuleAsString();
    }

    private static void WithAssembly(byte[] image, Action<Assembly> verify)
    {
        var loader = new AssemblyLoadContext("ReadonlyWrites" + Guid.NewGuid().ToString("N"), true);
        try
        {
            loader.LoadFromStream(new MemoryStream(ReferenceImage.Value));
            verify(loader.LoadFromStream(new MemoryStream(image)));
        }
        finally { loader.Unload(); }
    }
    [TestCase(false, "Number", false)]
    [TestCase(false, "Reference", false)]
    [TestCase(false, "Data", false)]
    [TestCase(true, "Number", false)]
    [TestCase(true, "Reference", false)]
    [TestCase(true, "Data", false)]
    [TestCase(false, "Number", true)]
    public void ManagedWritesKeepReadonlyMetadataValuesAliasesAndOperandFailureOrder(bool generic, string fieldName, bool nested)
    {
        var module = ModuleDefinition.FromBytes(Compile($$"""
            namespace Tests {
                public struct Payload { public int Number; public object Reference; }
                public class Records {
                    public static int Trace;
                    public static bool Fail;
                    public static T Receiver<T>(T receiver) { Trace = Trace * 10 + 1; return receiver; }
                    public static T Value<T>(T value) {
                        Trace = Trace * 10 + 2;
                        if (Fail) throw new System.InvalidOperationException("value failure");
                        return value;
                    }
                }
                public class Item{{(generic ? "<T>" : "")}} {
                    public readonly int Number;
                    public readonly {{(generic ? "T" : "object")}} Reference;
                    public readonly Payload Data;
                    private static class Cpp2ILReadonlyFields_0 { }
                    public Item(int number) { Number = number; }
                    public static int WriteNumber(Item{{(generic ? "<T>" : "")}} receiver, int value) { return value; }
                    public static {{(generic ? "T" : "object")}} WriteReference(Item{{(generic ? "<T>" : "")}} receiver, {{(generic ? "T" : "object")}} value) { return value; }
                    public static Payload WriteData(Item{{(generic ? "<T>" : "")}} receiver, Payload value) { return value; }
                    public class NestedWriter {
                        public static {{(fieldName == "Number" ? "int" : fieldName == "Data" ? "Payload" : generic ? "T" : "object")}} Write{{fieldName}}(
                            Item{{(generic ? "<T>" : "")}} receiver,
                            {{(fieldName == "Number" ? "int" : fieldName == "Data" ? "Payload" : generic ? "T" : "object")}} value) { return value; }
                    }
                    public static {{(fieldName == "Number" ? "int" : fieldName == "Data" ? "Payload" : generic ? "T" : "object")}} ReadAfter(
                        Item{{(generic ? "<T>" : "")}} receiver,
                        {{(fieldName == "Number" ? "int" : fieldName == "Data" ? "Payload" : generic ? "T" : "object")}} value) {
                        {{(nested ? "NestedWriter." : "")}}Write{{fieldName}}(receiver, value); return receiver.{{fieldName}};
                    }
                }
            }
            """));
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName
                     == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray()) module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.Namespace == "Tests" && type.Name!.ToString().StartsWith("Item"));
        var field = owner.Fields.Single(field => field.Name == fieldName);
        var writerOwner = nested ? owner.NestedTypes.Single(type => type.Name == "NestedWriter") : owner;
        var method = writerOwner.Methods.Single(method => method.Name == "Write" + fieldName);
        var records = module.GetAllTypes().Single(type => type.FullName == "Tests.Records");
        var body = method.CilMethodBody = new CilMethodBody();
        body.LocalVariables.Add(new CilLocalVariable(method.Signature!.ReturnType));
        body.Instructions.Add(CilOpCodes.Ldarg_0);
        body.Instructions.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Receiver")
            .MakeGenericInstanceMethod([method.Signature.ParameterTypes[0]]));
        body.Instructions.Add(CilOpCodes.Ldarg_1);
        body.Instructions.Add(CilOpCodes.Call, records.Methods.Single(method => method.Name == "Value")
            .MakeGenericInstanceMethod([method.Signature.ReturnType]));
        body.Instructions.Add(CilOpCodes.Dup);
        body.Instructions.Add(CilOpCodes.Stloc_0);
        var fieldReference = generic ? new MemberReference(method.Signature.ParameterTypes[0].ToTypeDefOrRef(), field.Name, field.Signature) : (IFieldDescriptor)field;
        body.Instructions.Add(CilOpCodes.Stfld, fieldReference);
        body.Instructions.Add(CilOpCodes.Ldloc_0);
        body.Instructions.Add(CilOpCodes.Ret);
        using var raw = new MemoryStream(); module.Write(raw);
        var original = raw.ToArray();
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ReadonlyWrites.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("ReadonlyWrites.dll", new MemoryStream(original));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredReadonlyFieldWrites());
        var source = decompiler.DecompileWholeModuleAsString();
        Assert.That(source, Does.Contain("WritableReference"));
        var regenerated = Compile(source);
        foreach (var image in new[] { original, regenerated })
        {
            var loader = new AssemblyLoadContext("ReadonlyWrites" + Guid.NewGuid().ToString("N"), true);
            try
            {
                var reference = loader.LoadFromStream(new MemoryStream(ReferenceImage.Value));
                loader.Resolving += (_, name) => name.Name == reference.GetName().Name ? reference : null;
                var assembly = loader.LoadFromStream(new MemoryStream(image));
                var item = assembly.GetType(generic ? "Tests.Item`1" : "Tests.Item")!;
                if (generic) item = item.MakeGenericType(typeof(object));
                var actualField = item.GetField(fieldName)!;
                Assert.That(actualField.IsInitOnly, Is.True, source);
                var write = (nested ? item.GetNestedType("NestedWriter")! : item).GetMethod("Write" + fieldName)!;
                var state = assembly.GetType("Tests.Records")!;
                var trace = state.GetField("Trace")!;
                var fail = state.GetField("Fail")!;
                object value = fieldName switch { "Number" => 37, "Reference" => new object(), _ => Activator.CreateInstance(assembly.GetType("Tests.Payload")!)! };
                if (fieldName == "Data")
                {
                    value.GetType().GetField("Number")!.SetValue(value, 37);
                    value.GetType().GetField("Reference")!.SetValue(value, new object());
                }
                foreach (var nullReceiver in new[] { false, true })
                foreach (var failure in new[] { false, true })
                {
                    var receiver = nullReceiver ? null : Activator.CreateInstance(item, 11)!;
                    trace.SetValue(null, 0); fail.SetValue(null, failure);
                    if (failure || nullReceiver)
                    {
                        var exception = Assert.Throws<TargetInvocationException>(() => write.Invoke(null, [receiver, value]));
                        Assert.That(exception!.InnerException!.GetType(), Is.EqualTo(failure ? typeof(InvalidOperationException) : typeof(NullReferenceException)));
                        if (failure) Assert.That(exception.InnerException.Message, Is.EqualTo("value failure"));
                        if (receiver != null && fieldName == "Number") Assert.That(actualField.GetValue(receiver), Is.EqualTo(11));
                        if (receiver != null && fieldName == "Reference") Assert.That(actualField.GetValue(receiver), Is.Null);
                        if (receiver != null && fieldName == "Data")
                        {
                            var unchanged = actualField.GetValue(receiver)!;
                            Assert.That(value.GetType().GetField("Number")!.GetValue(unchanged), Is.Zero);
                            Assert.That(value.GetType().GetField("Reference")!.GetValue(unchanged), Is.Null);
                        }
                    }
                    else
                    {
                        var returned = write.Invoke(null, [receiver, value]);
                        var stored = actualField.GetValue(receiver);
                        if (fieldName == "Reference")
                        {
                            Assert.That(stored, Is.SameAs(value)); Assert.That(returned, Is.SameAs(value));
                            GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
                            Assert.That(actualField.GetValue(receiver), Is.SameAs(value));
                        }
                        else if (fieldName == "Number")
                        { Assert.That(stored, Is.EqualTo(value)); Assert.That(returned, Is.EqualTo(value)); }
                        else
                        {
                            Assert.That(value.GetType().GetField("Number")!.GetValue(stored), Is.EqualTo(37));
                            Assert.That(value.GetType().GetField("Reference")!.GetValue(stored), Is.SameAs(value.GetType().GetField("Reference")!.GetValue(value)));
                        }
                        trace.SetValue(null, 0);
                        var readBack = item.GetMethod("ReadAfter")!.Invoke(null, [receiver, value]);
                        if (fieldName == "Reference") Assert.That(readBack, Is.SameAs(value));
                        else Assert.That(readBack, Is.EqualTo(value));
                    }
                    Assert.That(trace.GetValue(null), Is.EqualTo(12), "The right value is evaluated before the null field store fails.");
                }
            }
            finally { loader.Unload(); }
        }
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("ReadonlyWrites" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name)))
                .Append(MetadataReference.CreateFromImage(ReferenceImage.Value)),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var image = new MemoryStream(); var result = compilation.Emit(image);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + source);
        return image.ToArray();
    }

    private static byte[] CreateReferenceImage()
    {
        var assembly = new AssemblyDefinition("ReadonlyReferenceApi" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var runtime = typeof(object).Assembly.GetName();
        var module = new ModuleDefinition(assembly.Name + ".dll", new AsmResolver.DotNet.AssemblyReference(runtime.Name!, runtime.Version!, false, runtime.GetPublicKeyToken()!));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Cpp2ILInjected", "NativeReferenceStorage",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Abstract
            | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var argument = new GenericParameterSignature(GenericParameterType.Method, 0).MakeByReferenceType();
        var method = new MethodDefinition("WritableReference", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public
            | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static, MethodSignature.CreateStatic(argument, 1, [argument]));
        method.GenericParameters.Add(new GenericParameter("T"));
        var parameter = new ParameterDefinition(1, "source", AsmResolver.PE.DotNet.Metadata.Tables.ParameterAttributes.In);
        parameter.CustomAttributes.Add(new CustomAttribute(module.CorLibTypeFactory.CorLibScope
            .CreateTypeReference("System.Runtime.CompilerServices", "IsReadOnlyAttribute")
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))));
        method.ParameterDefinitions.Add(parameter);
        type.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody();
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        using var image = new MemoryStream(); assembly.WriteManifest(image);
        return image.ToArray();
    }
}
