using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using System.Xml.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class CSharpReferenceOnlyExportTests
{
    [TestCase("System.Numerics", true)]
    [TestCase("OrdinaryOperators", false)]
    public void OnlySourceComparisonDeclarationsNeedNormalization(string name, bool framework)
    {
        using var fixture = new Fixture();
        var module = fixture.CompileInput(name, "public struct Value { public static bool op_Equality(Value left, Value right) => true; }");
        var original = module.GetAllTypes().Single(type => type.Name == "Value").Methods.Single();
        original.IsSpecialName = true;
        fixture.Save(module);
        var bytes = File.ReadAllBytes(Path.Combine(fixture.Input, name + ".dll"));
        CSharpMetadataRestorer.Restore(fixture.Input, fixture.References, preserveMethodBodies: true);
        Assert.That(File.ReadAllBytes(Path.Combine(fixture.Input, name + ".dll")), Is.EqualTo(bytes));
        var normalized = ModuleDefinition.FromFile(Path.Combine(fixture.References, name + ".dll"))
            .GetAllTypes().Single(type => type.Name == "Value").Methods.Single();
        Assert.That(normalized.IsSpecialName, Is.EqualTo(framework));
        Assert.That(normalized.FullName, Is.EqualTo(original.FullName));
        Assert.That(normalized.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode),
            Is.EqualTo(original.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode)));
        Assert.That(normalized.CustomAttributes.Count, Is.EqualTo(framework ? 0 : 1));
    }

    [TestCase("op_Equality", false, false, false)]
    [TestCase("op_Inequality", false, false, false)]
    [TestCase("op_LessThan", false, false, false)]
    [TestCase("op_GreaterThan", false, false, false)]
    [TestCase("op_LessThanOrEqual", false, false, false)]
    [TestCase("op_GreaterThanOrEqual", false, false, false)]
    [TestCase("op_True", false, false, false)]
    [TestCase("op_False", false, false, false)]
    [TestCase("op_Equality", true, false, false)]
    [TestCase("op_Equality", false, true, false)]
    [TestCase("op_Equality", true, true, false)]
    [TestCase("op_Equality", false, false, true)]
    [TestCase("op_Equality", true, true, true)]
    public void ComparisonMethodsKeepOriginalNamesFlagsAndExecutionAcrossRecompiledProjects(string name, bool generic, bool vectorResult, bool paired)
    {
        using var fixture = new Fixture();
        var unary = name is "op_True" or "op_False";
        var owner = generic ? "Value<T>" : "Value";
        var closed = generic ? "Value<int>" : "Value";
        var result = vectorResult ? "Result" : "bool";
        var condition = unary ? "left.Bits > 0" : "left.Bits < right.Bits";
        var returned = vectorResult ? "new Result { Bits = " + condition + " ? 1 : 0 }" : condition;
        var partner = paired ? "public static " + result + " op_Inequality(" + owner + " left, " + owner + " right) => " + returned + ";" : "";
        var declarations = $$"""
            public struct Result { public int Bits; }
            public struct {{owner}} {
                public int Bits;
                public static int Trace;
                public static bool Fail;
                public static {{result}} {{name}}({{owner}} left{{(unary ? "" : ", " + owner + " right")}}) {
                    Trace = Trace * 10 + 3;
                    if (Fail) throw new System.InvalidOperationException("operator failure");
                    return {{returned}};
                }
                {{partner}}
                public static {{owner}} Next(int bits, int tag) {
                    Trace = Trace * 10 + tag;
                    return new {{owner}} { Bits = bits };
                }
            }
            """;
        var operators = fixture.CompileInput("NamedOperators", declarations);
        fixture.Save(operators);
        var arguments = closed + ".Next(left, 1)" + (unary ? "" : ", " + closed + ".Next(right, 2)");
        var consumerSource = $$"""
            public static class Calls {
                public static int Run(int left, int right, bool fail) {
                    {{closed}}.Trace = 0;
                    {{closed}}.Fail = fail;
                    var value = {{closed}}.{{name}}({{arguments}});
                    return {{closed}}.Trace * 10 + {{(vectorResult ? "value.Bits" : "(value ? 1 : 0)")}};
                }
                public static int Trace() => {{closed}}.Trace;
            }
            """;
        fixture.Save(fixture.CompileInput("OperatorCalls", consumerSource));
        var type = operators.GetAllTypes().Single(type => type.Name!.ToString().StartsWith("Value", StringComparison.Ordinal));
        foreach (var method in type.Methods.Where(method => method.Name!.ToString().StartsWith("op_", StringComparison.Ordinal))) method.IsSpecialName = true;
        fixture.Save(operators);
        var inputs = Directory.GetFiles(fixture.Input, "*.dll").ToDictionary(path => Path.GetFileName(path)!, File.ReadAllBytes);
        CsRecoveryOutputFormat.ExportAssemblies(fixture.Input, fixture.Sources);
        foreach (var input in inputs) Assert.That(File.ReadAllBytes(Path.Combine(fixture.Input, input.Key!)), Is.EqualTo(input.Value));
        var normalized = ModuleDefinition.FromFile(Path.Combine(fixture.References, "NamedOperators.dll"));
        var normalizedType = normalized.GetAllTypes().Single(candidate => candidate.FullName == type.FullName);
        Assert.That(normalizedType.Methods.Select(method => method.Name!.ToString()), Is.EqualTo(type.Methods.Select(method => method.Name!.ToString())));
        var originalMethod = type.Methods.Single(method => method.Name == name);
        var normalizedMethod = normalizedType.Methods.Single(method => method.Name == name);
        Assert.That(normalizedMethod.IsSpecialName, Is.EqualTo(paired));
        Assert.That(normalizedMethod.Signature!.ToString(), Is.EqualTo(originalMethod.Signature!.ToString()));
        Assert.That(normalizedMethod.CilMethodBody!.Instructions.Select(instruction => (instruction.OpCode, instruction.Operand?.ToString())),
            Is.EqualTo(originalMethod.CilMethodBody!.Instructions.Select(instruction => (instruction.OpCode, instruction.Operand?.ToString()))));
        var rebuiltOwner = fixture.Compile("NamedOperators");
        var rebuiltCalls = fixture.Compile("OperatorCalls");
        var rebuiltMethod = ModuleDefinition.FromBytes(rebuiltOwner).GetAllTypes().Single(candidate => candidate.FullName == type.FullName)
            .Methods.Single(method => method.Name == name);
        Assert.That(rebuiltMethod.IsSpecialName, Is.True);
        Assert.That(rebuiltMethod.Signature!.ToString(), Is.EqualTo(originalMethod.Signature!.ToString()));
        var repeated = Path.Combine(Path.GetDirectoryName(fixture.Input)!, "Repeated");
        CSharpMetadataRestorer.Restore(fixture.References, repeated, preserveMethodBodies: true);
        var repeat = ModuleDefinition.FromFile(Path.Combine(repeated, "NamedOperators.dll")).GetAllTypes().Single(candidate => candidate.FullName == type.FullName)
            .Methods.Single(method => method.Name == name);
        Assert.That(repeat.IsSpecialName, Is.EqualTo(normalizedMethod.IsSpecialName));
        Assert.That(repeat.CustomAttributes.Count(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.SpecialNameAttribute"),
            Is.EqualTo(paired ? 0 : 1));
        foreach (var state in new[] { (Left: 1, Right: 2, Fail: false), (Left: 2, Right: 1, Fail: false), (Left: -1, Right: -1, Fail: false), (Left: 1, Right: 2, Fail: true) })
        {
            var outcomes = new System.Collections.Generic.List<(object? Value, Type? Failure, string? Message, object? Trace)>();
            foreach (var images in new[] {
                         (Owner: inputs["NamedOperators.dll"], Calls: inputs["OperatorCalls.dll"]),
                         (Owner: File.ReadAllBytes(Path.Combine(fixture.References, "NamedOperators.dll")), Calls: File.ReadAllBytes(Path.Combine(fixture.References, "OperatorCalls.dll"))),
                         (Owner: rebuiltOwner, Calls: rebuiltCalls) })
            {
                var loader = new AssemblyLoadContext("OperatorExport" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedOwner = loader.LoadFromStream(new MemoryStream(images.Owner));
                    loader.Resolving += (_, requested) => requested.Name == "NamedOperators" ? loadedOwner : null;
                    var api = loader.LoadFromStream(new MemoryStream(images.Calls)).GetType("Calls")!;
                    object? value = null;
                    Exception? failure = null;
                    try { value = api.GetMethod("Run")!.Invoke(null, [state.Left, state.Right, state.Fail]); }
                    catch (TargetInvocationException error) { failure = error.InnerException; }
                    outcomes.Add((value, failure?.GetType(), failure?.Message, api.GetMethod("Trace")!.Invoke(null, null)));
                }
                finally { loader.Unload(); }
            }
            Assert.That(outcomes[1], Is.EqualTo(outcomes[0]), state.ToString());
            Assert.That(outcomes[2], Is.EqualTo(outcomes[0]), state.ToString());
            Assert.That(outcomes[0].Trace, Is.EqualTo(unary ? 13 : 123));
            Assert.That(outcomes[0].Failure, Is.EqualTo(state.Fail ? typeof(InvalidOperationException) : null));
        }
    }

    [Test]
    public void InjectedConstructorBridgeStaysExecutableWhileOriginalProjectRecompiles()
    {
        using var fixture = new Fixture();
        var core = fixture.Core;
        var exception = core.GetAllTypes().Single(type => type.FullName == "System.Exception");
        var constructor = exception.Methods.Single(method => method.Name == ".ctor" && method.Signature!.ParameterTypes.Count == 0);
        var bridge = fixture.Module("Cpp2IL.NativeReferences");
        var helper = fixture.Type(bridge, "ExistingStorage");
        var initialize = new MethodDefinition("Initialize", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(bridge.CorLibTypeFactory.Void, [bridge.DefaultImporter.ImportTypeSignature(exception.ToTypeSignature(false))]));
        helper.Methods.Add(initialize);
        initialize.CilMethodBody = new CilMethodBody();
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Call, bridge.DefaultImporter.ImportMethod(constructor));
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        fixture.Save(bridge);
        var original = fixture.Module("ExportCalls");
        var calls = fixture.Type(original, "Calls");
        var seen = new FieldDefinition("Seen", A.FieldAttributes.Public | A.FieldAttributes.Static,
            original.DefaultImporter.ImportTypeSignature(exception.ToTypeSignature(false)));
        calls.Fields.Add(seen);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(original.CorLibTypeFactory.Void, [seen.Signature!.FieldType]));
        calls.Methods.Add(run);
        run.CilMethodBody = new CilMethodBody();
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, seen);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Call, original.DefaultImporter.ImportMethod(initialize));
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        fixture.Save(original);
        var rawBridge = File.ReadAllBytes(Path.Combine(fixture.Input, bridge.Name!));
        CsRecoveryOutputFormat.ExportAssemblies(fixture.Input, fixture.Sources);
        Assert.That(File.ReadAllBytes(Path.Combine(fixture.Input, bridge.Name!)), Is.EqualTo(rawBridge));
        Assert.That(Directory.Exists(Path.Combine(fixture.Sources, "Cpp2IL.NativeReferences")), Is.False);
        Assert.That(XDocument.Load(Path.Combine(fixture.Sources, "Recovered.slnx")).Root!.Elements("Project")
            .Select(element => element.Attribute("Path")!.Value), Is.EqualTo(new[] { "ExportCalls/ExportCalls.csproj" }));
        Assert.That(File.ReadAllText(Path.Combine(fixture.Sources, "source-recovery.tsv")), Does.Contain("Cpp2IL.NativeReferences\tReferenceOnly"));
        var reference = ModuleDefinition.FromFile(Path.Combine(fixture.References, bridge.Name!));
        var retained = reference.GetAllTypes().Single(type => type.Name == "ExistingStorage").Methods.Single();
        Assert.That(retained.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode),
            Is.EqualTo(new[] { CilOpCodes.Ldarg_0, CilOpCodes.Call, CilOpCodes.Ret }));
        Assert.That(retained.CilMethodBody.Instructions[1].Operand, Is.InstanceOf<IMethodDescriptor>().With.Property("Name").EqualTo(".ctor"));
        var rebuilt = fixture.Compile("ExportCalls");
        var bridgeImage = File.ReadAllBytes(Path.Combine(fixture.References, bridge.Name!));
        foreach (var state in new[] { "uninitialized", "initialized", "null" })
        {
            var results = new System.Collections.Generic.List<(Type? Failure, string? Message, int HResult)>();
            foreach (var image in new[] { File.ReadAllBytes(Path.Combine(fixture.Input, original.Name!)), rebuilt })
            {
                var loader = new AssemblyLoadContext("ReferenceExport" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedBridge = loader.LoadFromStream(new MemoryStream(bridgeImage));
                    loader.Resolving += (_, name) => name.Name == "Cpp2IL.NativeReferences" ? loadedBridge : null;
                    var api = loader.LoadFromStream(new MemoryStream(image)).GetType("Tests.Calls")!;
                    Exception? receiver = state == "null" ? null : state == "initialized" ? new Exception("old")
                        : (Exception)RuntimeHelpers.GetUninitializedObject(typeof(Exception));
                    Exception? failure = null;
                    try { api.GetMethod("Run")!.Invoke(null, [receiver]); }
                    catch (TargetInvocationException error) { failure = error.InnerException; }
                    Assert.That(api.GetField("Seen")!.GetValue(null), Is.SameAs(receiver));
                    results.Add((failure?.GetType(), receiver?.Message, receiver?.HResult ?? 0));
                }
                finally { loader.Unload(); }
            }
            Assert.That(results[1], Is.EqualTo(results[0]), state);
        }
    }

    [TestCase(1)]
    [TestCase(2)]
    [TestCase(4)]
    [TestCase(8)]
    public unsafe void PartialPointerFieldWritersRecompileAndRetainBitsStorageAndFailures(int width)
    {
        using var fixture = new Fixture();
        var unsafeType = new TypeDefinition("System.Runtime.CompilerServices", "Unsafe", A.TypeAttributes.Public | A.TypeAttributes.Abstract
            | A.TypeAttributes.Sealed, fixture.Core.CorLibTypeFactory.Object.Type);
        fixture.Core.TopLevelTypes.Add(unsafeType);
        var asMethod = new MethodDefinition("As", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(
            new GenericParameterSignature(GenericParameterType.Method, 1).MakeByReferenceType(), 2,
            [new GenericParameterSignature(GenericParameterType.Method, 0).MakeByReferenceType()]));
        asMethod.GenericParameters.Add(new GenericParameter("TFrom")); asMethod.GenericParameters.Add(new GenericParameter("TTo"));
        unsafeType.Methods.Add(asMethod); asMethod.CilMethodBody = new CilMethodBody();
        asMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); asMethod.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        fixture.Save(fixture.Core);
        var module = fixture.Module("PointerWrites");
        var owner = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(owner);
        var pointer = new FieldDefinition("Pointer", A.FieldAttributes.Private, module.CorLibTypeFactory.Byte.MakePointerType());
        var guard = new FieldDefinition("Guard", A.FieldAttributes.Public, module.CorLibTypeFactory.UInt64);
        owner.Fields.Add(pointer); owner.Fields.Add(guard);
        var value = width switch { 1 => module.CorLibTypeFactory.Byte, 2 => module.CorLibTypeFactory.UInt16,
            4 => module.CorLibTypeFactory.UInt32, _ => module.CorLibTypeFactory.UInt64 };
        var writer = new MethodDefinition("Cpp2IL_WritePrivateField_04000001_" + value.Name, A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [owner.ToTypeSignature().MakeByReferenceType(), value]));
        owner.Methods.Add(writer); writer.CilMethodBody = new CilMethodBody();
        var il = writer.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldflda, pointer); il.Add(CilOpCodes.Ldarg_1);
        il.Add(width switch { 1 => CilOpCodes.Stind_I1, 2 => CilOpCodes.Stind_I2, 4 => CilOpCodes.Stind_I4, _ => CilOpCodes.Stind_I8 }); il.Add(CilOpCodes.Ret);
        var calls = fixture.Type(module, "Calls");
        var count = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        var fail = new FieldDefinition("Fail", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Boolean);
        calls.Fields.Add(count); calls.Fields.Add(fail);
        var next = new MethodDefinition("Next", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(value, [value]));
        calls.Methods.Add(next); next.CilMethodBody = new CilMethodBody(); il = next.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
        il.Add(CilOpCodes.Call, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "GC")
            .CreateMemberReference("Collect", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)));
        var returnValue = new CilInstruction(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Ldsfld, fail); il.Add(CilOpCodes.Brfalse, new CilInstructionLabel(returnValue));
        il.Add(CilOpCodes.Newobj, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))); il.Add(CilOpCodes.Throw);
        il.Add(returnValue); il.Add(CilOpCodes.Ret);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [owner.ToTypeSignature().MakeByReferenceType(), value]));
        owner.Methods.Add(run); run.CilMethodBody = new CilMethodBody(); il = run.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Call, next); il.Add(CilOpCodes.Call, writer);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, pointer); il.Add(CilOpCodes.Conv_U8); il.Add(CilOpCodes.Ret);
        fixture.Save(module);
        var original = File.ReadAllBytes(Path.Combine(fixture.Input, "PointerWrites.dll"));
        try { CsRecoveryOutputFormat.ExportAssemblies(fixture.Input, fixture.Sources); }
        catch (InvalidOperationException exception)
        {
            Assert.Fail(exception.Message + "\n" + File.ReadAllText(Path.Combine(fixture.Sources, "source-recovery.tsv")) + "\n" +
                string.Join('\n', Directory.GetFiles(Path.Combine(fixture.Sources, "PointerWrites"), "*.cs", SearchOption.AllDirectories).Select(File.ReadAllText)));
        }
        Assert.That(File.ReadAllBytes(Path.Combine(fixture.Input, "PointerWrites.dll")), Is.EqualTo(original));
        var normalized = ModuleDefinition.FromFile(Path.Combine(fixture.References, "PointerWrites.dll"));
        foreach (var unchanged in module.GetAllTypes().SelectMany(type => type.Methods).Where(method => method != writer))
        {
            var restored = normalized.GetAllTypes().SelectMany(type => type.Methods).Single(method => method.FullName == unchanged.FullName);
            Assert.That(restored.CilMethodBody!.Instructions.Select(instruction => instruction.ToString()),
                Is.EqualTo(unchanged.CilMethodBody!.Instructions.Select(instruction => instruction.ToString())));
        }
        var normalizedWriter = normalized.GetAllTypes().SelectMany(type => type.Methods).Single(method => method.FullName == writer.FullName);
        Assert.That(normalizedWriter.CilMethodBody!.Instructions[3].OpCode, Is.EqualTo(CilOpCodes.Call));
        var bridgeModule = ModuleDefinition.FromFile(Path.Combine(fixture.References, "Cpp2IL.NativeReferences.dll"));
        VerifyPointerWriteIdempotence(normalized, bridgeModule);
        var rebuilt = fixture.Compile("PointerWrites");
        var references = File.ReadAllBytes(Path.Combine(fixture.References, "Cpp2IL.NativeReferences.dll"));
        Assert.That(Directory.Exists(Path.Combine(fixture.Sources, "Cpp2IL.NativeReferences")), Is.False);
        foreach (var image in new[] { original, File.ReadAllBytes(Path.Combine(fixture.References, "PointerWrites.dll")), rebuilt })
        {
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                loader.LoadFromStream(new MemoryStream(references));
                var assembly = loader.LoadFromStream(new MemoryStream(image));
                var runtimeOwner = assembly.GetType(owner.FullName)!; var runtimeCalls = assembly.GetType(calls.FullName)!;
                var field = runtimeOwner.GetField("Pointer", BindingFlags.NonPublic | BindingFlags.Instance)!;
                Assert.That(field.IsPrivate, Is.True);
                foreach (var initial in new[] { 0UL, ulong.MaxValue, 0x123456789abcdef0UL, 0x8000000000000000UL })
                foreach (var failure in new[] { false, true })
                {
                    var receiver = Activator.CreateInstance(runtimeOwner)!;
                    field.SetValue(receiver, Pointer.Box((void*)(nuint)initial, field.FieldType));
                    runtimeOwner.GetField("Guard")!.SetValue(receiver, 0x2468ace013579bdfUL);
                    runtimeCalls.GetField("Count")!.SetValue(null, 0); runtimeCalls.GetField("Fail")!.SetValue(null, failure);
                    const ulong bits = 0x87654321fedcba98UL;
                    object argument = width switch { 1 => (object)unchecked((byte)bits), 2 => unchecked((ushort)bits),
                        4 => unchecked((uint)bits), _ => bits };
                    object[] arguments = [receiver, argument];
                    if (failure)
                    {
                        var error = Assert.Throws<TargetInvocationException>(() => runtimeOwner.GetMethod("Run")!.Invoke(null, arguments));
                        Assert.That(error!.InnerException, Is.TypeOf<InvalidOperationException>());
                    }
                    else
                    {
                        var mask = width == 8 ? ulong.MaxValue : (1UL << (width * 8)) - 1;
                        Assert.That(runtimeOwner.GetMethod("Run")!.Invoke(null, arguments), Is.EqualTo((initial & ~mask) | (bits & mask)));
                    }
                    Assert.That(runtimeCalls.GetField("Count")!.GetValue(null), Is.EqualTo(1));
                    Assert.That(runtimeOwner.GetField("Guard")!.GetValue(arguments[0]), Is.EqualTo(0x2468ace013579bdfUL));
                    if (failure) Assert.That((ulong)(nuint)Pointer.Unbox(field.GetValue(arguments[0])!), Is.EqualTo(initial));
                }
            }
            finally { loader.Unload(); }
        }
    }

    private static void VerifyPointerWriteIdempotence(ModuleDefinition module, ModuleDefinition storage)
    {
        var bridges = storage.GetAllTypes().Single(type => type.FullName == CSharpPointerFieldWrites.HelperType);
        var bridgeCount = bridges.Methods.Count; var reports = new System.Collections.Generic.List<string>();
        CSharpPointerFieldWrites.Restore([module, storage], storage, reports);
        Assert.That(bridges.Methods.Count, Is.EqualTo(bridgeCount)); Assert.That(reports, Is.Empty);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void LargeTypesKeepUnnamedParametersBoundInGeneratedSource(bool large)
    {
        using var fixture = new Fixture();
        var module = fixture.Module("UnnamedCalls");
        var owner = fixture.Type(module, "Calls");
        var count = large ? 502 : 1;
        for (var index = 0; index < count; index++)
        {
            var method = new MethodDefinition("Add" + index, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
            owner.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Add);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        fixture.Save(module);
        CsRecoveryOutputFormat.ExportAssemblies(fixture.Input, fixture.Sources);
        var rebuilt = fixture.Compile("UnnamedCalls");
        var loaded = Assembly.Load(rebuilt);
        Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Add0")!.Invoke(null, [11, 23]), Is.EqualTo(34));
        Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Add" + (count - 1))!.Invoke(null, [-13, 7]), Is.EqualTo(-6));
    }

    private sealed class Fixture : IDisposable
    {
        private readonly string root = Path.Combine(Path.GetTempPath(), "cpp2il-reference-export-" + Guid.NewGuid().ToString("N"));
        internal string Input => Path.Combine(root, "Assemblies");
        internal string Sources => Path.Combine(root, "CSharp");
        internal string References => Path.Combine(root, "References");
        internal readonly ModuleDefinition Core;

        internal Fixture()
        {
            Directory.CreateDirectory(Input);
            using var stream = typeof(CSharpMetadataRestorer).Assembly.GetManifestResourceStream("Cpp2IL.Core.Framework.mscorlib.dll")!;
            using var image = new MemoryStream(); stream.CopyTo(image);
            Core = ModuleDefinition.FromBytes(image.ToArray());
            Core.Name = "mscorlib.dll";
            foreach (var method in Core.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.CilMethodBody != null))
            {
                method.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = false, MaxStack = 1 };
                method.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull);
                method.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
            }
            Core.Write(Path.Combine(Input, "mscorlib.dll"));
        }

        internal ModuleDefinition Module(string name)
        {
            var module = new ModuleDefinition(name + ".dll", new AssemblyReference(Core.Assembly!));
            new AssemblyDefinition(name, new Version(1, 0, 0, 0)).Modules.Add(module);
            return module;
        }

        internal TypeDefinition Type(ModuleDefinition module, string name)
        {
            var type = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
                module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(type);
            return type;
        }

        internal void Save(ModuleDefinition module) => module.Write(Path.Combine(Input, module.Name!));

        internal ModuleDefinition CompileInput(string name, string source)
        {
            var references = Directory.GetFiles(Input, "*.dll").Where(path => Path.GetFileNameWithoutExtension(path) != name)
                .Select(path => MetadataReference.CreateFromFile(path));
            var compilation = CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)], references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, optimizationLevel: OptimizationLevel.Release));
            using var image = new MemoryStream();
            var emitted = compilation.Emit(image);
            Assert.That(emitted.Success, Is.True, string.Join('\n', emitted.Diagnostics));
            return ModuleDefinition.FromBytes(image.ToArray());
        }

        internal byte[] Compile(string name)
        {
            var trees = Directory.GetFiles(Path.Combine(Sources, name), "*.cs", SearchOption.AllDirectories)
                .Select(path => CSharpSyntaxTree.ParseText(File.ReadAllText(path), path: path));
            var references = Directory.GetFiles(References, "*.dll").Where(path => Path.GetFileNameWithoutExtension(path) != name)
                .Select(CSharpAssemblyAliases.Reference);
            var compilation = CSharpCompilation.Create(name, trees, references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true,
                    assemblyIdentityComparer: DesktopAssemblyIdentityComparer.Default));
            using var output = new MemoryStream();
            var result = compilation.Emit(output);
            Assert.That(result.Success, Is.True, string.Join('\n', result.Diagnostics));
            return output.ToArray();
        }

        public void Dispose() => Directory.Delete(root, true);
    }
}
