using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using LibCpp2IL.BinaryStructures;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ObjectTypeTestRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    private const string Wrapper = "40 53 48 83 ec 20 48 8b 49 10 48 8b da b2 01 e8 2c b5 2e fb 48 8b d0 48 8b cb e8 c1 45 31 fb 48 85 c0 0f 95 c0 48 83 c4 20 5b c3";
    private const string NativeHelper = "48 89 5c 24 08 48 89 74 24 10 57 48 83 ec 20 48 8b da 48 8b f9 48 85 c9 74 7f 48 8b 31 48 8b cb 48 8b d6 e8 78 7f fd ff 84 c0 75 5a f6 86 33 01 00 00 10 74 64 f6 83 14 01 00 00 20 75 0c 0f b6 43 2a 3c 13 74 04 3c 1e 75 1f 48 8b 43 70 48 85 c0 74 16 48 8b 50 28 48 85 d2 74 0d 48 8b cf e8 ac 68 00 00 48 85 c0 75 1d 33 c0 48 3b 1d ce 38 ba 07 48 0f 44 c7 48 8b 5c 24 30 48 8b 74 24 38 48 83 c4 20 5f c3 48 8b c7 48 8b 5c 24 30 48 8b 74 24 38 48 83 c4 20 5f c3 48 8b 5c 24 30 33 c0 48 8b 74 24 38 48 83 c4 20 5f c3";

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [Test]
    public void NativeRuntimeTypeWrapperAndEveryHelperReturnAreProven()
    {
        Assert.That(X86KeyFunctionAddresses.MatchRuntimeTypeIsInstanceOfType(Decode(Wrapper, 0x18510D9D0)), Is.EqualTo(0x180421FB0UL));
        Assert.That(X86KeyFunctionAddresses.ReturnsOriginalObjectOrNull(Decode(NativeHelper, 0x180421FB0)), Is.True);
        var wrongReturn = Convert.FromHexString(NativeHelper.Replace(" ", "")); wrongReturn[136] ^= 1;
        Assert.That(X86KeyFunctionAddresses.ReturnsOriginalObjectOrNull(Decode(wrongReturn, 0x180421FB0)), Is.False, "a different object or class pointer is not an IsInst result");
        var corrupt = Convert.FromHexString(Wrapper.Replace(" ", "")); corrupt[24] ^= 1;
        Assert.That(X86KeyFunctionAddresses.MatchRuntimeTypeIsInstanceOfType(Decode(corrupt, 0x18510D9D0)), Is.Zero, "the actual receiver must reach the helper in RCX");
        var skippedZero = Convert.FromHexString(NativeHelper.Replace(" ", "")); skippedZero[25] = 0x90;
        Assert.That(X86KeyFunctionAddresses.ReturnsOriginalObjectOrNull(Decode(skippedZero, 0x180421FB0)), Is.False, "a branch cannot bypass the return-value definition");
        var trap = Decode(NativeHelper, 0x180421FB0).ToList(); trap.Insert(6, new Iced.Intel.Instruction { Code = Iced.Intel.Code.Int3 });
        Assert.That(X86KeyFunctionAddresses.ReturnsOriginalObjectOrNull(trap), Is.False);
    }

    [Test]
    public void AReflectionGetTypeCallInSystemTypeIsNotATypeTest()
    {
        const string body = "53 48 83 ec 20 48 8b d9 48 85 d2 75 08 32 c0 48 83 c4 20 5b c3 48 8b 0a 48 83 c1 20 e8 0e 54 34 fb 4c 8b 03 48 8b d0 48 8b cb 4d 8b 88 98 02 00 00 4d 8b 80 a0 02 00 00 48 83 c4 20 5b 41 ff e1";
        Assert.That(X86KeyFunctionAddresses.MatchRuntimeTypeIsInstanceOfType(Decode(body, 0x1850DE490)), Is.Zero);
    }

    [TestCase("object", false)]
    [TestCase("string", false)]
    [TestCase("string", true)]
    [TestCase("exception", false)]
    [TestCase("exception", true)]
    [TestCase("int", false)]
    [TestCase("nullable", false)]
    [TestCase("strings", false)]
    [TestCase("objects", false)]
    [TestCase("enumerable", false)]
    [TestCase("list", true)]
    public void TypeTestsPreserveObjectIdentityAndNullResultsInCilAndRecompiledCSharp(string kind, bool copiedTarget)
    {
        var (target, runtimeType) = Target(kind);
        var (context, call) = Context(target, copiedTarget);
        KeyFunctionRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IsInst));
        Assert.That(call.Operands, Has.Count.EqualTo(3), "incidental native registers are not helper arguments");
        foreach (var method in Compile(context))
            foreach (var input in Inputs())
            {
                var expected = runtimeType.IsInstanceOfType(input) ? input : null;
                Assert.That(method.Invoke(null, [input]), Is.SameAs(expected), $"{kind}: {input?.GetType().Name ?? "null"}");
            }
    }

    [TestCase("object", false)]
    [TestCase("string", false)]
    [TestCase("string", true)]
    [TestCase("int", false)]
    [TestCase("nullable", true)]
    [TestCase("objects", true)]
    [TestCase("enumerable", false)]
    public void AResolvedNativeClassTargetKeepsTheRepresentedTypeAndObjectIdentity(string kind, bool copiedTarget)
    {
        var (target, runtimeType) = Target(kind);
        var (context, call) = Context(target, copiedTarget);
        var nativeClass = new RuntimeClassTypeAnalysisContext(target, target.DeclaringAssembly);
        context.ControlFlowGraph!.Instructions.First().SetOperand(1, nativeClass);
        if (!copiedTarget) call.SetOperand(3, nativeClass);
        KeyFunctionRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IsInst));
        Assert.That(call.Operands[1], Is.SameAs(target));
        foreach (var method in Compile(context))
        foreach (var input in Inputs())
            Assert.That(method.Invoke(null, [input]), Is.SameAs(runtimeType.IsInstanceOfType(input) ? input : null));
    }

    [Test]
    public void ANativeTypeDescriptorIsNotAClassTargetForObjectIsInst()
    {
        var (context, call) = Context(app.SystemTypes.SystemStringType, false);
        call.SetOperand(3, new RuntimeTypeMetadataAnalysisContext(app.SystemTypes.SystemStringType, app.AssembliesByName["mscorlib"]));
        KeyFunctionRecovery.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
    }

    [Test]
    public void GenericTypeTestKeepsBoxedAndReferenceIdentity()
    {
        var (context, call) = Context(app.SystemTypes.SystemObjectType, false);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, context);
        context.GenericParameters.Add(parameter); call.SetOperand(3, parameter);
        KeyFunctionRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IsInst));
        foreach (var method in Compile(context))
            foreach (var target in new[] { typeof(string), typeof(int), typeof(int?), typeof(IEnumerable<string>), typeof(object) })
                foreach (var input in Inputs())
                    Assert.That(method.MakeGenericMethod(target).Invoke(null, [input]),
                        Is.SameAs(target.IsInstanceOfType(input) ? input : null), target.FullName);
    }

    [Test]
    public void UnusedTypeTestsRemainAtTheirOriginalPosition()
    {
        var (context, call) = Context(app.SystemTypes.SystemStringType, false);
        context.ControlFlowGraph!.Instructions.Last(i => i.OpCode == OpCode.Return).SetOperands(context.ParameterLocals[0]);
        KeyFunctionRecovery.Run(context); DeadCodeEliminator.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IsInst));
        foreach (var method in Compile(context))
            foreach (var input in Inputs()) Assert.That(method.Invoke(null, [input]), Is.SameAs(input));
    }

    [TestCase("dynamic-type")]
    [TestCase("pointer-type")]
    [TestCase("byref-type")]
    [TestCase("native-object")]
    [TestCase("value-object")]
    public void UnprovenTypeOrObjectOperandsStayUnresolved(string kind)
    {
        var (context, call) = Context(app.SystemTypes.SystemStringType, false);
        if (kind == "dynamic-type") call.SetOperand(3, new LocalVariable("type", new Register(null, "type"), new RuntimeClassTypeAnalysisContext(app.SystemTypes.SystemObjectType, app.AssembliesByName["mscorlib"])));
        if (kind == "pointer-type") call.SetOperand(3, new PointerTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        if (kind == "byref-type") call.SetOperand(3, new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        if (kind == "native-object") context.ParameterLocals[0].Type = app.SystemTypes.SystemIntPtrType;
        if (kind == "value-object") context.ParameterLocals[0].Type = app.SystemTypes.SystemInt32Type;
        KeyFunctionRecovery.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
    }

    private (TypeAnalysisContext Context, Type Runtime) Target(string kind) => kind switch
    {
        "object" => (app.SystemTypes.SystemObjectType, typeof(object)),
        "string" => (app.SystemTypes.SystemStringType, typeof(string)),
        "exception" => (app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Exception")!, typeof(Exception)),
        "int" => (app.SystemTypes.SystemInt32Type, typeof(int)),
        "nullable" => (new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Nullable`1")!, [app.SystemTypes.SystemInt32Type]), typeof(int?)),
        "strings" => (new SzArrayTypeAnalysisContext(app.SystemTypes.SystemStringType), typeof(string[])),
        "objects" => (new SzArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType), typeof(object[])),
        "enumerable" => (new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.IEnumerable`1")!, [app.SystemTypes.SystemStringType]), typeof(IEnumerable<string>)),
        "list" => (new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!, [app.SystemTypes.SystemStringType]), typeof(List<string>)),
        _ => throw new ArgumentException(kind),
    };

    private (MethodAnalysisContext Context, Instruction Call) Context(TypeAnalysisContext target, bool copiedTarget)
    {
        var value = new LocalVariable("value", new Register(null, "rcx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"));
        var type = new LocalVariable("type", new Register(null, "rdx"));
        var call = new Instruction(1, OpCode.Call, new StringLiteral(nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst)), result,
            value, copiedTarget ? type : target, Imm(42), Imm(99));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Test", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            Locals = [value, result, type], ParameterLocals = [value],
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, type, target), call, new Instruction(2, OpCode.Return, result)]),
        };
        return (context, call);
    }

    private static object?[] Inputs() => [null, new object(), new string(['a', 'b']), new InvalidOperationException("original"), new ArgumentException("original"),
        new EqualException(), 42, 43L, new[] { "a", "b" }, new object[] { "a" }, new[] { 1 }, new List<string> { "a" }, new List<object> { "a" }];
    private sealed class EqualException : Exception { public override bool Equals(object? obj) => true; public override int GetHashCode() => 0; }

    private static IEnumerable<Iced.Intel.Instruction> Decode(string hex, ulong address) => Decode(Convert.FromHexString(hex.Replace(" ", "")), address);
    private static IEnumerable<Iced.Intel.Instruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<Iced.Intel.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result;
    }

    internal static MethodInfo[] Compile(MethodAnalysisContext context)
    {
        var assembly = new AssemblyDefinition("TypeTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("TypeTest.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "TypeTest", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Test", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, context.GenericParameters.Count,
                context.ParameterLocals.Select(parameter => parameter.Type?.ToTypeSignature() ?? module.CorLibTypeFactory.Object).ToArray())); type.Methods.Add(method);
        foreach (var generic in context.GenericParameters) method.GenericParameters.Add(new GenericParameter(generic.Name));
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream);
        var bytes = stream.ToArray(); var direct = Assembly.Load(bytes);
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("TypeTest.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("TypeTest.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("TypeTestSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        var recompiled = Assembly.Load(output.ToArray());
        return [direct.GetType("Tests.TypeTest")!.GetMethod("Test")!, recompiled.GetType("Tests.TypeTest")!.GetMethod("Test")!];
    }
}
