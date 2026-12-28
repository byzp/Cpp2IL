using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeScalarValueFieldReadTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CompleteValueReadPreservesAllDateDataBitsInNativeIlAndUnchangedCSharp(bool readonlyField)
    {
        RequireNative();
        var fixture = Fixture(readonlyField);
        Assert.That(NativeScalarValueLayout.MemoryWidth(fixture.ValueType), Is.EqualTo(64));
        IlGenerator.GenerateIlDirect(fixture.Context, fixture.Method);
        Assert.That(fixture.Method.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode.Code == CilCode.Ldfld), Is.True);
        Assert.That(fixture.Method.CilMethodBody.Instructions.Any(instruction => instruction.OpCode.Code is CilCode.Ldflda or CilCode.Ldind_I8), Is.False);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488B4110C3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        var memory = Marshal.AllocHGlobal(32);
        try
        {
            var random = new Random(24919);
            var patterns = new ulong[] { 0, 1, ulong.MaxValue, 0x8000000000000000, 0xc000000000000000,
                0x4000000000000000, 0x7fffffffffffffff, unchecked((ulong)DateTime.MaxValue.Ticks) }
                .Concat(Enumerable.Range(0, 32).Select(_ => unchecked((ulong)random.NextInt64()))).ToArray();
            foreach (var binary in new[] { image, Recompile(image) })
            {
                var holder = System.Reflection.Assembly.Load(binary).GetType("Tests.Holder")!;
                var run = holder.GetMethod("Read")!;
                var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]));
                Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
                foreach (var pattern in patterns)
                {
                    var bits = pattern;
                    var value = Unsafe.As<ulong, DateTime>(ref bits);
                    var instance = RuntimeHelpers.GetUninitializedObject(holder);
                    holder.GetField("Value")!.SetValue(instance, value);
                    var seed = Enumerable.Range(0, 32).Select(index => (byte)(index * 29 + 13)).ToArray();
                    BitConverter.GetBytes(pattern).CopyTo(seed, 16); Marshal.Copy(seed, 0, memory, seed.Length);
                    var actual = (DateTime)run.Invoke(null, [instance])!;
                    Assert.That(Unsafe.As<DateTime, ulong>(ref actual), Is.EqualTo(native(memory)));
                    var after = new byte[32]; Marshal.Copy(memory, after, 0, after.Length);
                    Assert.That(after, Is.EqualTo(seed));
                    var unchanged = (DateTime)holder.GetField("Value")!.GetValue(instance)!;
                    Assert.That(Unsafe.As<DateTime, ulong>(ref unchanged), Is.EqualTo(pattern));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [Test]
    public void StaticReadonlyValueReadUsesAValueWithoutExposingItsAddress()
    {
        RequireNative();
        var fixture = Fixture(false);
        var maximum = fixture.ValueType.Fields.Single(field => field.Name == "MaxValue");
        var access = NativeScalarFieldAccessAnalysisContext.Create(maximum, new MemoryOperand { WidthBits = 64 });
        fixture.Context.ParameterLocals = []; fixture.Context.Locals = [fixture.Result]; fixture.Context.Parameters.Clear();
        fixture.Context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, fixture.Result,
            new FieldReference(access, fixture.Receiver, access.Offset)), new Instruction(1, OpCode.Return, fixture.Result)]);
        fixture.Method.Signature = MethodSignature.CreateStatic(fixture.ValueType.ToTypeSignature());
        IlGenerator.GenerateIlDirect(fixture.Context, fixture.Method);
        Assert.That(fixture.Method.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode.Code == CilCode.Ldsfld), Is.True);
        Assert.That(fixture.Method.CilMethodBody.Instructions.Any(instruction => instruction.OpCode.Code == CilCode.Ldsflda), Is.False);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var value = DateTime.MaxValue; var bits = Unsafe.As<DateTime, ulong>(ref value);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488B0501000000C3").Concat(BitConverter.GetBytes(bits)).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        foreach (var binary in new[] { image, Recompile(image) })
        {
            var actual = (DateTime)System.Reflection.Assembly.Load(binary).GetType("Tests.Holder")!.GetMethod("Read")!.Invoke(null, null)!;
            Assert.That(Unsafe.As<DateTime, ulong>(ref actual), Is.EqualTo(native(0)));
        }
    }

    [TestCase(false, 64)]
    [TestCase(true, 64)]
    [TestCase(true, 32)]
    public void NumericConsumerStillReadsTheOriginalNativeBits(bool readonlyField, int width)
    {
        RequireNative();
        var fixture = Fixture(readonlyField);
        fixture.Result.Type = app.SystemTypes.SystemUInt64Type;
        fixture.Context.ReturnType = app.SystemTypes.SystemUInt64Type;
        var access = NativeScalarFieldAccessAnalysisContext.Create(fixture.Field, new MemoryOperand { WidthBits = width });
        fixture.Context.ControlFlowGraph!.Instructions[0].SetOperand(1, new FieldReference(access, fixture.Receiver, access.Offset));
        fixture.Method.Signature = MethodSignature.CreateStatic(app.SystemTypes.SystemUInt64Type.ToTypeSignature(), [fixture.Receiver.Type!.ToTypeSignature()]);
        IlGenerator.GenerateIlDirect(fixture.Context, fixture.Method);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(width == 64 ? "488B4110C3" : "8B4110C3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        var memory = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var binary in new[] { image, Recompile(image, false) })
            {
                var holder = System.Reflection.Assembly.Load(binary).GetType("Tests.Holder")!;
                var run = holder.GetMethod("Read")!;
                foreach (var pattern in new ulong[] { 0, ulong.MaxValue, 0x8000000000000000, 0xc000000000000000, 0x89abcdef01234567 })
                {
                    var bits = pattern; var value = Unsafe.As<ulong, DateTime>(ref bits);
                    var instance = RuntimeHelpers.GetUninitializedObject(holder); holder.GetField("Value")!.SetValue(instance, value);
                    Marshal.WriteInt64(memory, 16, unchecked((long)pattern));
                    Assert.That(run.Invoke(null, [instance]), Is.EqualTo(native(memory)));
                    Assert.That(Marshal.ReadInt64(memory, 16), Is.EqualTo(unchecked((long)pattern)));
                }
                var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]));
                Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase(32, 0, false)]
    [TestCase(32, 4, false)]
    [TestCase(64, 0, true)]
    public void IncompleteOrContradictoryNativeReadsCannotBecomeAWholeValue(int width, int offset, bool clearUpper32)
    {
        var fixture = Fixture(false);
        var access = NativeScalarFieldAccessAnalysisContext.Create(fixture.Field, new MemoryOperand { WidthBits = width, ClearUpper32 = clearUpper32 }, offset);
        fixture.Context.ControlFlowGraph!.Instructions[0].SetOperand(1, new FieldReference(access, fixture.Receiver, access.Offset));
        Assert.That(() => IlGenerator.GenerateIlDirect(fixture.Context, fixture.Method), Throws.TypeOf<DecompilerException>()
            .With.Message.Contains("complete managed value"));
    }

    private sealed record Input(AssemblyDefinition Assembly, InjectedMethodAnalysisContext Context, MethodDefinition Method,
        TypeAnalysisContext ValueType, FieldAnalysisContext Field, LocalVariable Receiver, LocalVariable Result);

    private Input Fixture(bool readonlyField)
    {
        var valueType = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DateTime")!;
        var assembly = new AssemblyDefinition("ScalarValueField" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ScalarValueField.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Holder", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var definition = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(definition);
        owner.PutExtraData("AsmResolverType", definition);
        var field = new InjectedFieldAnalysisContext("Value", valueType, FieldAttributes.Public | (readonlyField ? FieldAttributes.InitOnly : 0), owner, 16);
        owner.Fields.Add(field);
        var emitted = new FieldDefinition("Value", A.FieldAttributes.Public | (readonlyField ? A.FieldAttributes.InitOnly : 0), valueType.ToTypeSignature());
        definition.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        var receiver = new LocalVariable("holder", new Register(null, "holder"), owner) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "result"), valueType);
        var access = NativeScalarFieldAccessAnalysisContext.Create(field, new MemoryOperand { WidthBits = 64 });
        var context = new InjectedMethodAnalysisContext(owner, "Read", valueType, MethodAttributes.Public | MethodAttributes.Static, [owner])
        { Locals = [receiver, result], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph(
            [new Instruction(0, OpCode.Move, result, new FieldReference(access, receiver, 16)), new Instruction(1, OpCode.Return, result)]) };
        var method = new MethodDefinition("Read", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(valueType.ToTypeSignature(), [owner.ToTypeSignature()])); definition.Methods.Add(method);
        return new(assembly, context, method, valueType, field, receiver, result);
    }

    private static byte[] Recompile(byte[] binary, bool typedRead = true)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ScalarValueField.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("ScalarValueField.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        if (typedRead) Assert.That(source, Does.Not.Contain("Unsafe.As"));
        Assert.That(source, Does.Not.Contain("ref DateTime.MaxValue"));
        var compilation = CSharpCompilation.Create("ScalarValueFieldSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeRead(nint value);
}
