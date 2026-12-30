using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class KnownNullScalarStoreTests
{
    [TestCase("test")]
    [TestCase("copy")]
    [TestCase("compare")]
    [TestCase("inverted")]
    public unsafe void GuardedReferenceBytesMatchNativeCilAndUnchangedCSharp(string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static,
            [app.SystemTypes.SystemObjectType, new ByRefTypeAnalysisContext(app.SystemTypes.SystemBooleanType), app.SystemTypes.SystemInt64Type]);
        var program = Convert.FromHexString(kind switch
        {
            "copy" => "4889c84885c075088802b807000000c3c60201b813000000c3",
            "compare" => "4883f9007508880ab807000000c3c60201b813000000c3",
            "inverted" => "4885c97409c60201b813000000c3880ab807000000c3",
            _ => "4885c97508880ab807000000c3c60201b813000000c3",
        });
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(program)); var body = new List<Native.Instruction>();
        while (decoder.IP < (ulong)program.Length) body.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, body));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context); StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
        var assembly = new AssemblyDefinition("NullBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("NullBits.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
                [module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Boolean.MakeByReferenceType(), module.CorLibTypeFactory.Int64])); calls.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeWrite>(cpu.Address);
        byte* expected = stackalloc byte[16]; byte* actual = stackalloc byte[16];
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var run = Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate<ManagedWrite>();
            foreach (var value in new object?[] { null, new object(), "value" })
            foreach (var seed in new byte[] { 0, 1, 0x80, 0xff })
            {
                for (var i = 0; i < 16; i++) expected[i] = actual[i] = 0xa5;
                expected[7] = actual[7] = seed;
                var result = native(value == null ? IntPtr.Zero : (IntPtr)0x12345678, expected + 7, 0);
                Assert.That(run(value, ref *(bool*)(actual + 7), 0), Is.EqualTo(result));
                for (var i = 0; i < 16; i++) Assert.That(actual[i], Is.EqualTo(expected[i]), "byte " + i);
            }
        }
    }

    [TestCase("copy")]
    [TestCase("cast")]
    [TestCase("predicate copy")]
    [TestCase("predicate equal zero")]
    [TestCase("predicate not equal one")]
    [TestCase("uniform merge")]
    [TestCase("loop preserved")]
    [TestCase("zero assignment")]
    public void NullFactsFollowTheCurrentValueAcrossCopiesAndEveryIncomingEdge(string kind)
    {
        var fixture = new Fixture(kind);
        Assert.That(NonNullReceiverProof.ProveNull(fixture.Context, fixture.Store, fixture.Value), Is.True);
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Method.DeclaringModule!.Assembly!);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var run = Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var source in new object?[] { null, new object() })
            foreach (var seed in new[] { false, true })
            foreach (var choose in kind == "loop preserved" ? new[] { false } : new[] { false, true })
            {
                object?[] arguments = [source, seed, choose]; run.Invoke(null, arguments);
                Assert.That(arguments[1], Is.EqualTo(source == null || kind == "zero assignment" ? false : seed));
            }
        }
    }

    [TestCase("unchecked")]
    [TestCase("non-null")]
    [TestCase("stale")]
    [TestCase("escaped")]
    [TestCase("mixed merge")]
    [TestCase("loop overwritten")]
    [TestCase("loop unchecked entry")]
    [TestCase("unseeded cycle")]
    [TestCase("narrow test")]
    [TestCase("different operands")]
    [TestCase("null check")]
    public void AnUnprovenReferenceCannotBecomeScalarBits(string kind)
    {
        var fixture = new Fixture(kind);
        Assert.That(NonNullReceiverProof.ProveNull(fixture.Context, fixture.Store, fixture.Value), Is.False);
        var message = kind == "narrow test" ? "integer address flags" : kind == "different operands" ? "bitwise test of managed references" : "native scalar field bit store";
        Assert.That(() => IlGenerator.GenerateIl(fixture.Context, fixture.Method),
            Throws.TypeOf<DecompilerException>().With.Message.Contains(message));
    }

    private sealed class Fixture
    {
        internal readonly MethodAnalysisContext Context;
        internal readonly MethodDefinition Method;
        internal readonly LocalVariable Value;
        internal readonly Instruction Store;

        internal Fixture(string kind)
        {
            var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemBooleanType);
            Context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.Static,
                [app.SystemTypes.SystemObjectType, reference, app.SystemTypes.SystemBooleanType]);
            var source = new LocalVariable("source", new Register(null, "rcx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
            var target = new LocalVariable("target", new Register(null, "rdx"), reference) { ParameterIndex = 1 };
            var choose = new LocalVariable("choose", new Register(null, "r8"), app.SystemTypes.SystemBooleanType) { ParameterIndex = 2 };
            Value = new LocalVariable("value", new Register(null, "rax"), app.SystemTypes.SystemObjectType);
            var condition = new LocalVariable("null", new Register(null, "ZF"), app.SystemTypes.SystemBooleanType);
            Store = new Instruction(10, OpCode.Move, new MemoryOperand(target) { WidthBits = 8 }, Value);
            var done = new Instruction(20, OpCode.Return);
            var body = new List<Instruction>();
            if (kind is "unchecked" or "loop unchecked entry" or "unseeded cycle") body.Add(new Instruction(0, OpCode.Move, Value, source));
            else if (kind == "zero assignment") body.Add(new Instruction(0, OpCode.Move, Value, new Immediate(0)));
            else
            {
                body.Add(new Instruction(0, OpCode.IntegerTestFlag, condition, source, kind == "different operands" ? Value : source,
                    new Immediate(kind == "narrow test" ? 8 : 64), new Immediate((int)IntegerFlag.Zero)));
                if (kind == "predicate copy")
                {
                    var copy = new LocalVariable("copy", new Register(null, "saved"), app.SystemTypes.SystemBooleanType);
                    body.Add(new Instruction(1, OpCode.Move, copy, condition));
                    body.Add(new Instruction(2, OpCode.Not, condition, copy));
                    body.Add(new Instruction(3, OpCode.ConditionalJump, done, condition));
                }
                else
                {
                    if (kind == "stale") body.Add(new Instruction(1, OpCode.Move, source, new StringLiteral("reassigned")));
                    if (kind.StartsWith("predicate ", StringComparison.Ordinal))
                        body.Add(new Instruction(2, kind == "predicate equal zero" ? OpCode.CheckEqual : OpCode.CheckNotEqual,
                            condition, condition, new Immediate(kind == "predicate equal zero" ? 0 : 1)));
                    else if (kind != "non-null") body.Add(new Instruction(2, OpCode.Not, condition, condition));
                    body.Add(new Instruction(3, OpCode.ConditionalJump, done, condition));
                }
                if (kind == "cast") body.Add(new Instruction(4, OpCode.CastClass, Value, app.SystemTypes.SystemObjectType, source));
                else body.Add(new Instruction(4, OpCode.Move, Value, source));
            }
            if (kind == "escaped") body.Add(new Instruction(5, OpCode.Move,
                new LocalVariable("address", new Register(null, "address"), new ByRefTypeAnalysisContext(app.SystemTypes.SystemObjectType)), new AddressOf(Value)));
            if (kind == "null check") body.Add(new Instruction(5, OpCode.NullCheck, Value));
            if (kind is "uniform merge" or "mixed merge")
            {
                var other = new Instruction(8, OpCode.Move, Value, kind == "uniform merge" ? new Immediate(0) : new StringLiteral("mixed"));
                body.Add(new Instruction(6, OpCode.ConditionalJump, other, choose));
                body.Add(new Instruction(7, OpCode.Jump, Store)); body.Add(other);
            }
            body.Add(Store);
            if (kind.StartsWith("loop", StringComparison.Ordinal) || kind == "unseeded cycle")
            {
                if (kind == "loop overwritten") body.Add(new Instruction(11, OpCode.Move, Value, new StringLiteral("overwritten")));
                if (kind == "unseeded cycle") body.Add(new Instruction(11, OpCode.Move, Value, Value));
                body.Add(new Instruction(12, OpCode.ConditionalJump, Store, choose));
            }
            body.Add(done); Context.ControlFlowGraph = new ISILControlFlowGraph(body);
            var assembly = new AssemblyDefinition("NullProof" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("NullProof.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
            var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
            Method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                    [module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Boolean.MakeByReferenceType(), module.CorLibTypeFactory.Boolean])); calls.Methods.Add(Method);
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private unsafe delegate long NativeWrite(IntPtr value, byte* output, long unused);
    private delegate long ManagedWrite(object? value, ref bool output, long unused);
}
