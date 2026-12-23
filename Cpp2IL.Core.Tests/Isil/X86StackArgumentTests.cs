using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Utils.AsmResolver;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86StackArgumentTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(5, false)]
    [TestCase(5, true)]
    [TestCase(6, false)]
    [TestCase(6, true)]
    [TestCase(7, false)]
    [TestCase(7, true)]
    [TestCase(4, false, true)]
    [TestCase(4, true, true)]
    public void EntryStackArgumentsRetainTheirValuesAcrossSavedFrames(int count, bool saved, bool instance = false)
    {
        RequireNative();
        var slots = count + (instance ? 1 : 0);
        var offset = 0x28 + (slots - 5) * 8 + (saved ? 0x28 : 0);
        var body = Hex((saved ? "53 48 83 ec 20 " : "") + $"48 8b 44 24 {offset:X2} "
            + (saved ? "48 83 c4 20 5b " : "") + "c3");
        var fixture = new Fixture(app);
        var parameters = Enumerable.Repeat(app.SystemTypes.SystemInt64Type, count).ToArray();
        var context = fixture.Context("Run", app.SystemTypes.SystemInt64Type, parameters, instance);
        Lift(context, body, 0); AssertBinding(context, count - 1);
        IlGenerator.GenerateIl(context, fixture.Definition("Run", module => module.CorLibTypeFactory.Int64,
            module => Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Int64, count).ToArray(), instance));
        AssertClean(context);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Bridge(slots).Concat(Pad(Bridge(slots).Length)).Concat(body).ToArray());
        foreach (var assembly in fixture.Compile())
        foreach (var value in Values)
        {
            var arguments = Enumerable.Range(1, count).Select(index => (object)(long)(index * 17)).ToArray(); arguments[^1] = value;
            var nativeArguments = arguments.Cast<long>().ToArray();
            if (instance) nativeArguments = new[] { 123L }.Concat(nativeArguments).ToArray();
            var result = fixture.Invoke(assembly, "Run", arguments, instance);
            Assert.That(result, Is.EqualTo(NativeRun(cpu.CodeAddress, nativeArguments)));
            Assert.That(result, Is.EqualTo(value));
        }
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void OrdinaryAndTailCallsForwardTheActualStackSlot(bool tail, bool adjacent)
    {
        RequireNative();
        var fixture = new Fixture(app);
        var parameters = Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 5).ToArray();
        var callee = fixture.Context("Target", app.SystemTypes.SystemInt64Type, parameters);
        var calleeDefinition = fixture.Definition("Target", module => module.CorLibTypeFactory.Int64,
            module => Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Int64, 5).ToArray());
        callee.PutExtraData("AsmResolverMethod", calleeDefinition);
        var calleeBytes = Hex("48 8b 44 24 28 48 01 c8 c3");
        var callerBytes = tail ? Hex("48 8b 44 24 28 48 83 c0 07 48 89 44 24 28 e9 2d 00 00 00")
            : Hex("48 83 ec 38 48 8b 44 24 60 48 89 44 24 20 e8 2d 00 00 00 48 83 c4 38 c3");
        var calleeAddress = adjacent ? (ulong)callerBytes.Length : 64;
        var callNext = tail ? callerBytes.Length : callerBytes.Length - 5;
        BitConverter.GetBytes(checked((int)calleeAddress - callNext)).CopyTo(callerBytes, callNext - 4);
        Lift(callee, calleeBytes, calleeAddress); AssertBinding(callee, 4); IlGenerator.GenerateIl(callee, calleeDefinition);
        var caller = fixture.Context("Run", app.SystemTypes.SystemInt64Type, parameters);
        app.MethodsByAddress[calleeAddress] = [callee];
        try { Lift(caller, callerBytes, 0); }
        finally { app.MethodsByAddress.Remove(calleeAddress); }
        AssertBinding(caller, 4);
        CallArgumentTrimmer.Run(caller); DeadCodeEliminator.Run(caller);
        IlGenerator.GenerateIl(caller, fixture.Definition("Run", module => module.CorLibTypeFactory.Int64,
            module => Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Int64, 5).ToArray()));
        AssertClean(caller); AssertClean(callee);
        var combined = callerBytes.Concat(Enumerable.Repeat((byte)0xcc, checked((int)calleeAddress) - callerBytes.Length)).Concat(calleeBytes).ToArray();
        var bridge = Bridge(5);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bridge.Concat(Pad(bridge.Length)).Concat(combined).ToArray());
        foreach (var assembly in fixture.Compile())
        foreach (var first in Values)
        foreach (var last in Values)
        {
            var arguments = new[] { first, 17L, -31L, 103L, last };
            var actual = fixture.Invoke(assembly, "Run", arguments.Cast<object>().ToArray());
            Assert.That(actual, Is.EqualTo(NativeRun(cpu.CodeAddress, arguments)));
            Assert.That(actual, Is.EqualTo(unchecked(first + last + (tail ? 7 : 0))));
        }
    }

    [Test]
    public void FifthFloatingArgumentPreservesAllItsBits()
    {
        RequireNative();
        var fixture = new Fixture(app);
        var context = fixture.Context("Run", app.SystemTypes.SystemSingleType,
            Enumerable.Repeat(app.SystemTypes.SystemSingleType, 5).ToArray());
        var body = Hex("f3 0f 10 44 24 28 c3");
        Lift(context, body, 0); AssertBinding(context, 4);
        IlGenerator.GenerateIl(context, fixture.Definition("Run", module => module.CorLibTypeFactory.Single,
            module => Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Single, 5).ToArray()));
        AssertClean(context);
        var bridge = Hex("48 83 ec 38 f3 0f 11 64 24 20 e8 31 00 00 00 48 83 c4 38 c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(bridge.Concat(Pad(bridge.Length)).Concat(body).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<FloatOperation>(cpu.CodeAddress);
        foreach (var assembly in fixture.Compile())
        foreach (var bits in new[] { 0, int.MinValue, 1, 0x7f800000, unchecked((int)0xff800000), 0x7fc01234, 0x7f7fffff })
        {
            var value = BitConverter.Int32BitsToSingle(bits);
            var actual = (float)fixture.Invoke(assembly, "Run", [1f, 2f, 3f, 4f, value])!;
            Assert.That(BitConverter.SingleToInt32Bits(actual), Is.EqualTo(BitConverter.SingleToInt32Bits(native(1, 2, 3, 4, value))));
            Assert.That(BitConverter.SingleToInt32Bits(actual), Is.EqualTo(bits));
        }
    }

    [Test]
    public void FifthReferenceArgumentRetainsObjectIdentityAndGcRoots()
    {
        RequireNative();
        var fixture = new Fixture(app);
        var context = fixture.Context("Run", app.SystemTypes.SystemObjectType,
            Enumerable.Repeat(app.SystemTypes.SystemObjectType, 5).ToArray());
        var body = Hex("48 8b 44 24 28 c3");
        Lift(context, body, 0); AssertBinding(context, 4);
        IlGenerator.GenerateIl(context, fixture.Definition("Run", module => module.CorLibTypeFactory.Object,
            module => Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Object, 5).ToArray()));
        AssertClean(context);
        var bridge = Bridge(5);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bridge.Concat(Pad(bridge.Length)).Concat(body).ToArray());
        foreach (var assembly in fixture.Compile())
        foreach (var value in new object?[] { null, new object(), new string('x', 7) })
        {
            var actual = fixture.Invoke(assembly, "Run", [new object(), new object(), new object(), new object(), value]);
            GC.Collect(); GC.WaitForPendingFinalizers();
            Assert.That(actual, Is.SameAs(value));
            Assert.That(NativeRun(cpu.CodeAddress, [1, 2, 3, 4, value == null ? 0 : 5]), Is.EqualTo(value == null ? 0 : 5));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void StackMetadataUsesItsActualPointerWidthBeforeUnusedArgumentsAreTrimmed(bool initialized)
    {
        var fixture = new Fixture(app);
        var parameters = Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 4).ToArray();
        var target = fixture.Context("Target", app.SystemTypes.SystemVoidType, parameters);
        var caller = fixture.Context("Run", app.SystemTypes.SystemVoidType, parameters);
        var bytes = Hex("4883ec38" + (initialized ? "48894c2420" : "")
            + "894c2424e8000000004883c438c3");
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        var native = new List<Native.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var call = native.Single(instruction => instruction.Mnemonic == Native.Mnemonic.Call);
        app.MethodsByAddress[call.NearBranchTarget] = [target];
        try { Lift(caller, bytes, 0); }
        finally { app.MethodsByAddress.Remove(call.NearBranchTarget); }
        var lifted = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
        var metadata = lifted.Operands[^1];
        Assert.That(metadata, Is.TypeOf<MemoryOperand>(), "overlapping outgoing metadata must remain addressable byte storage");
        Assert.That(((MemoryOperand)metadata).WidthBits, Is.EqualTo(64));
        if (initialized) NativeScalarStackStorage.VerifyInitialized(caller);
        else Assert.That(() => NativeScalarStackStorage.VerifyInitialized(caller),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized byte"));
        CallArgumentTrimmer.Run(caller); DeadCodeEliminator.Run(caller);
        Assert.That(lifted.Operands, Has.Count.EqualTo(5), "the trailing metadata disappears after the known signature is resolved");
    }

    [Test]
    public void FifthBooleanArgumentIsBoundBeforeItsNativeByteExtraction()
    {
        RequireNative();
        var fixture = new Fixture(app);
        var context = fixture.Context("Run", app.SystemTypes.SystemBooleanType,
            [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type,
                app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemBooleanType]);
        var body = Hex("0f b6 44 24 28 c3");
        Lift(context, body, 0); AssertBinding(context, 4);
        IlGenerator.GenerateIl(context, fixture.Definition("Run", module => module.CorLibTypeFactory.Boolean,
            module => [module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64,
                module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Boolean]));
        AssertClean(context);
        var bridge = Bridge(5);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bridge.Concat(Pad(bridge.Length)).Concat(body).ToArray());
        foreach (var assembly in fixture.Compile())
        foreach (var value in new[] { false, true })
        {
            Assert.That(fixture.Invoke(assembly, "Run", [1L, 2L, 3L, 4L, value]), Is.EqualTo(value));
            Assert.That(NativeRun(cpu.CodeAddress, [1, 2, 3, 4, value ? 1 : 0]), Is.EqualTo(value ? 1 : 0));
        }
    }

    private static void AssertBinding(MethodAnalysisContext context, int index) =>
        Assert.That(context.ParameterLocals.Any(local => local.ParameterIndex == index), Is.True,
            "the native stack read must refer to the actual managed argument, not an initialized local");
    private static void AssertClean(MethodAnalysisContext context)
    {
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
    }
    private static void Lift(MethodAnalysisContext context, byte[] body, ulong address)
    {
        context.RawBytes = new BinarySlice(body);
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(body)); decoder.IP = address;
        var native = new List<Native.Instruction>();
        while (decoder.IP < address + (ulong)body.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        FloatLiteralRecovery.Run(context); DeadCodeEliminator.Run(context);
    }
    private sealed class Fixture
    {
        private readonly ApplicationAnalysisContext app;
        private readonly InjectedTypeAnalysisContext owner;
        private readonly AssemblyDefinition assembly;
        private readonly ModuleDefinition module;
        private readonly TypeDefinition type;
        public Fixture(ApplicationAnalysisContext app)
        {
            this.app = app;
            assembly = new AssemblyDefinition("StackArgs" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            module = new ModuleDefinition("StackArgs.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
            type = new TypeDefinition("Tests", "StackCalls", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
            owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "StackCalls", app.SystemTypes.SystemObjectType,
                System.Reflection.TypeAttributes.Public); owner.PutExtraData("AsmResolverType", type);
        }
        public MethodAnalysisContext Context(string name, TypeAnalysisContext result, TypeAnalysisContext[] parameters, bool instance = false) =>
            new InjectedMethodAnalysisContext(owner, name, result, System.Reflection.MethodAttributes.Public
                | (instance ? 0 : System.Reflection.MethodAttributes.Static), parameters);
        public MethodDefinition Definition(string name, Func<ModuleDefinition, TypeSignature> result,
            Func<ModuleDefinition, TypeSignature[]> parameters, bool instance = false)
        {
            if (instance)
            {
                var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
                    MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)); type.Methods.Add(ctor);
                ctor.CilMethodBody = new CilMethodBody();
                ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
                ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            }
            var definition = new MethodDefinition(name, MethodAttributes.Public | (instance ? 0 : MethodAttributes.Static),
                instance ? MethodSignature.CreateInstance(result(module), parameters(module)) : MethodSignature.CreateStatic(result(module), parameters(module)));
            type.Methods.Add(definition);
            return definition;
        }
        public System.Reflection.Assembly[] Compile()
        {
            var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
            return [System.Reflection.Assembly.Load(binary), System.Reflection.Assembly.Load(rebuilt)];
        }
        public object? Invoke(System.Reflection.Assembly loaded, string name, object?[] arguments, bool instance = false)
        {
            var declaring = loaded.GetType("Tests.StackCalls")!;
            return declaring.GetMethod(name)!.Invoke(instance ? Activator.CreateInstance(declaring) : null, arguments);
        }
    }
    private static byte[] Bridge(int count)
    {
        var size = count == 7 ? 0x48 : 0x38;
        var bytes = Hex($"48 83 ec {size:X2} " + (count == 7 ? "48 8b 44 24 50 48 89 44 24 30 " : "")
            + "4c 89 44 24 20 " + (count >= 6 ? "4c 89 4c 24 28 " : "")
            + "49 89 c9 49 89 d0 48 89 f2 48 89 f9 e8 00 00 00 00 " + $"48 83 c4 {size:X2} c3");
        var call = bytes.Length - 10;
        BitConverter.GetBytes(64 - call - 5).CopyTo(bytes, call + 1);
        return bytes;
    }
    private static long NativeRun(IntPtr entry, long[] arguments) => arguments.Length switch
    {
        5 => Marshal.GetDelegateForFunctionPointer<Operation5>(entry)(arguments[0], arguments[1], arguments[2], arguments[3], arguments[4]),
        6 => Marshal.GetDelegateForFunctionPointer<Operation6>(entry)(arguments[0], arguments[1], arguments[2], arguments[3], arguments[4], arguments[5]),
        _ => Marshal.GetDelegateForFunctionPointer<Operation7>(entry)(arguments[0], arguments[1], arguments[2], arguments[3], arguments[4], arguments[5], arguments[6]),
    };
    private static readonly long[] Values = [0, 1, -1, long.MinValue, long.MaxValue];
    private static IEnumerable<byte> Pad(int length) => Enumerable.Repeat((byte)0x90, 64 - length);
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNative()
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires the x64 SysV-to-Windows native argument bridge");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation5(long a, long b, long c, long d, long e);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation6(long a, long b, long c, long d, long e, long f);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation7(long a, long b, long c, long d, long e, long f, long g);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float FloatOperation(float a, float b, float c, float d, float e);
}
