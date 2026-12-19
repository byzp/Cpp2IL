using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Utils;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86RegisterInputTests
{
    [TestCase("c3", true)]
    [TestCase("48 89 d0 c3", false)]
    [TestCase("31 d2 48 89 d0 c3", true)]
    [TestCase("48 31 d2 48 89 d0 c3", true)]
    [TestCase("48 29 d2 48 89 d0 c3", true)]
    [TestCase("89 ca 48 89 d0 c3", true)]
    [TestCase("b2 00 48 89 d0 c3", false)]
    [TestCase("66 ba 00 00 48 89 d0 c3", false)]
    [TestCase("48 8d 14 11 c3", false)]
    [TestCase("48 0f 44 d0 48 89 d0 c3", false)]
    [TestCase("48 8b 02 c3", false)]
    [TestCase("48 89 10 c3", false)]
    [TestCase("52 5a c3", false)]
    [TestCase("74 03 31 d2 c3 48 89 d0 c3", false)]
    [TestCase("74 03 31 d2 c3 89 ca c3", true)]
    [TestCase("ff d0 c3", false)]
    [TestCase("ff e0", false)]
    [TestCase("e8 fb 0f 00 00 c3", false)]
    [TestCase("31 d2 ff d0 c3", true)]
    [TestCase("cc", false)]
    [TestCase("0f 0b", false)]
    [TestCase("64 48 8b 00 c3", true)]
    [TestCase("64 48 8b 02 c3", false)]
    public void OnlyReadsBeforeAnIndependentFullWriteKeepTheIncomingRegister(string program, bool expected)
    {
        var proof = Inputs(Decode(Hex(program), 0x1000));
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(expected));
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(expected), "cached proof must agree");
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.XMM0), Is.False, "an unwritten floating return register must remain");
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void ACallCanPreserveTheIncomingRegisterAfterItsCalleeIgnoresIt(bool readAfterCall, bool ignored)
    {
        var caller = Decode(Hex("e8 fb 0f 00 00 " + (readAfterCall ? "48 89 d0 " : "") + "c3"), 0x1000);
        var callee = Decode(Hex("c3"), 0x2000);
        Assert.That(Inputs(caller.Concat(callee)).DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(ignored));
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void OnlyAnIndependentWriteOnEveryReturningPathKillsTheOldCallerRegister(bool preservedPath, bool ignored)
    {
        var callerBytes = Hex("e8 0b 00 00 00 48 89 d0 c3");
        var calleeBytes = Hex(preservedPath ? "85 c9 74 03 31 d2 c3 c3" : "31 d2 c3");
        var program = callerBytes.Concat(Enumerable.Repeat((byte)0x90, 16 - callerBytes.Length)).Concat(calleeBytes).ToArray();
        var proof = Inputs(Decode(program, 0x1000));
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(ignored));
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(ignored), "cached dependency summaries agree");
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<IncomingRegisterCall>(cpu.Address);
        foreach (var incoming in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
        {
            Assert.That(native(1, incoming, 0), Is.Zero);
            Assert.That(native(0, incoming, 0), Is.EqualTo(preservedPath ? incoming : 0));
        }
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void AZeroArgumentImportStillCanPreserveAnObservedIncomingRegister(bool readAfterCall, bool ignored)
    {
        var caller = Decode(Hex("ff 15 00 00 00 00 " + (readAfterCall ? "48 89 d0 " : "") + "c3"), 0x1000);
        var map = caller.ToDictionary(instruction => instruction.IP);
        Native.Instruction? Read(ulong address) => map.TryGetValue(address, out var instruction) ? instruction : null;
        Assert.That(new X86RegisterInputs(Read).DoesNotRead(0x1000, Native.Register.RDX), Is.False);
        var proof = new X86RegisterInputs(Read, importedCallDoesNotRead: (instruction, register) => instruction.IP == 0x1000);
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(ignored));
        Assert.That(caller[0].Mnemonic, Is.EqualTo(Native.Mnemonic.Call));
    }

    [TestCase(false, false)]
    [TestCase(true, true)]
    public void ImportedTailCallsRequireTheCalleeToHaveKilledItsInputBeforeReturning(bool written, bool ignored)
    {
        var caller = Decode(Hex("e8 fb 0f 00 00 48 89 d0 c3"), 0x1000);
        var callee = Decode(Hex((written ? "31 d2 " : "") + "ff 25 00 00 00 00"), 0x2000);
        var map = caller.Concat(callee).ToDictionary(instruction => instruction.IP);
        Native.Instruction? Read(ulong address) => map.TryGetValue(address, out var instruction) ? instruction : null;
        var proof = new X86RegisterInputs(Read, importedCallDoesNotRead: (instruction, register) => instruction.IP == callee[^1].IP);
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(ignored));
    }

    [Test]
    public void CyclesAndAnExhaustedBudgetCannotInventOrPoisonTheProof()
    {
        var caller = Decode(Hex("e8 fb 0f 00 00 c3"), 0x1000);
        var callee = Decode(Hex("31 d2 c3"), 0x2000);
        var map = caller.Concat(callee).ToDictionary(instruction => instruction.IP);
        var proof = new X86RegisterInputs(address => map.TryGetValue(address, out var instruction) ? instruction : null, 1);
        Assert.That(proof.DoesNotRead(0x1000, Native.Register.RDX), Is.False);
        Assert.That(proof.DoesNotRead(0x2000, Native.Register.RDX), Is.True);
        Assert.That(Inputs(Decode(Hex("e8 fb ff ff ff c3"), 0x1000)).DoesNotRead(0x1000, Native.Register.RDX), Is.True,
            "a fully checked recursive graph can ignore a register without proving termination or clobbering");
        Assert.That(proof.DoesNotRead(0x3000, Native.Register.RDX), Is.False);
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void OnlyProvenNonReturningCallsCutOffTheirTrapPadding(bool observed, bool ignored)
    {
        var caller = Decode(Hex("e8 fb 0f 00 00 cc"), 0x1000);
        var callee = Decode(Hex((observed ? "48 89 d0 " : "") + "31 d2 cc"), 0x2000);
        var map = caller.Concat(callee).ToDictionary(instruction => instruction.IP);
        Native.Instruction? Read(ulong address) => map.TryGetValue(address, out var instruction) ? instruction : null;
        Assert.That(new X86RegisterInputs(Read).DoesNotRead(0x1000, Native.Register.RDX), Is.False);
        Assert.That(new X86RegisterInputs(Read, nonReturning: address => address == 0x2000)
            .DoesNotRead(0x1000, Native.Register.RDX), Is.EqualTo(ignored));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void RawRegisterIdentitiesSurviveSsaValuesAndRepeatedArgumentTrimming(bool voidCall)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var call = RawCall(app, voidCall);
        var arguments = call.Operands.Skip(voidCall ? 1 : 2).ToArray();
        // Constant propagation can erase the original register name entirely.
        call.SetOperand((voidCall ? 1 : 2) + 1, new Immediate(0x12345678));
        var context = Context(app, call);
        var inputs = Inputs(Decode(Hex("48 c7 01 07 00 00 00 31 d2 45 31 c0 45 31 c9 c3"), 0x1000));
        CallArgumentTrimmer.Run(context, inputs);
        Assert.That(call.NativeArgumentRegisters, Is.EqualTo(new[] { "rcx", "xmm0" }));
        Assert.That(call.Operands.Skip(voidCall ? 1 : 2), Is.EqualTo(new[] { arguments[0], arguments[4] }));
        var before = call.Operands.ToArray();
        CallArgumentTrimmer.Run(context, inputs);
        Assert.That(call.Operands, Is.EqualTo(before));
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Contain(call));
    }

    [Test]
    public void AnUnresolvedManagedSignatureAndUnmarkedOrMalformedLayoutsStayIntact()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var inputs = Inputs(Decode(Hex("c3"), 0x1000));
        foreach (var kind in new[] { "managed", "unmarked", "malformed" })
        {
            var call = RawCall(app, false);
            if (kind == "managed") app.MethodsByAddress[0x1000] = [new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,
                "Later", app.SystemTypes.SystemVoidType, System.Reflection.MethodAttributes.Static, [])];
            if (kind == "unmarked") call.NativeArgumentRegisters = null;
            if (kind == "malformed") call.RemoveOperandAt(call.Operands.Count - 1);
            var before = call.Operands.ToArray();
            CallArgumentTrimmer.Run(Context(app, call), inputs);
            Assert.That(call.Operands, Is.EqualTo(before), kind);
            app.MethodsByAddress.Remove(0x1000);
        }
    }

    [Test]
    public void NamedRuntimeCallsKeepTheirActualArgumentAndOriginalTarget()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var key = app.GetOrCreateKeyFunctionAddresses().Pairs.First(pair => !app.MethodsByAddress.ContainsKey(pair.Value));
        var call = RawCall(app, false);
        var target = new StringLiteral(key.Key); call.SetOperand(0, target);
        var actual = call.Operands[2];
        var proof = Inputs(Decode(Hex("48 8b 01 31 d2 45 31 c0 45 31 c9 c3"), key.Value));
        CallArgumentTrimmer.Run(Context(app, call), proof);
        Assert.That(call.Operands[0], Is.EqualTo(target));
        Assert.That(call.Operands[2], Is.SameAs(actual));
        Assert.That(call.NativeArgumentRegisters, Is.EqualTo(new[] { "rcx", "xmm0" }));
    }

    [Test]
    public void NativeCallKeepsItsReturnAndReferenceWriteAfterDiscardingUnusedRegisters()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            Assert.Ignore("Requires the x64 native-code harness");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var byref = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [byref]);
        var callerBytes = Hex("48 83 ec 28 e8 37 00 00 00 48 83 c4 28 c3");
        var calleeBytes = Hex("48 83 01 07 48 8b 01 c3");
        var callee = Decode(calleeBytes, 64);
        var inputs = Inputs(callee);
        var assembly = new AssemblyDefinition("NativeInputs" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("NativeInputs.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Calls", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        MethodDefinition Definition(string name)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Int64.MakeByReferenceType()]));
            type.Methods.Add(method);
            return method;
        }
        var targetDefinition = Definition("Target"); target.PutExtraData("AsmResolverMethod", targetDefinition);
        Lift(target, callee); IlGenerator.GenerateIl(target, targetDefinition);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [byref]);
        Lift(caller, Decode(callerBytes, 0));
        var call = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
        CallArgumentTrimmer.Run(caller, inputs);
        Assert.That(call.NativeArgumentRegisters, Is.EqualTo(new[] { "rcx", "xmm0" }));
        Assert.That(caller.ControlFlowGraph.Instructions, Does.Contain(call));
        // The actual signature is supplied only after the native non-use proof.
        call.SetOperand(0, target); CallArgumentTrimmer.Run(caller);
        DeadCodeEliminator.Run(caller);
        IlGenerator.GenerateIl(caller, Definition("Run"));
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        var operations = new[] { binary, rebuilt }.Select(bytes => (Operation)System.Reflection.Assembly.Load(bytes)
            .GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Operation))).ToArray();
        using var nativeCode = new X86PointerMemoryTests.NativeProgram(callerBytes
            .Concat(Enumerable.Repeat((byte)0x90, 64 - callerBytes.Length)).Concat(calleeBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(nativeCode.Address);
        foreach (var initial in new[] { 0L, 1, -1, long.MinValue, long.MaxValue })
        foreach (var operation in operations)
        {
            var expected = initial; var actual = initial;
            Assert.That(operation(ref actual), Is.EqualTo(native(ref expected)));
            Assert.That(actual, Is.EqualTo(expected));
            Assert.That(actual, Is.EqualTo(unchecked(initial + 7)), "the original native call still writes once");
        }
    }

    private static Instruction RawCall(ApplicationAnalysisContext app, bool voidCall)
    {
        var call = voidCall ? new Instruction(0, OpCode.CallVoid, new Immediate(0x1000))
            : new Instruction(0, OpCode.Call, new Immediate(0x1000), new LocalVariable("result", new Register(null, "rax")));
        new X64CallingConventionResolver().AddUnmanagedArguments(call, app, 0x1000);
        return call;
    }

    [Test]
    public void NativeSimdArgumentKeepsItsReferenceWriteAndFloatPayloadAfterTrimming()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            Assert.Ignore("Requires the x64 native-code harness");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var byref = new ByRefTypeAnalysisContext(app.SystemTypes.SystemDoubleType);
        var parameters = new[] { byref, app.SystemTypes.SystemDoubleType };
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, parameters);
        var callerBytes = Hex("48 83 ec 28 e8 37 00 00 00 48 83 c4 28 c3");
        var calleeBytes = Hex("f2 0f 11 09 b8 2a 00 00 00 0f 57 c0 c3");
        var callee = Decode(calleeBytes, 64);
        var assembly = new AssemblyDefinition("NativeSimdInputs" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("NativeSimdInputs.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Calls", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        MethodDefinition Definition(string name)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
                    [module.CorLibTypeFactory.Double.MakeByReferenceType(), module.CorLibTypeFactory.Double]));
            type.Methods.Add(method);
            return method;
        }
        var targetDefinition = Definition("Target"); target.PutExtraData("AsmResolverMethod", targetDefinition);
        Lift(target, callee); IlGenerator.GenerateIl(target, targetDefinition);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, parameters);
        Lift(caller, Decode(callerBytes, 0));
        var call = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
        var targetOperand = call.Operands[0];
        CallArgumentTrimmer.Run(caller, Inputs(callee));
        Assert.That(call.Operands[0], Is.SameAs(targetOperand));
        Assert.That(call.NativeArgumentRegisters, Is.EqualTo(new[] { "rcx", "xmm1" }));
        Assert.That(caller.ControlFlowGraph.Instructions, Does.Contain(call));
        // Only the two actual native inputs remain. Supplying this validation
        // target exercises the same original write and return in managed code.
        call.SetOperand(0, target); CallArgumentTrimmer.Run(caller); DeadCodeEliminator.Run(caller);
        IlGenerator.GenerateIl(caller, Definition("Run"));
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        var operations = new[] { binary, rebuilt }.Select(bytes => (DoubleWrite)System.Reflection.Assembly.Load(bytes)
            .GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(DoubleWrite))).ToArray();
        // SysV passes the double in XMM0. The original Windows body consumes
        // XMM1 because its receiver pointer occupies the first argument slot.
        var adapter = Hex("48 83 ec 28 48 89 f9 0f 28 c8 e8 00 00 00 00 48 83 c4 28 c3");
        BitConverter.GetBytes(-143).CopyTo(adapter, 11);
        using var nativeCode = new X86PointerMemoryTests.NativeProgram(callerBytes
            .Concat(Enumerable.Repeat((byte)0x90, 64 - callerBytes.Length)).Concat(calleeBytes)
            .Concat(Enumerable.Repeat((byte)0x90, 64 - calleeBytes.Length)).Concat(adapter).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<DoubleWrite>(nativeCode.CodeAddress + 128);
        foreach (var bits in new[] { 0L, long.MinValue, -1, 0x7ff8000000000042, 0x7ff0000000000000, 0x0123456789abcdef })
        foreach (var operation in operations)
        {
            var value = BitConverter.Int64BitsToDouble(bits);
            var expected = 123.0; var actual = 123.0;
            Assert.That(operation(ref actual, value), Is.EqualTo(native(ref expected, value)));
            Assert.That(BitConverter.DoubleToInt64Bits(actual), Is.EqualTo(BitConverter.DoubleToInt64Bits(expected)));
            Assert.That(BitConverter.DoubleToInt64Bits(actual), Is.EqualTo(bits));
        }
    }

    private static MethodAnalysisContext Context(ApplicationAnalysisContext app, Instruction call) =>
        new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]) };

    private static void Lift(MethodAnalysisContext context, IReadOnlyList<Native.Instruction> body)
    {
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, body));
        context.ParameterOperands = new X64CallingConventionResolver().ResolveForManagedAtEntry(context).ToList();
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
    }

    private static X86RegisterInputs Inputs(IEnumerable<Native.Instruction> body)
    {
        var map = body.ToDictionary(instruction => instruction.IP);
        return new X86RegisterInputs(address => map.TryGetValue(address, out var instruction) ? instruction : null);
    }
    private static Native.Instruction[] Decode(byte[] bytes, ulong address)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<Native.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result.ToArray();
    }
    private static byte[] Hex(string value) => value.Split(' ').Select(item => Convert.ToByte(item, 16)).ToArray();
    private delegate long Operation(ref long value);
    private delegate long DoubleWrite(ref double location, double value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long IncomingRegisterCall(long condition, long incoming, long unused);
}
