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
using NativeInstruction = Iced.Intel.Instruction;

namespace Cpp2IL.Core.Tests.Isil;

public class X86StackCallBarrierTests
{
    private const Iced.Intel.RflagsBits Flags = Iced.Intel.RflagsBits.CF | Iced.Intel.RflagsBits.OF | Iced.Intel.RflagsBits.SF
        | Iced.Intel.RflagsBits.ZF | Iced.Intel.RflagsBits.PF | Iced.Intel.RflagsBits.AF;

    [TestCase("48 83 c1 01 c3", true)]
    [TestCase("48 85 c9 c3", true)]
    [TestCase("48 19 c0 c3", false)]
    [TestCase("0f 94 c0 c3", false)]
    [TestCase("48 85 c9 0f 94 c0 c3", true)]
    [TestCase("48 85 c9 9f c3", false)]
    [TestCase("74 04 48 83 c0 01 c3", false)]
    [TestCase("ff d0 c3", false)]
    [TestCase("ff e0", false)]
    [TestCase("cc", false)]
    [TestCase("0f 0b", false)]
    [TestCase("c3", true)]
    public void OnlyActualFlagIndependentCalleesPermitCrossingACall(string program, bool expected)
    {
        var body = Decode(Hex(program), 0x2000);
        var proof = Inputs(body);
        Assert.That(proof.DoesNotRead(0x2000, Flags), Is.EqualTo(expected));
        Assert.That(proof.DoesNotRead(0x2000, Flags), Is.EqualTo(expected), "cached results retain the same proof");
    }

    [Test]
    public void InstructionBudgetFailureDoesNotInventOrPoisonAProof()
    {
        var caller = Decode(Hex("e8 fb 0f 00 00 c3"), 0x1000);
        var callee = Decode(Hex("48 83 c0 01 c3"), 0x2000);
        var map = caller.Concat(callee).ToDictionary(instruction => instruction.IP);
        var proof = new X86FlagInputs(address => map.TryGetValue(address, out var instruction) ? instruction : null, 1);
        Assert.That(proof.DoesNotRead(0x1000, Flags), Is.False);
        Assert.That(proof.DoesNotRead(0x2000, Flags), Is.True);
        Assert.That(proof.DoesNotRead(0x3000, Flags), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ACallKeepsItsNativeReturnAndReferenceWriteAcrossTheRecoveredFence(bool registerZero)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var byref = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, byref]);
        app.MethodsByAddress[64] = [target];
        var callerBytes = Hex(registerZero ? "53 48 83 ec 20 33 db e8 34 00 00 00 f0 09 1c 24 48 83 c4 20 5b c3"
            : "48 83 ec 28 48 83 f9 01 f0 83 0c 24 00 e8 2e 00 00 00 48 83 c4 28 c3");
        // The callee can use the saved register internally; its normal return
        // restores the caller's proven zero without losing the original write.
        var calleeBytes = Hex(registerZero ? "53 48 83 ec 20 bb 77 00 00 00 48 83 c1 0d 48 ff 02 48 89 c8 48 83 c4 20 5b c3"
            : "48 83 c1 0d 48 ff 02 48 89 c8 c3");
        var caller = Decode(callerBytes, 0);
        var callee = Decode(calleeBytes, 64);
        var inputs = Inputs(callee);
        if (!registerZero) Assert.That(X86StackBarrierRecovery.Find(caller), Is.Empty, "the original flag analysis stops at the call");
        Assert.That(X86StackBarrierRecovery.FindWithCalls(caller, inputs), Has.Count.EqualTo(1));
        var assembly = new AssemblyDefinition("StackCall" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("StackCall.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        MethodDefinition Method(string name)
        {
            var definition = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Int64,
                    new ByReferenceTypeSignature(module.CorLibTypeFactory.Int64)]));
            owner.Methods.Add(definition);
            return definition;
        }
        var targetDefinition = Method("Target");
        target.PutExtraData("AsmResolverMethod", targetDefinition);
        Lift(target, callee, null); IlGenerator.GenerateIl(target, targetDefinition);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, byref]);
        Lift(context, caller, inputs);
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.MemoryBarrier), Is.EqualTo(1));
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.AtomicOr), Is.False);
        Assert.That(context.ControlFlowGraph.Instructions.Count(instruction => instruction.IsCall), Is.EqualTo(1));
        var runDefinition = Method("Run"); IlGenerator.GenerateIl(context, runDefinition);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        var runs = new[] { binary, rebuilt }.Select(image => (Operation)System.Reflection.Assembly.Load(image)
            .GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Operation))).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(callerBytes.Concat(Enumerable.Repeat((byte)0x90, 64 - callerBytes.Length)).Concat(calleeBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var value in new[] { 0L, 1, -1, long.MinValue, long.MaxValue })
        foreach (var count in new[] { 0L, 1, -1, long.MinValue, long.MaxValue })
        foreach (var run in runs)
        {
            var actualCount = count; var expectedCount = count;
            Assert.That(run(value, ref actualCount), Is.EqualTo(native(value, ref expectedCount)));
            Assert.That(actualCount, Is.EqualTo(expectedCount));
            Assert.That(actualCount, Is.EqualTo(unchecked(count + 1)), "the original call writes once");
        }
    }

    [Test]
    public void ARealCalleeReadingCarryPreventsRemovingTheOrFlags()
    {
        RequireNative();
        var caller = Hex("48 83 ec 28 48 83 f9 01 f0 83 0c 24 00 e8 2e 00 00 00 48 83 c4 28 c3");
        var callee = Hex("48 19 c0 c3");
        Assert.That(X86StackBarrierRecovery.FindWithCalls(Decode(caller, 0), Inputs(Decode(callee, 64))), Is.Empty);
        var withoutFlags = (byte[])caller.Clone();
        Hex("0f ae f0 90 90").CopyTo(withoutFlags, 8);
        using var original = new X86PointerMemoryTests.NativeProgram(caller.Concat(Enumerable.Repeat((byte)0x90, 64 - caller.Length)).Concat(callee).ToArray());
        using var modified = new X86PointerMemoryTests.NativeProgram(withoutFlags.Concat(Enumerable.Repeat((byte)0x90, 64 - caller.Length)).Concat(callee).ToArray());
        var first = Marshal.GetDelegateForFunctionPointer<SimpleOperation>(original.Address);
        var second = Marshal.GetDelegateForFunctionPointer<SimpleOperation>(modified.Address);
        Assert.That(first(0), Is.EqualTo(0));
        Assert.That(second(0), Is.EqualTo(-1), "a memory barrier alone cannot retain OR's carry result");
    }

    [Test]
    public void AFlagIndependentCalleeDoesNotMakeItsReturnFlagsDead()
    {
        RequireNative();
        var caller = Hex("48 83 ec 28 48 83 f9 01 f0 83 0c 24 00 e8 2e 00 00 00 0f 92 c0 0f b6 c0 48 83 c4 28 c3");
        var callee = Hex("c3");
        var inputs = Inputs(Decode(callee, 64));
        Assert.That(inputs.DoesNotRead(64, Flags), Is.True);
        Assert.That(X86StackBarrierRecovery.FindWithCalls(Decode(caller, 0), inputs), Is.Empty,
            "the caller reads carry after the unchanged callee returns");
        var withoutFlags = (byte[])caller.Clone(); Hex("0f ae f0 90 90").CopyTo(withoutFlags, 8);
        using var original = new X86PointerMemoryTests.NativeProgram(caller.Concat(Enumerable.Repeat((byte)0x90, 64 - caller.Length)).Concat(callee).ToArray());
        using var modified = new X86PointerMemoryTests.NativeProgram(withoutFlags.Concat(Enumerable.Repeat((byte)0x90, 64 - caller.Length)).Concat(callee).ToArray());
        var first = Marshal.GetDelegateForFunctionPointer<SimpleOperation>(original.Address);
        var second = Marshal.GetDelegateForFunctionPointer<SimpleOperation>(modified.Address);
        Assert.That(first(0), Is.EqualTo(0)); Assert.That(second(0), Is.EqualTo(1));
    }

    [TestCase("48 83 ec 28 48 83 c4 28 c3", true)]
    [TestCase("c3", false)]
    public void ADefinedEntryPrefixEndsTheOldFlagsBeforeALaterOpaqueReader(string calleeProgram, bool accepted)
    {
        RequireNative();
        var caller = Hex("48 83 ec 28 48 83 f9 01 f0 83 0c 24 00 e8 2e 00 00 00 e8 49 00 00 00 48 83 c4 28 c3");
        var callee = Hex(calleeProgram);
        var opaque = Hex("0f 92 c0 0f b6 c0 c3");
        var proof = Inputs(Decode(callee, 64).Concat(Decode(opaque, 96)));
        Assert.That(proof.OverwritesBeforeControlFlow(64, Flags), Is.EqualTo(accepted));
        Assert.That(proof.OverwritesBeforeControlFlow(64, Flags), Is.EqualTo(accepted));
        Assert.That(X86StackBarrierRecovery.FindWithCalls(Decode(caller, 0), proof).Count, Is.EqualTo(accepted ? 1 : 0));
        var changed = (byte[])caller.Clone(); Hex("0f ae f0 90 90").CopyTo(changed, 8);
        byte[] Image(byte[] body) => body.Concat(Enumerable.Repeat((byte)0x90, 64 - body.Length)).Concat(callee)
            .Concat(Enumerable.Repeat((byte)0x90, 96 - 64 - callee.Length)).Concat(opaque).ToArray();
        using var original = new X86PointerMemoryTests.NativeProgram(Image(caller));
        using var replacement = new X86PointerMemoryTests.NativeProgram(Image(changed));
        var first = Marshal.GetDelegateForFunctionPointer<SimpleOperation>(original.Address);
        var second = Marshal.GetDelegateForFunctionPointer<SimpleOperation>(replacement.Address);
        foreach (var value in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
            if (accepted) Assert.That(second(value), Is.EqualTo(first(value)));
        if (!accepted) { Assert.That(first(0), Is.EqualTo(0)); Assert.That(second(0), Is.EqualTo(1)); }
    }

    [TestCase("48 83 c1 01 c3", true)]
    [TestCase("48 85 c9 c3", false)]
    [TestCase("48 85 c9 9f c3", false)]
    [TestCase("48 19 c0 48 83 c1 01 c3", false)]
    [TestCase("74 04 48 83 c0 01 c3", false)]
    [TestCase("e8 fb 0f 00 00 c3", false)]
    [TestCase("c3", false)]
    public void UndefinedReadOrConditionalEntryFlagsCannotEndAnEarlierFlagLifetime(string program, bool expected)
        => Assert.That(Inputs(Decode(Hex(program), 0x2000)).OverwritesBeforeControlFlow(0x2000, Flags), Is.EqualTo(expected));

    [Test]
    public void UnreachableTrapsDoNotInvalidateTheFixedFrame()
    {
        var body = Decode(Hex("48 83 ec 28 f0 83 0c 24 00 48 83 c4 28 c3 cc 0f 0b"), 0);
        Assert.That(X86StackBarrierRecovery.Find(body), Has.Count.EqualTo(1));
        var reachesTrap = Decode(Hex("48 83 ec 28 48 85 c9 75 0a f0 83 0c 24 00 48 83 c4 28 c3 cc"), 0);
        Assert.That(X86StackBarrierRecovery.Find(reachesTrap), Is.Empty);
    }

    [Test]
    public void OnlyAProvenNonReturningCallRemovesItsTrapFallthrough()
    {
        var body = Decode(Hex("48 83 ec 28 f0 83 0c 24 00 48 83 f9 00 e8 ee 1f 00 00 cc"), 0);
        var index = body.FindIndex(instruction => instruction.FlowControl == Iced.Intel.FlowControl.Call);
        Assert.That(X86StackBarrierRecovery.FindWithCalls(body, null), Is.Empty);
        Assert.That(X86StackBarrierRecovery.FindWithCalls(body, null, new HashSet<int> { index }), Has.Count.EqualTo(1));
        Assert.That(X86StackBarrierRecovery.FindWithCalls(body, null, new HashSet<int> { index + 1 }), Is.Empty);
    }

    [TestCase("valid", 1)]
    [TestCase("missing", 0)]
    [TestCase("prologue", 0)]
    [TestCase("unknown", 0)]
    [TestCase("middle epilogue", 0)]
    public void OnlyProvenSwitchEntriesKeepEveryStackExitValid(string kind, int expected)
    {
        var body = Decode(Hex("48 83 ec 28 f0 83 0c 24 00 83 f9 00 ff e0 b8 01 00 00 00 48 83 c4 28 c3 b8 02 00 00 00 48 83 c4 28 c3"), 0);
        var branch = body.FindIndex(instruction => instruction.FlowControl == Iced.Intel.FlowControl.IndirectBranch);
        var targets = kind switch
        {
            "prologue" => new ulong[] { 0, 24 },
            "unknown" => new ulong[] { 15, 24 },
            "middle epilogue" => new ulong[] { 14, 24, 23 },
            _ => new ulong[] { 14, 24 },
        };
        var table = kind == "missing" ? null : new Dictionary<int, ulong[]> { [branch] = targets };
        Assert.That(X86StackBarrierRecovery.FindWithCalls(body, null, switchTargets: table).Count, Is.EqualTo(expected));
    }

    private static void Lift(MethodAnalysisContext context, IReadOnlyList<NativeInstruction> native, X86FlagInputs? inputs)
    {
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native, flagInputs: inputs));
        context.ParameterOperands = [new Register(null, "rcx"), new Register(null, "rdx"), new Register(null, "r8")];
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
    }
    private static X86FlagInputs Inputs(IEnumerable<NativeInstruction> body)
    {
        var map = body.ToDictionary(instruction => instruction.IP);
        return new X86FlagInputs(address => map.TryGetValue(address, out var instruction) ? instruction : null);
    }
    private static List<NativeInstruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<NativeInstruction>();
        while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result;
    }
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native comparison requires x64 Windows or Linux");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation(long value, ref long count);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long SimpleOperation(long value);
}
