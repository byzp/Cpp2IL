using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Reflection = System.Reflection;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeStackCallArgumentTests
{
    private ApplicationAnalysisContext app = null!;
    private static readonly string[] RawRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(0)]
    [TestCase(8)]
    public void TheFifthNativeMetadataArgumentSurvivesSsaAndMatchesNativeIlAndUnchangedCSharp(int offset)
    {
        RequireNative();
        using var body = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488B442428488B40104801C84801D04C01C04C01C8C3"));
        var program = Convert.FromHexString("4989CA4883EC38498B0A498B52084D8B42104D8B4A184D8B5A204C895C2420")
            .Concat(offset == 0 ? Convert.FromHexString("41FF13") : Convert.FromHexString("41FF5308"))
            .Concat(Convert.FromHexString("4883C438C3")).ToArray();
        using var dispatch = new X86PointerMemoryTests.NativeProgram(program);
        var target = new NativeMethod(app, (ulong)body.CodeAddress);
        var info = new RuntimeMethodInfoAnalysisContext(target, target.CustomAttributeAssembly);
        var metadataRegister = new Register(null, "r10");
        var call = RawCall(new MemoryOperand(metadataRegister, addend: offset) { WidthBits = 64 });
        var store = new Instruction(1, OpCode.Move, new StackOffset(0x20) { WidthBits = 64 }, metadataRegister);
        var caller = Caller([new Instruction(0, OpCode.ShiftStack, new Immediate(-0x38)), new Instruction(1, OpCode.Move, metadataRegister, info), store, call,
            new Instruction(3, OpCode.ShiftStack, new Immediate(0x38)), new Instruction(4, OpCode.Return, call.Operands[1])]);
        StackAnalyzer.Analyze(caller);
        Assert.That(call.NativeStackArgumentOffsets, Is.EqualTo(new[] { 0x20 }));
        Assert.That(call.Operands.Count, Is.EqualTo(11));
        Assert.That(call.Operands[^1], Is.TypeOf<Register>());
        caller.DominatorInfo = new DominatorInfo(caller.ControlFlowGraph!); SsaForm.Build(caller); LocalVariables.CreateAll(caller);
        DeadCodeEliminator.Run(caller);
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Move), "the live outgoing value must not disappear before metadata resolution");
        LocalVariables.ResolveTypesAndFields(caller);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands[0], Is.SameAs(target));
        Assert.That(call.Operands.Count, Is.EqualTo(7), "four managed parameters and exact hidden metadata remain after remapping");
        Assert.That(call.NativeStackArgumentOffsets, Is.Null);
        CallArgumentTrimmer.Run(caller); DeadCodeEliminator.Run(caller);
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Nop));
        SsaForm.Remove(caller);
        var images = Emit(caller, target);
        long* metadata = stackalloc long[3]; metadata[0] = body.CodeAddress.ToInt64(); metadata[1] = metadata[0]; metadata[2] = 7;
        long* arguments = stackalloc long[5]; arguments[4] = (long)metadata;
        var native = Marshal.GetDelegateForFunctionPointer<NativeDispatch>(dispatch.Address);
        foreach (var image in images)
        {
            var method = Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var value in new[] { long.MinValue, -9L, 0, 1, long.MaxValue })
            {
                arguments[0] = value; arguments[1] = 13; arguments[2] = -2; arguments[3] = 5;
                Assert.That(method.Invoke(null, [arguments[0], arguments[1], arguments[2], arguments[3]]), Is.EqualTo(native(arguments)));
            }
        }
    }

    [TestCase("missing")]
    [TestCase("narrow")]
    [TestCase("unaligned")]
    [TestCase("overlap")]
    [TestCase("prior call")]
    [TestCase("conditional store")]
    [TestCase("escaped")]
    [TestCase("raw sp")]
    [TestCase("outside frame")]
    [TestCase("unknown instruction")]
    public void UninitializedOrUntrackedOutgoingStorageIsNeverCaptured(string mismatch)
    {
        var store = new Instruction(1, OpCode.Move, new StackOffset(0x20) { WidthBits = 64 }, new Immediate(7));
        var call = RawCall(new Immediate(0x1000));
        var instructions = new List<Instruction> { new(0, OpCode.ShiftStack, new Immediate(-0x38)), store, call,
            new(3, OpCode.ShiftStack, new Immediate(0x38)), new(4, OpCode.Return, call.Operands[1]) };
        switch (mismatch)
        {
            case "missing": instructions.Remove(store); break;
            case "narrow": store.SetOperand(0, new StackOffset(0x20) { WidthBits = 32 }); break;
            case "unaligned": store.SetOperand(0, new StackOffset(0x21) { WidthBits = 64 }); break;
            case "overlap": instructions.Insert(2, new Instruction(2, OpCode.Move, new StackOffset(0x24) { WidthBits = 32 }, new Immediate(0))); break;
            case "prior call": instructions.Insert(2, new Instruction(2, OpCode.CallVoid, new Immediate(0x2000))); break;
            case "conditional store": instructions.Insert(1, new Instruction(1, OpCode.ConditionalJump, call, new Register(null, "condition"))); break;
            case "escaped": instructions.Insert(2, new Instruction(2, OpCode.Move, new Register(null, "pointer"), new AddressOf(new StackOffset(0x20)))); break;
            case "raw sp": instructions.Insert(2, new Instruction(2, OpCode.Move, new Register(null, "pointer"), new Register(null, "rsp"))); break;
            case "outside frame": instructions[0].SetOperand(0, new Immediate(0)); instructions[3].SetOperand(0, new Immediate(0)); break;
            case "unknown instruction": instructions.Insert(2, new Instruction(2, OpCode.NotImplemented, new StringLiteral("unknown write"))); break;
        }
        for (var index = 0; index < instructions.Count; index++) instructions[index].Index = index;
        var caller = Caller(instructions); var before = call.Operands.ToArray();
        StackAnalyzer.Analyze(caller);
        Assert.That(call.NativeStackArgumentOffsets, Is.Null);
        Assert.That(call.Operands, Is.EqualTo(before));
    }

    [Test]
    public void ANewFullStoreAfterAnEarlierCallDefinesTheOutgoingValue()
    {
        var call = RawCall(new Immediate(0x1000));
        var caller = Caller([new Instruction(0, OpCode.ShiftStack, new Immediate(-0x38)), new Instruction(1, OpCode.CallVoid, new Immediate(0x2000)),
            new Instruction(2, OpCode.Move, new StackOffset(0x20) { WidthBits = 64 }, new Immediate(7)), call,
            new Instruction(4, OpCode.ShiftStack, new Immediate(0x38)), new Instruction(5, OpCode.Return, call.Operands[1])]);
        StackAnalyzer.Analyze(caller);
        Assert.That(call.NativeStackArgumentOffsets, Is.EqualTo(new[] { 0x20 }));
    }

    [Test]
    public void MultipleStackSlotsKeepManagedValuesSeparateFromFloatingRegisterSlotsAndMetadata()
    {
        var target = new InjectedNativeMethod(app, [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemDoubleType,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
        var info = new RuntimeMethodInfoAnalysisContext(target, target.CustomAttributeAssembly);
        var call = RawCall(new MemoryOperand(info) { WidthBits = 64 });
        call.SetOperand(1, new LocalVariable("result", new Register(null, "rax"), target.ReturnType));
        call.SetOperand(2, new Immediate(1)); call.SetOperand(3, new Immediate(99)); call.SetOperand(4, new Immediate(3)); call.SetOperand(5, new Immediate(4));
        call.SetOperand(7, new DoubleLiteral(2.5));
        call.NativeStackArgumentOffsets = [0x20, 0x28]; call.AddOperands([new Immediate(5), info]);
        var caller = Caller([call, new Instruction(3, OpCode.Return, call.Operands[1])]);
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller), Is.True);
        Assert.That(call.Operands.Skip(2), Is.EqualTo(new IOperand[] { new Immediate(1), new DoubleLiteral(2.5), new Immediate(3), new Immediate(4), new Immediate(5), info }));
        Assert.That(call.NativeStackArgumentOffsets, Is.Null);
    }

    [Test]
    public void StoresOnBothIncomingPathsProduceALiveStackValue()
    {
        var call = RawCall(new Immediate(0x1000));
        var alternate = new Instruction(4, OpCode.Move, new StackOffset(0x20) { WidthBits = 64 }, new Immediate(9));
        var caller = Caller([new Instruction(0, OpCode.ShiftStack, new Immediate(-0x38)), new Instruction(1, OpCode.ConditionalJump, alternate, new Register(null, "condition")),
            new Instruction(2, OpCode.Move, new StackOffset(0x20) { WidthBits = 64 }, new Immediate(7)), new Instruction(3, OpCode.Jump, call), alternate, call,
            new Instruction(6, OpCode.ShiftStack, new Immediate(0x38)), new Instruction(7, OpCode.Return, call.Operands[1])]);
        StackAnalyzer.Analyze(caller);
        Assert.That(call.NativeStackArgumentOffsets, Is.EqualTo(new[] { 0x20 }));
        caller.DominatorInfo = new DominatorInfo(caller.ControlFlowGraph!); SsaForm.Build(caller); LocalVariables.CreateAll(caller);
        Assert.That(caller.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.Phi), Is.True,
            "the native value must preserve the path selection rather than choose either store");
    }

    [TestCase("missing")]
    [TestCase("duplicate")]
    [TestCase("unaligned")]
    [TestCase("register identity")]
    [TestCase("wrong metadata")]
    public void IncompleteOrMalformedCapturedLayoutsCannotChangeTheCall(string mismatch)
    {
        var target = new NativeMethod(app, 0x1000); var info = new RuntimeMethodInfoAnalysisContext(target, target.CustomAttributeAssembly);
        var call = RawCall(new MemoryOperand(info) { WidthBits = 64 });
        call.SetOperand(1, new LocalVariable("result", new Register(null, "rax"), target.ReturnType));
        for (var index = 0; index < 4; index++) call.SetOperand(2 + index, new Immediate(index + 1));
        call.NativeStackArgumentOffsets = [0x20]; call.AddOperands([info]);
        switch (mismatch)
        {
            case "missing": call.NativeStackArgumentOffsets[0] = 0x28; break;
            case "duplicate": call.NativeStackArgumentOffsets.Add(0x20); call.AddOperands([info]); break;
            case "unaligned": call.NativeStackArgumentOffsets[0] = 0x21; break;
            case "register identity": call.NativeArgumentRegisters![0] = "r8"; break;
            case "wrong metadata": call.SetOperand(call.Operands.Count - 1, new RuntimeMethodInfoAnalysisContext(new NativeMethod(app, 0x2000), target.CustomAttributeAssembly)); break;
        }
        var caller = Caller([call, new Instruction(3, OpCode.Return, call.Operands[1])]);
        var before = call.Operands.ToArray(); var offsets = call.NativeStackArgumentOffsets.ToArray();
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller), Is.False);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IndirectCall)); Assert.That(call.Operands, Is.EqualTo(before));
        Assert.That(call.NativeStackArgumentOffsets, Is.EqualTo(offsets));
    }

    private Instruction RawCall(IOperand target)
    {
        var call = new Instruction(2, OpCode.IndirectCall, target, new Register(null, "rax")) { NativeArgumentRegisters = RawRegisters.ToList() };
        call.AddOperands(RawRegisters.Select(name => (IOperand)new Register(null, name))); return call;
    }

    private InjectedMethodAnalysisContext Caller(List<Instruction> instructions)
        => new(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static,
            Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 4).ToArray())
        { ControlFlowGraph = new ISILControlFlowGraph(instructions), ParameterOperands = RawRegisters.Take(4).Select(name => (IOperand)new Register(null, name)).ToList() };

    private static byte[][] Emit(InjectedMethodAnalysisContext caller, NativeMethod target)
    {
        var assembly = new AssemblyDefinition("NativeStackArguments" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("NativeStackArguments.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var signature = MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4));
        var method = new MethodDefinition("Add", A.MethodAttributes.Public | A.MethodAttributes.Static, signature); owner.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody(); var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ldc_I8, 7L); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ret);
        target.PutExtraData("AsmResolverMethod", method);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, signature); owner.Methods.Add(run);
        IlGenerator.GenerateIl(caller, run); Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var binary = new MemoryStream(); assembly.WriteManifest(binary); var image = binary.ToArray();
        return [image, NativeScalarStackStorageTests.Recompile(image)];
    }

    private sealed class NativeMethod(ApplicationAnalysisContext app, ulong pointer)
        : InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Add", app.SystemTypes.SystemInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 4).ToArray())
    { public override ulong UnderlyingPointer => pointer; }

    private sealed class InjectedNativeMethod(ApplicationAnalysisContext app, TypeAnalysisContext[] parameters)
        : InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Add", app.SystemTypes.SystemInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, parameters)
    { public override ulong UnderlyingPointer => 0x1000; }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeDispatch(long* arguments);
}
