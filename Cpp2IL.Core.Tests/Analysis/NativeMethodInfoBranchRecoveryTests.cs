using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeMethodInfoBranchRecoveryTests
{
    [Test]
    public void ProvenManagedArgumentsReleaseTheUnusedReturnAndMetadataBeforeBranchRecovery()
    {
        var fixture = Fixture(); var graph = fixture.Caller.ControlFlowGraph!;
        var continuation = graph.Blocks.Single(block => block.Instructions.Any(instruction => instruction.OpCode == OpCode.Return));
        continuation.Instructions.Insert(0, new Instruction(10, OpCode.CallVoid, fixture.First, fixture.Receiver,
            new Immediate(0), new Immediate(0), fixture.Call.Operands[1], fixture.Metadata));
        Assert.That(NativeMethodInfoBranchRecovery.Run(fixture.Caller), Is.False);
        CallArgumentTrimmer.Run(fixture.Caller); DeadCodeEliminator.Run(fixture.Caller);
        Assert.That(NativeMethodInfoBranchRecovery.Run(fixture.Caller), Is.True);
        Assert.That(NativeMethodInfoDispatchRecovery.Run(fixture.Caller), Is.True);
        CallArgumentTrimmer.Run(fixture.Caller); MetadataResolver.RemoveUnusedVirtualDispatchLookups(fixture.Caller);
        Assert.That(graph.Instructions.Count(instruction => instruction.IsCall), Is.EqualTo(3));
        Assert.That(graph.Instructions.Any(instruction => instruction.OpCode == OpCode.IndirectCall), Is.False);
    }

    [Test]
    public void SelectedTargetsExecuteOnceWithTheirOriginalReferencesInIlAndRecompiledSource()
    {
        var fixture = Fixture();
        Assert.That(NativeMethodInfoBranchRecovery.Split(fixture.Caller, fixture.Block), Is.True);
        Assert.That(fixture.Block.Predecessors, Has.Count.EqualTo(2));
        Assert.That(fixture.Block.Predecessors.All(block => block.Instructions.Count(instruction => instruction.OpCode == OpCode.IndirectCall) == 1), Is.True);
        Assert.That(NativeMethodInfoDispatchRecovery.Run(fixture.Caller), Is.True);
        CallArgumentTrimmer.Run(fixture.Caller); DeadCodeEliminator.Run(fixture.Caller);
        MetadataResolver.RemoveUnusedVirtualDispatchLookups(fixture.Caller);
        Assert.That(fixture.Caller.ControlFlowGraph!.Instructions.Count(instruction => instruction.IsCall
            && instruction.Operands[0] is MethodAnalysisContext { IsVoid: true }), Is.EqualTo(2));
        LocalVariables.RemoveUnused(fixture.Caller);
        var image = Emit(fixture);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var type = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!;
            var receiver = Activator.CreateInstance(type)!; var run = type.GetMethod("Run")!;
            var count = 0;
            foreach (var flag in new[] { false, true, true, false, true })
            foreach (var value in new object?[] { null, new object(), new string('v', 4) })
            {
                var key = new string('k', 4);
                Assert.That(run.Invoke(null, [receiver, key, value, flag]), Is.SameAs(receiver));
                Assert.That(type.GetField("Count")!.GetValue(receiver), Is.EqualTo(++count));
                Assert.That(type.GetField("Selected")!.GetValue(receiver), Is.EqualTo(flag ? 1 : 2));
                Assert.That(type.GetField("Key")!.GetValue(receiver), Is.SameAs(key));
                Assert.That(type.GetField("Value")!.GetValue(receiver), Is.SameAs(value));
            }
            foreach (var flag in new[] { false, true })
            {
                var marker = new InvalidOperationException("selected target");
                var key = new object();
                var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [receiver, key, marker, flag]));
                Assert.That(failure!.InnerException, Is.SameAs(marker));
                Assert.That(type.GetField("Count")!.GetValue(receiver), Is.EqualTo(++count));
                Assert.That(type.GetField("Selected")!.GetValue(receiver), Is.EqualTo(flag ? 1 : 2));
                Assert.That(type.GetField("Key")!.GetValue(receiver), Is.SameAs(key));
                Assert.That(type.GetField("Value")!.GetValue(receiver), Is.SameAs(marker));
                var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null, "k", new object(), flag]));
                Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                Assert.That(type.GetField("Count")!.GetValue(receiver), Is.EqualTo(count));
            }
        }
    }

    [TestCase("missing metadata")]
    [TestCase("second metadata writer")]
    [TestCase("escaped metadata")]
    [TestCase("observed entry")]
    [TestCase("another edge")]
    [TestCase("duplicate predecessor")]
    [TestCase("wrong register layout")]
    [TestCase("live return")]
    [TestCase("scalar signature")]
    [TestCase("overridable target")]
    [TestCase("parameter metadata")]
    [TestCase("side effect before call")]
    [TestCase("different entry field")]
    [TestCase("uniform target")]
    [TestCase("entry argument")]
    [TestCase("early predecessor jump")]
    [TestCase("entry alignment")]
    [TestCase("entry width")]
    [TestCase("entry value view")]
    [TestCase("side effect after call")]
    public void UnprovedSelectionsLeaveInstructionsLocalsAndEveryEdgeUntouched(string mutation)
    {
        var fixture = Fixture(); var graph = fixture.Caller.ControlFlowGraph!;
        var predecessor = fixture.Block.Predecessors[0];
        var assignment = predecessor.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, fixture.Metadata));
        switch (mutation)
        {
            case "missing metadata": assignment.SetOperand(1, new Immediate(0)); break;
            case "second metadata writer": predecessor.Instructions.Insert(0, new Instruction(10, OpCode.Move, fixture.Metadata, fixture.SecondInfo)); break;
            case "escaped metadata": fixture.Block.Instructions.Insert(0, new Instruction(10, OpCode.Move, new LocalVariable("address", new Register(null, "address")), new AddressOf(fixture.Metadata))); break;
            case "observed entry": fixture.Block.Instructions.Insert(1, new Instruction(10, OpCode.IntegerExtract, new LocalVariable("bits", new Register(null, "bits")), fixture.Pointer, new Immediate(64), new Immediate(0), new Immediate(0))); break;
            case "another edge": predecessor.Successors.Add(graph.ExitBlock); graph.ExitBlock.Predecessors.Add(predecessor); break;
            case "duplicate predecessor": fixture.Block.Predecessors.Add(predecessor); break;
            case "wrong register layout": fixture.Call.NativeArgumentRegisters![0] = "rdx"; break;
            case "live return": graph.Instructions.Single(instruction => instruction.OpCode == OpCode.Return).SetOperands(fixture.Call.Operands[1]); break;
            case "scalar signature": fixture.First.Parameters[1].OverrideParameterType = fixture.Caller.AppContext.SystemTypes.SystemDoubleType; break;
            case "overridable target": fixture.First.OverrideAttributes = MethodAttributes.Public | MethodAttributes.Virtual; break;
            case "parameter metadata": fixture.Metadata.ParameterIndex = 0; break;
            case "side effect before call": fixture.Block.Instructions.Insert(1, new Instruction(10, OpCode.CallVoid, fixture.First, fixture.Receiver, new Immediate(0), new Immediate(0))); break;
            case "different entry field": var memory = (MemoryOperand)fixture.Block.Instructions[0].Operands[1]; memory.Addend = 16; fixture.Block.Instructions[0].SetOperand(1, memory); break;
            case "uniform target": foreach (var block in fixture.Block.Predecessors) block.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, fixture.Metadata)).SetOperand(1, fixture.SecondInfo); break;
            case "entry argument": fixture.Call.SetOperand(3, fixture.Pointer); break;
            case "early predecessor jump": predecessor.Instructions.Insert(0, new Instruction(10, OpCode.Jump, fixture.Block)); break;
            case "entry alignment": case "entry width": case "entry value view":
                var entry = (MemoryOperand)fixture.Block.Instructions[0].Operands[1];
                if (mutation == "entry alignment") entry.RequiredAlignment = 8;
                if (mutation == "entry width") entry.WidthBits = 32;
                if (mutation == "entry value view") entry.ValueViewType = fixture.Receiver.Type;
                fixture.Block.Instructions[0].SetOperand(1, entry); break;
            case "side effect after call": fixture.Block.Instructions.Insert(fixture.Block.Instructions.IndexOf(fixture.Call) + 1, new Instruction(10, OpCode.CallVoid, fixture.First, fixture.Receiver, new Immediate(0), new Immediate(0))); break;
        }
        string Snapshot() => string.Join("\n", graph.Blocks.Select(block => $"{block.ID}: {string.Join(',', block.Predecessors.Select(edge => edge.ID))} -> {string.Join(',', block.Successors.Select(edge => edge.ID))}\n{string.Join('\n', block.Instructions)}"));
        var before = Snapshot(); var locals = fixture.Caller.Locals.ToArray();
        Assert.That(NativeMethodInfoBranchRecovery.Split(fixture.Caller, fixture.Block), Is.False);
        Assert.That(Snapshot(), Is.EqualTo(before)); Assert.That(fixture.Caller.Locals, Is.EqualTo(locals));
    }

    private static State Fixture()
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var owner = app.InjectAssembly("BranchFixture" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0)).InjectType("Tests", "Calls",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var first = new Target(owner, "First", 0x1000); var second = new Target(owner, "Second", 0x2000);
        var firstInfo = new RuntimeMethodInfoAnalysisContext(first, owner.DeclaringAssembly);
        var secondInfo = new RuntimeMethodInfoAnalysisContext(second, owner.DeclaringAssembly);
        var caller = new InjectedMethodAnalysisContext(owner, "Run", owner, MethodAttributes.Public | MethodAttributes.Static,
            [owner, app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType, app.SystemTypes.SystemBooleanType]);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var key = new LocalVariable("key", new Register(null, "key"), app.SystemTypes.SystemObjectType) { ParameterIndex = 1 };
        var value = new LocalVariable("value", new Register(null, "value"), app.SystemTypes.SystemObjectType) { ParameterIndex = 2 };
        var choice = new LocalVariable("choice", new Register(null, "choice"), app.SystemTypes.SystemBooleanType) { ParameterIndex = 3 };
        var metadata = new LocalVariable("metadata", new Register(null, "r9"), firstInfo);
        var pointer = new LocalVariable("entry", new Register(null, "rax"));
        var savedKey = new LocalVariable("savedKey", new Register(null, "rdx"), key.Type);
        var savedValue = new LocalVariable("savedValue", new Register(null, "r8"), value.Type);
        var unused = new LocalVariable("unused", new Register(null, "rax", 2));
        var load = new Instruction(5, OpCode.Move, pointer, new MemoryOperand(metadata, addend: 8) { WidthBits = 64 });
        var selected = new Instruction(3, OpCode.Move, metadata, firstInfo);
        var continuation = new Instruction(10, OpCode.Return, receiver);
        var call = new Instruction(8, OpCode.IndirectCall, pointer, unused, receiver, savedKey, savedValue, metadata,
            new Immediate(0), new Immediate(0), new Immediate(0), new Immediate(0))
        { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] };
        var body = new List<Instruction>
        {
            new(0, OpCode.ConditionalJump, selected, choice), new(1, OpCode.Move, metadata, secondInfo), new(2, OpCode.Jump, load),
            selected, new(4, OpCode.Jump, load), load, new(6, OpCode.Move, savedKey, key), new(7, OpCode.Move, savedValue, value),
            call, new(9, OpCode.Jump, continuation), continuation,
        };
        caller.ControlFlowGraph = new ISILControlFlowGraph(body);
        caller.Locals = [receiver, key, value, choice, metadata, pointer, savedKey, savedValue, unused];
        caller.ParameterLocals = [receiver, key, value, choice];
        return new(caller, caller.ControlFlowGraph.Blocks.Single(block => block.Instructions.Contains(call)), call,
            first, second, secondInfo, receiver, metadata, pointer);
    }

    private static byte[] Emit(State fixture)
    {
        new Cpp2IL.Core.OutputFormats.AsmResolverDllOutputFormatEmpty().BuildAssemblies(fixture.Caller.AppContext);
        var assembly = new AssemblyDefinition("BranchCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("BranchCalls.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        fixture.Caller.DeclaringType!.PutExtraData("AsmResolverType", owner);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); owner.Fields.Add(count);
        var selected = new FieldDefinition("Selected", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); owner.Fields.Add(selected);
        var key = new FieldDefinition("Key", A.FieldAttributes.Public, module.CorLibTypeFactory.Object); owner.Fields.Add(key);
        var value = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Object); owner.Fields.Add(value);
        var constructor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            AsmResolver.DotNet.Signatures.MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)); owner.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", AsmResolver.DotNet.Signatures.MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        foreach (var (target, id) in new[] { (fixture.First, 1), (fixture.Second, 2) })
        {
            var method = new MethodDefinition(target.Name, A.MethodAttributes.Public, AsmResolver.DotNet.Signatures.MethodSignature.CreateInstance(module.CorLibTypeFactory.Void,
                [module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Object])); owner.Methods.Add(method); target.PutExtraData("AsmResolverMethod", method);
            method.CilMethodBody = new CilMethodBody(); var il = method.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, count);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4, id); il.Add(CilOpCodes.Stfld, selected);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, key);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Stfld, value);
            var done = new CilInstruction(CilOpCodes.Ret);
            var exception = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Exception");
            il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Isinst, exception); il.Add(CilOpCodes.Brfalse, done.CreateLabel());
            il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Castclass, exception); il.Add(CilOpCodes.Throw); il.Add(done);
        }
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(owner.ToTypeSignature(false),
                [owner.ToTypeSignature(false), module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Boolean])); owner.Methods.Add(run);
        IlGenerator.GenerateIlDirect(fixture.Caller, run);
        Assert.That(fixture.Caller.AnalysisWarnings, Is.Empty);
        Assert.That(fixture.Caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
    }

    private sealed record State(InjectedMethodAnalysisContext Caller, Block Block, Instruction Call, Target First, Target Second,
        RuntimeMethodInfoAnalysisContext SecondInfo, LocalVariable Receiver, LocalVariable Metadata, LocalVariable Pointer);
    private sealed class Target(TypeAnalysisContext owner, string name, ulong address)
        : InjectedMethodAnalysisContext(owner, name, owner.AppContext.SystemTypes.SystemVoidType, MethodAttributes.Public,
            [owner.AppContext.SystemTypes.SystemObjectType, owner.AppContext.SystemTypes.SystemObjectType])
    { public override ulong UnderlyingPointer => address; }
}
