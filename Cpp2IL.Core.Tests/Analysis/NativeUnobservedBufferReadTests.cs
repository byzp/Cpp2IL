using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeUnobservedBufferReadTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Setup()
    { app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); }

    [TestCase(8, 0)]
    [TestCase(16, 1)]
    [TestCase(32, 4)]
    [TestCase(64, 8)]
    [TestCase(128, 0)]
    public void CompleteValueCopyKeepsReferencesCallbacksAndFaultsInIlAndUnchangedSource(int width, int offset)
    {
        var fixture = Fixture(width, offset);
        Assert.That(NativeStackReturnBuffers.RemoveUnobservedReads(fixture.Method), Is.True);
        Assert.That(fixture.Read.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(fixture.Producer.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(fixture.Copy.Operands[1], Is.SameAs(fixture.Buffer));
        LocalVariables.RemoveUnused(fixture.Method);
        var assembly = new AssemblyDefinition("PrivateReads" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PrivateReads.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, fixture.Method.ParameterLocals.Select(local => local.Type!.ToTypeSignature()).ToArray())); owner.Methods.Add(run);
        IlGenerator.GenerateIlDirect(fixture.Method, run);
        Assert.That(fixture.Method.AnalysisWarnings, Is.Empty);
        Assert.That(fixture.Method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var call = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var count in new[] { 0, 1, 4, 37 }) foreach (var mutate in new[] { false, true })
            {
                var list = Enumerable.Range(0, count).Select(_ => new object()).ToList();
                var first = list.FirstOrDefault(); var calls = 0;
                Action<object> callback = value => { Assert.That(value, Is.SameAs(first)); calls++; if (mutate) list.Clear(); GC.Collect(2, GCCollectionMode.Forced, true, true); };
                Assert.That(call.Invoke(null, [list, callback]), Is.SameAs(first));
                Assert.That(calls, Is.EqualTo(count == 0 ? 0 : 1));
                Assert.That(list.Count, Is.EqualTo(mutate && count != 0 ? 0 : count));
            }
            Assert.That(call.Invoke(null, [new List<object>(), null]), Is.Null);
            Assert.That(() => call.Invoke(null, [new List<object> { new() }, null]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
            var marker = new InvalidOperationException("callback marker"); var observed = false;
            Action<object> fail = _ => { observed = true; throw marker; };
            var error = Assert.Throws<TargetInvocationException>(() => call.Invoke(null, [new List<object> { new() }, fail]));
            Assert.That(error!.InnerException, Is.SameAs(marker)); Assert.That(observed, Is.True);
            observed = false;
            Assert.That(() => call.Invoke(null, [null, fail]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
            Assert.That(observed, Is.False);
        }
    }

    [TestCase("missing producer")]
    [TestCase("stale producer")]
    [TestCase("second producer")]
    [TestCase("before producer")]
    [TestCase("incoming path without producer")]
    [TestCase("missing copy")]
    [TestCase("foreign copy type")]
    [TestCase("copy before producer")]
    [TestCase("live result")]
    [TestCase("second result writer")]
    [TestCase("result parameter")]
    [TestCase("result storage")]
    [TestCase("buffer parameter")]
    [TestCase("ordinary storage")]
    [TestCase("live output address")]
    [TestCase("escaped buffer address")]
    [TestCase("interior buffer address")]
    [TestCase("unaligned read")]
    [TestCase("indexed read")]
    [TestCase("negative offset")]
    [TestCase("past end")]
    [TestCase("overflow offset")]
    [TestCase("unknown width")]
    [TestCase("unavailable native value")]
    [TestCase("implicit output")]
    public void ReadsWithoutCompletePrivateStorageAndDeadValuesRemainUntouched(string mutation)
    {
        var fixture = Fixture(128, 0); var method = fixture.Method; var graph = method.ControlFlowGraph!;
        var block = graph.Blocks.Single(block => block.Instructions.Contains(fixture.Read));
        var producerBlock = graph.Blocks.Single(block => block.Instructions.Contains(fixture.Producer));
        var recorded = method.GetExtraData<Dictionary<Instruction, string>>("NativeStackReturnBufferProducers")!;
        var memory = (MemoryOperand)fixture.Read.Operands[1];
        switch (mutation)
        {
            case "missing producer": recorded.Clear(); break;
            case "stale producer": producerBlock.Instructions.Remove(fixture.Producer); break;
            case "second producer":
                var second = new Instruction(10, OpCode.Call, fixture.Producer.Operands.ToList()) { HasNativeReturnBuffer = true };
                block.Instructions.Insert(0, second); recorded.Add(second, fixture.Buffer.Register.Name); break;
            case "before producer": block.Instructions.Remove(fixture.Read); producerBlock.Instructions.Insert(0, fixture.Read); break;
            case "incoming path without producer":
                var bypass = new Cpp2IL.Core.Graphs.Block { ID = 100 }; graph.Blocks.Add(bypass);
                graph.EntryBlock.Successors.Add(bypass); bypass.Predecessors.Add(graph.EntryBlock);
                producerBlock.Instructions.Remove(fixture.Producer); bypass.Instructions.Add(fixture.Producer);
                graph.EntryBlock.Successors.Remove(producerBlock); producerBlock.Predecessors.Remove(graph.EntryBlock);
                producerBlock.Successors.Remove(block); block.Predecessors.Remove(producerBlock);
                var other = new Cpp2IL.Core.Graphs.Block { ID = 101 }; graph.Blocks.Add(other);
                graph.EntryBlock.Successors.Add(other); other.Predecessors.Add(graph.EntryBlock);
                foreach (var predecessor in new[] { bypass, other }) { predecessor.Successors.Add(block); block.Predecessors.Add(predecessor); } break;
            case "missing copy": fixture.Copy.OpCode = OpCode.Nop; fixture.Copy.SetOperands(); break;
            case "foreign copy type": ((LocalVariable)fixture.Copy.Operands[0]).Type = app.SystemTypes.SystemInt64Type; break;
            case "copy before producer": block.Instructions.Remove(fixture.Copy); producerBlock.Instructions.Insert(0, fixture.Copy); break;
            case "live result": graph.Instructions.Single(instruction => instruction.OpCode == OpCode.Return && instruction.Operands.Count == 1 && instruction.Operands[0] is Immediate).SetOperands(fixture.Result); break;
            case "second result writer": block.Instructions.Insert(0, new Instruction(10, OpCode.Move, fixture.Result, new Immediate(0))); break;
            case "result parameter": fixture.Result.ParameterIndex = 0; break;
            case "result storage": var resultRegister = fixture.Result.Register; resultRegister.IsStorage = true; fixture.Result.Register = resultRegister; break;
            case "buffer parameter": fixture.Buffer.ParameterIndex = 0; break;
            case "ordinary storage": var bufferRegister = fixture.Buffer.Register; bufferRegister.Name = "scratch"; fixture.Buffer.Register = bufferRegister; break;
            case "live output address": block.Instructions.Add(new Instruction(10, OpCode.Move, fixture.Result, fixture.Producer.Operands[1])); break;
            case "escaped buffer address": block.Instructions.Add(new Instruction(10, OpCode.Move, fixture.Result, new AddressOf(fixture.Buffer))); break;
            case "interior buffer address": block.Instructions.Add(new Instruction(10, OpCode.Move, fixture.Result, new AddressOf(new MemoryOperand(fixture.Buffer, addend: 8) { WidthBits = 64 }))); break;
            case "unaligned read": memory.RequiredAlignment = 16; break;
            case "indexed read": memory.Index = fixture.Result; memory.Scale = 1; break;
            case "negative offset": memory.Addend = -1; break;
            case "past end": memory.Addend = 24; break;
            case "overflow offset": memory.Addend = long.MaxValue; break;
            case "unknown width": memory.WidthBits = 0; break;
            case "unavailable native value": fixture.Read.NativeValueProducer = fixture.Producer; break;
            case "implicit output": fixture.Read.ImplicitDefinition = new Register(null, "eax"); break;
        }
        fixture.Read.SetOperand(1, memory);
        string Snapshot() => string.Join('\n', graph.Blocks.Select(block => $"{block.ID}:{string.Join(',', block.Predecessors.Select(edge => edge.ID))}->{string.Join(',', block.Successors.Select(edge => edge.ID))}\n{string.Join('\n', block.Instructions)}"));
        var before = Snapshot(); var locals = method.Locals.ToArray();
        Assert.That(NativeStackReturnBuffers.RemoveUnobservedReads(method), Is.False);
        Assert.That(Snapshot(), Is.EqualTo(before)); Assert.That(method.Locals, Is.EqualTo(locals));
    }

    private State Fixture(int width, int offset)
    {
        var core = app.AssembliesByName["mscorlib"];
        var listType = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Collections.Generic.List`1")!, [app.SystemTypes.SystemObjectType]);
        var enumType = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Collections.Generic.List`1+Enumerator")!, [app.SystemTypes.SystemObjectType]);
        var actionType = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Action`1")!, [app.SystemTypes.SystemObjectType]);
        MethodAnalysisContext Target(GenericInstanceTypeAnalysisContext type, string name) => new ConcreteGenericMethodAnalysisContext(type.GenericType.Methods.Single(method => method.Name == name), type.GenericArguments, []);
        var input = new LocalVariable("input", new Register(null, "input"), listType) { ParameterIndex = 0 };
        var callback = new LocalVariable("callback", new Register(null, "callback"), actionType) { ParameterIndex = 1 };
        var buffer = new LocalVariable("buffer", new Register(null, "native_stack_buffer_fixture") { IsStorage = true }, enumType);
        var storage = new LocalVariable("storage", new Register(null, "native_stack_copy_fixture") { IsStorage = true }, enumType);
        var alias = new LocalVariable("address", new Register(null, "rax"), new ByRefTypeAnalysisContext(enumType));
        var unused = new LocalVariable("unused", new Register(null, "xmm0"));
        var next = new LocalVariable("next", new Register(null, "next"), app.SystemTypes.SystemBooleanType);
        var current = new LocalVariable("current", new Register(null, "current"), app.SystemTypes.SystemObjectType);
        var producer = new Instruction(0, OpCode.Call, Target(listType, "GetEnumerator"), alias, input, new AddressOf(buffer)) { HasNativeReturnBuffer = true };
        var read = new Instruction(1, OpCode.Move, unused, new MemoryOperand(buffer, addend: offset) { WidthBits = width });
        var copy = new Instruction(2, OpCode.Move, storage, buffer);
        var getter = new Instruction(6, OpCode.Call, Target(enumType, "get_Current"), current, new AddressOf(storage));
        var body = new List<Instruction> { producer, read, copy, new(3, OpCode.Call, Target(enumType, "MoveNext"), next, new AddressOf(storage)),
            new(4, OpCode.ConditionalJump, getter, next), new(5, OpCode.Return, new Immediate(0)), getter,
            new(7, OpCode.CallVoid, Target(actionType, "Invoke"), callback, current) { IsVirtualCall = true }, new(8, OpCode.Return, current) };
        var source = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, [listType, actionType]);
        var method = new OpenGenericSharedMethodAnalysisContext(source, 1) { Locals = [input, callback, buffer, storage, alias, unused, next, current],
            ParameterLocals = [input, callback], ControlFlowGraph = new ISILControlFlowGraph(body), Name = source.Name, Attributes = source.Attributes,
            ImplAttributes = source.ImplAttributes, ReturnType = source.ReturnType };
        method.PutExtraData("NativeStackReturnBufferProducers", new Dictionary<Instruction, string> { [producer] = buffer.Register.Name });
        return new(method, producer, read, copy, buffer, unused);
    }

    private sealed record State(OpenGenericSharedMethodAnalysisContext Method, Instruction Producer, Instruction Read, Instruction Copy, LocalVariable Buffer, LocalVariable Result);
}
