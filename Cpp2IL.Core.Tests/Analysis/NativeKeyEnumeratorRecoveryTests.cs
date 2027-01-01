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

public class NativeKeyEnumeratorRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Setup()
    { app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); }

    [Test]
    public void CompleteOperationKeepsCurrentIdentityThroughCilAndUnchangedSource()
    {
        var fixture = Fixture();
        Assert.That(NativeKeyEnumeratorRecovery.Run(fixture.Method, _ => fixture.Plan), Is.True);
        Assert.That(fixture.Method.ControlFlowGraph!.Instructions.Any(instruction => instruction.Operands.Any(operand => operand is FieldReference)), Is.False);
        var assembly = new AssemblyDefinition("KeyLoop" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("KeyLoop.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [fixture.Method.ParameterLocals[0].Type!.ToTypeSignature()])); owner.Methods.Add(run);
        LocalVariables.RemoveUnused(fixture.Method);
        IlGenerator.GenerateIlDirect(fixture.Method, run);
        Assert.That(fixture.Method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var image in new[] { bytes, NativeScalarStackStorageTests.Recompile(bytes) })
        {
            var call = System.Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var size in new[] { 0, 1, 4, 37 })
            {
                var dictionary = new Dictionary<object, object>();
                for (var index = 0; index < size; index++) dictionary.Add(new object(), new object());
                GC.Collect(2, GCCollectionMode.Forced, true, true);
                Assert.That(call.Invoke(null, [dictionary.Keys]), Is.SameAs(dictionary.Keys.FirstOrDefault()));
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CompleteIterationPreservesSkippedEntriesCallbacksAndInvalidation(bool mutate)
    {
        var fixture = Fixture(loop: true);
        Assert.That(NativeKeyEnumeratorRecovery.Run(fixture.Method, _ => fixture.Plan), Is.True);
        LocalVariables.RemoveUnused(fixture.Method);
        var assembly = new AssemblyDefinition("KeyIteration" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("KeyIteration.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, fixture.Method.ParameterLocals.Select(local => local.Type!.ToTypeSignature()).ToArray())); owner.Methods.Add(run);
        IlGenerator.GenerateIlDirect(fixture.Method, run);
        Assert.That(fixture.Method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var image in new[] { bytes, NativeScalarStackStorageTests.Recompile(bytes) })
        foreach (var count in new[] { 1, 4, 37 })
        {
            var call = System.Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            var dictionary = new Dictionary<object, object>();
            var keys = Enumerable.Range(0, count).Select(_ => new object()).ToArray();
            foreach (var key in keys) dictionary.Add(key, new object());
            if (count > 1) dictionary.Remove(keys[0]);
            var expected = dictionary.Keys.ToArray(); var observed = new List<object>();
            Action<object> observer = key => { observed.Add(key); GC.Collect(); if (mutate) dictionary.Add(new object(), new object()); };
            if (mutate)
            {
                Assert.That(() => call.Invoke(null, [dictionary.Keys, observer]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<InvalidOperationException>());
                Assert.That(observed.Count, Is.EqualTo(1)); Assert.That(observed[0], Is.SameAs(expected[0]));
            }
            else { call.Invoke(null, [dictionary.Keys, observer]); Assert.That(observed, Is.EqualTo(expected)); }
        }
    }

    [TestCase("wrong increment")]
    [TestCase("wrong stride")]
    [TestCase("wrong hash offset")]
    [TestCase("wrong key offset")]
    [TestCase("wrong version")]
    [TestCase("wrong null exception")]
    [TestCase("escaped index")]
    [TestCase("escaped storage")]
    [TestCase("extra incoming edge")]
    [TestCase("independent call")]
    public void PartialOrObservedOperationsRemainUnchanged(string reason)
    {
        var fixture = Fixture(); var graph = fixture.Method.ControlFlowGraph!;
        var body = graph.Instructions;
        if (reason == "wrong increment") fixture.Increment.SetOperand(2, new Immediate(2));
        if (reason == "wrong stride") fixture.Stride.SetOperand(2, new Immediate(16));
        if (reason is "wrong hash offset" or "wrong key offset")
        {
            var instruction = reason == "wrong hash offset" ? fixture.Hash : fixture.Key;
            var memory = (MemoryOperand)instruction.Operands[1]; memory.Addend += 8; instruction.SetOperand(1, memory);
        }
        if (reason == "wrong version") fixture.Version.SetOperand(1, new Immediate(0));
        if (reason == "wrong null exception") fixture.Null.Instructions.Single().SetOperand(0, app.SystemTypes.SystemObjectType);
        if (reason == "escaped index") fixture.Success.Instructions.Add(new Instruction(200, OpCode.Move,
            new LocalVariable("observed", new Register(null, "observed")), fixture.Increment.Destination!));
        if (reason == "escaped storage") fixture.Success.Instructions.Add(new Instruction(200, OpCode.Move,
            new LocalVariable("alias", new Register(null, "alias")), new AddressOf(fixture.Storage)));
        if (reason == "extra incoming edge") { graph.EntryBlock.Successors.Add(fixture.Count); fixture.Count.Predecessors.Add(graph.EntryBlock); }
        if (reason == "independent call") fixture.Count.Instructions.Insert(0, new Instruction(200, OpCode.CallVoid, new Immediate(0x1234)));
        var before = graph.Instructions.Select(instruction => instruction.ToString()).ToArray();
        Assert.That(NativeKeyEnumeratorRecovery.Run(fixture.Method, _ => fixture.Plan), Is.False);
        Assert.That(graph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before));
    }

    [Test]
    public void NativeContractChecksEveryByteExceptItsProvenCallRelocations()
    {
        var source = (byte[])NativeKeyEnumeratorContract.Body.Clone();
        Assert.That(NativeKeyEnumeratorContract.Match(source, 0x100000, out var calls), Is.True);
        Assert.That(calls.Length, Is.EqualTo(4));
        for (var index = 0; index < source.Length; index++)
        {
            var changed = (byte[])source.Clone(); changed[index] ^= 1;
            // A call displacement may change its independently checked target.
            var matched = NativeKeyEnumeratorContract.Match(changed, 0x100000, out var targets);
            if (matched) Assert.That(targets, Is.Not.EqualTo(calls));
        }
        Assert.That(NativeKeyEnumeratorContract.Match(source[..^1], 0x100000, out _), Is.False);
    }

    private sealed record Data(OpenGenericSharedMethodAnalysisContext Method, NativeKeyEnumeratorContract.Plan Plan, LocalVariable Storage,
        Instruction Increment, Instruction Stride, Instruction Hash, Instruction Key, Instruction Version, Block Null, Block Success, Block Count);

    private Data Fixture(bool loop = false)
    {
        var core = app.AssembliesByName["mscorlib"];
        var types = new[] { app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType };
        var enumType = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Collections.Generic.Dictionary`2+KeyCollection+Enumerator")!, types);
        var collection = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Collections.Generic.Dictionary`2+KeyCollection")!, types);
        var dictionaryType = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Collections.Generic.Dictionary`2")!, types);
        FieldAnalysisContext Field(GenericInstanceTypeAnalysisContext type, int offset) => GenericInstanceFieldLayout.FindFieldAtOffset(type, offset)!;
        MethodAnalysisContext Method(GenericInstanceTypeAnalysisContext type, string name) => new ConcreteGenericMethodAnalysisContext(
            type.GenericType.Methods.Single(method => method.Name == name), type.GenericArguments, []);
        var versionThrow = new PointerMethod(app.SystemTypes.SystemObjectType);
        var plan = new NativeKeyEnumeratorContract.Plan(enumType, dictionaryType, Field(enumType, 0), Field(enumType, 8), Field(enumType, 12), Field(enumType, 16),
            Field(dictionaryType, 32), Field(dictionaryType, 44), Field(dictionaryType, 24), Method(enumType, "MoveNext"), Method(enumType, "get_Current"), 0x1234);
        var locals = new List<LocalVariable>();
        LocalVariable Local(string name, TypeAnalysisContext? type = null, bool storage = false)
        { var local = new LocalVariable(name, new Register(null, name) { IsStorage = storage }, type); locals.Add(local); return local; }
        var keys = Local("keys", collection); keys.ParameterIndex = 0;
        var callbackType = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Action`1")!, [app.SystemTypes.SystemObjectType]);
        var callback = Local("callback", callbackType); callback.ParameterIndex = 1;
        var buffer = Local("native_stack_buffer_fixture", enumType, true);
        var storage = Local("native_stack_copy_fixture", enumType, true);
        var alias = Local("alias", new ByRefTypeAnalysisContext(enumType)); var dictionary = Local("dictionary", dictionaryType);
        var graph = new ISILControlFlowGraph([]); var ordinal = 0;
        Block Block() { var block = new Block { ID = graph.Blocks.Count }; graph.Blocks.Add(block); return block; }
        Instruction Add(Block block, OpCode code, params IOperand[] operands)
        { var instruction = new Instruction(ordinal++, code, operands.ToList()); block.Instructions.Add(instruction); return instruction; }
        void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        void Jump(Block a, Block b) { Add(a, OpCode.Jump, b); Edge(a, b); }
        void Branch(Block a, LocalVariable value, Block yes, Block no) { Add(a, OpCode.ConditionalJump, yes, value); Edge(a, no); Edge(a, yes); }
        LocalVariable Compare(Block block, IOperand a, IOperand b, int flag)
        { var result = Local("flag" + ordinal, app.SystemTypes.SystemBooleanType); Add(block, OpCode.IntegerCompareFlag, result, a, b, new Immediate(32), new Immediate(flag)); return result; }
        FieldReference Reference(FieldAnalysisContext field, LocalVariable receiver) => new(field, receiver, field.Offset);
        void Zero(Block block, LocalVariable input, Block yes, Block no)
        { var result = Local("zero" + ordinal, app.SystemTypes.SystemBooleanType); Add(block, OpCode.IntegerTestFlag, result, input, input, new Immediate(64), new Immediate(0)); Branch(block, result, yes, no); }
        var init = Block(); var start = Block(); var versions = Block(); var count = Block(); var entriesBlock = Block(); var bounds = Block(); var hashBlock = Block();
        var success = Block(); var empty = Block(); var done = Block(); var nullBlock = Block(); var invalid = Block(); var failed = Block(); var indexInit = Block();
        Edge(graph.EntryBlock, init);
        var producer = Add(init, OpCode.Call, Method(collection, "GetEnumerator"), alias, keys, new Immediate(0), new AddressOf(buffer)); producer.HasNativeReturnBuffer = true;
        Add(init, OpCode.Move, storage, buffer); Jump(init, start);
        Add(start, OpCode.Move, dictionary, Reference(plan.Owner, storage)); Zero(start, dictionary, nullBlock, versions);
        var version = Local("version", app.SystemTypes.SystemInt32Type); var versionLoad = Add(versions, OpCode.Move, version, Reference(plan.DictionaryVersion, dictionary));
        Branch(versions, Compare(versions, Reference(plan.Version, storage), version, 0), indexInit, failed);
        var index = Local("index", app.SystemTypes.SystemInt32Type); Add(indexInit, OpCode.Move, index, Reference(plan.Index, storage)); Jump(indexInit, count);
        var size = Local("count", app.SystemTypes.SystemInt32Type); Add(count, OpCode.Move, size, Reference(plan.Count, dictionary));
        Branch(count, Compare(count, index, size, 1), entriesBlock, empty);
        var entries = Local("entries", plan.Entries.FieldType); Add(entriesBlock, OpCode.Move, entries, Reference(plan.Entries, dictionary));
        var next = Local("next", app.SystemTypes.SystemInt32Type); var increment = Add(entriesBlock, OpCode.Add, next, index, new Immediate(1));
        Add(entriesBlock, OpCode.Move, Reference(plan.Index, storage), next); Zero(entriesBlock, entries, nullBlock, bounds);
        var signed = Local("signed", app.SystemTypes.SystemInt64Type); Add(bounds, OpCode.IntegerExtract, signed, index, new Immediate(32), new Immediate(0), new Immediate(1));
        var length = Local("length", app.SystemTypes.SystemInt32Type); Add(bounds, OpCode.Move, length, new ArrayLength(entries));
        Branch(bounds, Compare(bounds, signed, length, 1), hashBlock, invalid);
        var twice = Local("twice", app.SystemTypes.SystemInt64Type); Add(hashBlock, OpCode.Multiply, twice, signed, new Immediate(2));
        var three = Local("three", app.SystemTypes.SystemInt64Type); Add(hashBlock, OpCode.Add, three, signed, twice);
        var offset = Local("offset", app.SystemTypes.SystemInt64Type); var stride = Add(hashBlock, OpCode.Multiply, offset, three, new Immediate(8));
        var pointer = Local("pointer", app.SystemTypes.SystemInt64Type); Add(hashBlock, OpCode.Add, pointer, entries, offset);
        var hash = Local("hash", app.SystemTypes.SystemInt32Type); var hashLoad = Add(hashBlock, OpCode.Move, hash, new MemoryOperand(pointer, addend: 32) { WidthBits = 32 });
        var bridge = Block(); Branch(hashBlock, Compare(hashBlock, hash, new Immediate(0), 3), bridge, success);
        Add(bridge, OpCode.Move, index, next); Jump(bridge, count);
        var key = Local("key", app.SystemTypes.SystemObjectType); var keyLoad = Add(success, OpCode.Move, key, new MemoryOperand(pointer, addend: 40) { WidthBits = 64 });
        Add(success, OpCode.Move, Reference(plan.Current, storage), key);
        var current = Local("current", app.SystemTypes.SystemObjectType); Add(success, OpCode.Move, current, Reference(plan.Current, storage));
        if (loop) { var call = Add(success, OpCode.CallVoid, Method(callbackType, "Invoke"), callback, current); call.IsVirtualCall = true; Jump(success, start); }
        else { Add(success, OpCode.Return, current); Edge(success, graph.ExitBlock); }
        var end = Local("end", app.SystemTypes.SystemInt32Type); Add(empty, OpCode.Add, end, size, new Immediate(1));
        Add(empty, OpCode.Move, Reference(plan.Index, storage), end); Add(empty, OpCode.Move, Reference(plan.Current, storage), new Immediate(0)); Jump(empty, done);
        if (loop) Add(done, OpCode.Return); else Add(done, OpCode.Return, new Immediate(0)); Edge(done, graph.ExitBlock);
        Add(nullBlock, OpCode.Throw, core.GetTypeByFullName("System.NullReferenceException")!); Edge(nullBlock, graph.ExitBlock);
        Add(invalid, OpCode.Throw, core.GetTypeByFullName("System.IndexOutOfRangeException")!); Edge(invalid, graph.ExitBlock);
        Add(failed, OpCode.CallVoid, versionThrow); Edge(failed, graph.ExitBlock);
        foreach (var block in graph.Blocks) block.CalculateBlockType();
        var source = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", loop ? app.SystemTypes.SystemVoidType : app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, loop ? [collection, callbackType] : [collection]);
        var context = new OpenGenericSharedMethodAnalysisContext(source, 1) { Locals = locals, ParameterLocals = loop ? [keys, callback] : [keys], ControlFlowGraph = graph,
            Attributes = source.Attributes, ImplAttributes = source.ImplAttributes, Name = source.Name, ReturnType = source.ReturnType };
        context.PutExtraData("NativeStackReturnBufferProducers", new Dictionary<Instruction, string> { [producer] = buffer.Register.Name });
        return new(context, plan, storage, increment, stride, hashLoad, keyLoad, versionLoad, nullBlock, success, count);
    }

    private sealed class PointerMethod(TypeAnalysisContext owner) : InjectedMethodAnalysisContext(owner, "ThrowVersion", owner.AppContext.SystemTypes.SystemVoidType,
        MethodAttributes.Public | MethodAttributes.Static, []) { public override ulong UnderlyingPointer => 0x1234; }
}
