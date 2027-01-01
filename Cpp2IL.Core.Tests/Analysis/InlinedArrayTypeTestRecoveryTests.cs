using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Analysis;

public class InlinedArrayTypeTestRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    private static readonly InlinedIsInstRecovery.InlinedIsInstSignature Signature =
        new(0x1000, 0x2000, 0x3000, 0x133, 0x10, 0x114, 0x20, 0x2A, 0x13, 0x1E, 0x70, 0x28);

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, false)]
    [TestCase(false, true, true)]
    [TestCase(true, false, false)]
    [TestCase(true, false, true)]
    [TestCase(true, true, false)]
    [TestCase(true, true, true)]
    public void CompleteNativeDiamondsKeepActualArrayTypesIdentityAndFailures(bool checkedCast, bool copies, bool skipNull)
    {
        var fixture = Fixture(checkedCast, copies, skipNull);
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.True);
        Assert.That(fixture.Header.OpCode, Is.EqualTo(OpCode.GetType));
        Assert.That(fixture.Element.OpCode, Is.EqualTo(OpCode.GetElementType));
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.DynamicIsInst), Is.EqualTo(1));
        Assert.That(fixture.Context.ControlFlowGraph.Instructions.Any(instruction => instruction.IsCall), Is.False);
        Finish(fixture.Context);
        var methods = ObjectTypeTestRecoveryTests.Compile(fixture.Context);
        foreach (var method in methods)
        foreach (var array in new object[] { new object[1], new string[1], new Exception[1], new InvalidOperationException[1],
            new IEnumerable<string>[1], new List<string>[1], new string[1][], new object[1][] })
        foreach (var value in Values())
        {
            if (value == null && !skipNull) { Fault<NullReferenceException>(method, array, value); continue; }
            var matched = ((Array)array).GetType().GetElementType()!.IsInstanceOfType(value);
            if (checkedCast && value != null && !matched) Fault<ArrayTypeMismatchException>(method, array, value);
            else
            {
                object? actual;
                try { actual = method.Invoke(null, [array, value]); }
                catch (TargetInvocationException error)
                { throw new AssertionException($"{method.DeclaringType!.Assembly.GetName().Name}: {array.GetType()} / {value?.GetType()} / null={value == null}: {error.InnerException}"); }
                Assert.That(actual, Is.SameAs(matched ? value : null));
            }
        }
        foreach (var method in methods)
        {
            Fault<NullReferenceException>(method, null, new object());
            if (skipNull) Assert.That(method.Invoke(null, [null, null]), Is.Null);
            else Fault<NullReferenceException>(method, null, null);
        }
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void SeparatelyBoxedLiteralOperandsKeepTheirExactValueAndIdentity(bool checkedCast, bool copies)
    {
        var fixture = Fixture(checkedCast, copies, false, literal: true);
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.True);
        Finish(fixture.Context);
        foreach (var method in ObjectTypeTestRecoveryTests.Compile(fixture.Context))
        {
            Assert.That(method.Invoke(null, [new string[1], new object()]), Is.SameAs("literal"));
            Assert.That(method.Invoke(null, [new object[1], null]), Is.SameAs("literal"));
            if (checkedCast) Fault<ArrayTypeMismatchException>(method, new Exception[1], null);
            else Assert.That(method.Invoke(null, [new Exception[1], null]), Is.Null);
        }
    }

    [Test]
    public void LiteralValueProofDoesNotEquateDifferentConstantsOrRuntimeReferences()
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        Assert.That(MetadataValueProof.SameValue(new StringLiteral("literal"), new StringLiteral("literal"), definitions), Is.True);
        Assert.That(MetadataValueProof.SameValue(new StringLiteral("literal"), new StringLiteral("Literal"), definitions), Is.False);
        var runtime = new LocalVariable("runtime", new Register(null, "runtime"), app.SystemTypes.SystemStringType) { ParameterIndex = 0 };
        Assert.That(MetadataValueProof.SameValue(new StringLiteral("literal"), runtime, definitions), Is.False);
        definitions[runtime] = new Instruction(0, OpCode.Move, runtime, new StringLiteral("literal"));
        Assert.That(MetadataValueProof.SameValue(new StringLiteral("literal"), runtime, definitions), Is.True);
        definitions[runtime] = new Instruction(0, OpCode.Phi, runtime, new StringLiteral("literal"), new StringLiteral("literal"));
        Assert.That(MetadataValueProof.SameValue(new StringLiteral("literal"), runtime, definitions), Is.True);
        definitions[runtime].SetOperand(2, new StringLiteral("Literal"));
        Assert.That(MetadataValueProof.SameValue(new StringLiteral("literal"), runtime, definitions), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FixedClassDiamondsRetainTheirOriginalContract(bool checkedCast)
    {
        var fixture = Fixture(checkedCast, false, true, fixedTarget: true);
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.True);
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.IsInst), Is.True);
        Finish(fixture.Context);
        foreach (var method in ObjectTypeTestRecoveryTests.Compile(fixture.Context))
        foreach (var value in Values())
            if (checkedCast && value != null && value is not string) Fault<ArrayTypeMismatchException>(method, null, value);
            else Assert.That(method.Invoke(null, [null, value]), Is.SameAs(value as string));
    }

    [Test]
    public void AnUnusedQueryResultStillKeepsTheArrayHeaderFault()
    {
        var fixture = Fixture(false, true, false);
        fixture.Match.Instructions.Last().SetOperands(fixture.Context.ParameterLocals[1]);
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.True);
        Finish(fixture.Context);
        foreach (var method in ObjectTypeTestRecoveryTests.Compile(fixture.Context))
        {
            Fault<NullReferenceException>(method, null, new object());
            Fault<NullReferenceException>(method, new object[1], null);
            var value = new object(); Assert.That(method.Invoke(null, [new string[1], value]), Is.SameAs(value));
        }
    }

    [Test]
    public void RuntimeElementQueriesDoNotInitializeTheElementClass()
    {
        var fixture = Fixture(false, true, true);
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.True);
        Finish(fixture.Context);
        foreach (var method in ObjectTypeTestRecoveryTests.Compile(fixture.Context))
        {
            Assert.That(method.Invoke(null, [new DeferredInitialization[1], new object()]), Is.Null);
            Assert.That(InitializationMarker.Runs, Is.Zero);
        }
        Assert.That(typeof(DeferredInitialization).GetField(nameof(DeferredInitialization.Value))!.GetValue(null), Is.EqualTo(7));
        Assert.That(InitializationMarker.Runs, Is.EqualTo(1));
    }

    private static class InitializationMarker { internal static int Runs; }
    private sealed class DeferredInitialization
    {
        public static int Value;
        static DeferredInitialization() { InitializationMarker.Runs++; Value = 7; }
    }

    [TestCase("element offset")]
    [TestCase("element width")]
    [TestCase("header offset")]
    [TestCase("future element")]
    [TestCase("future header copy")]
    [TestCase("escaped pointer")]
    [TestCase("extra header use")]
    [TestCase("extra target use")]
    [TestCase("prefix side effect")]
    [TestCase("region side effect")]
    [TestCase("different type flags")]
    [TestCase("different object class")]
    [TestCase("different query target")]
    [TestCase("different query object")]
    [TestCase("different literal query object")]
    [TestCase("different query guid")]
    [TestCase("unexpected incoming edge")]
    [TestCase("native value")]
    [TestCase("not a vector")]
    public void IncompleteOrObservedNativeProtocolsRemainUnchanged(string mutation)
    {
        var fixture = Fixture(true, true, true, literal: mutation == "different literal query object");
        var graph = fixture.Context.ControlFlowGraph!;
        if (mutation is "element offset" or "element width" or "header offset")
        {
            var load = mutation == "header offset" ? fixture.Header : fixture.Element;
            var memory = (MemoryOperand)load.Operands[1];
            if (mutation == "element width") memory.WidthBits = 32; else memory.Addend += 8;
            load.SetOperand(1, memory);
        }
        if (mutation == "future element")
        { fixture.Assign.Instructions.Remove(fixture.Element); fixture.Assign.Instructions.Add(fixture.Element); }
        if (mutation == "future header copy")
        {
            var memory = (MemoryOperand)fixture.Element.Operands[1];
            var copy = fixture.Assign.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, memory.Base));
            fixture.Assign.Instructions.Remove(copy); fixture.Assign.Instructions.Insert(fixture.Assign.Instructions.IndexOf(fixture.Call), copy);
        }
        if (mutation == "escaped pointer") fixture.Assign.Instructions.Insert(0, new Instruction(-1, OpCode.Move,
            new LocalVariable("address", new Register(null, "address")), new AddressOf(fixture.Element.Destination!)));
        if (mutation is "extra header use" or "extra target use")
            fixture.Match.Instructions.Insert(0, new Instruction(-1, OpCode.Move, new LocalVariable("observed", new Register(null, "observed")),
                mutation == "extra header use" ? fixture.Header.Destination! : fixture.Element.Destination!));
        if (mutation == "prefix side effect") fixture.Assign.Instructions.Insert(fixture.Assign.Instructions.IndexOf(fixture.Call),
            new Instruction(-1, OpCode.CallVoid, new Immediate(0x4000)));
        if (mutation == "region side effect") fixture.TypeFlags.Instructions.Insert(0, new Instruction(-1, OpCode.CallVoid, new Immediate(0x4000)));
        if (mutation == "different type flags")
        {
            var load = fixture.TypeFlags.Instructions.First(); var memory = (MemoryOperand)load.Operands[1];
            memory.Base = fixture.Context.ParameterLocals[1]; load.SetOperand(1, memory);
        }
        if (mutation == "different object class") fixture.ObjectClass.Instructions.First().SetOperand(1,
            new MemoryOperand(addend: 0x3008) { WidthBits = 64 });
        if (mutation == "different query target") fixture.Query.SetOperand(0, new Immediate(0x2008));
        if (mutation == "different query object") fixture.Query.SetOperand(2, fixture.Context.ParameterLocals[0]);
        if (mutation == "different literal query object") fixture.Query.SetOperand(2, new StringLiteral("Literal"));
        if (mutation == "different query guid") fixture.Query.SetOperand(3, fixture.Element.Destination!);
        if (mutation == "unexpected incoming edge")
        { graph.EntryBlock.Successors.Add(fixture.TypeFlags); fixture.TypeFlags.Predecessors.Add(graph.EntryBlock); }
        if (mutation == "native value") fixture.Context.ParameterLocals[1].Type = app.SystemTypes.SystemIntPtrType;
        if (mutation == "not a vector") fixture.Context.ParameterLocals[0].Type = app.SystemTypes.SystemObjectType;
        var blocks = graph.Blocks.ToArray(); var instructions = graph.Instructions.Select(instruction => instruction.ToString()).ToArray();
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.False);
        Assert.That(graph.Blocks, Is.EqualTo(blocks)); Assert.That(graph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(instructions));
    }

    [TestCase(false, false, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, false)]
    [TestCase(false, true, true)]
    [TestCase(true, false, false)]
    [TestCase(true, false, true)]
    [TestCase(true, true, false)]
    [TestCase(true, true, true)]
    public void OwnedOpenTypeDiamondsPreserveBoxedIdentityAndCompleteFailurePaths(bool checkedCast, bool copies, bool constructed)
    {
        var fixture = OpenFixture(checkedCast, copies, constructed);
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.True);
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Any(instruction => instruction.IsCall), Is.False);
        Assert.That(fixture.Context.ControlFlowGraph.Instructions.Count(instruction => instruction.OpCode == OpCode.IsInst), Is.EqualTo(1));
        Finish(fixture.Context);
        foreach (var definition in ObjectTypeTestRecoveryTests.Compile(fixture.Context))
        foreach (var argument in new[] { typeof(string), typeof(int), typeof(int?), typeof(IEnumerable<string>), typeof(object) })
        foreach (var value in Values().Concat(new object?[] { new List<int>(), new List<object>(), new List<string>(), new List<int?>() }))
        {
            var method = definition.MakeGenericMethod(argument);
            var target = constructed ? typeof(List<>).MakeGenericType(argument) : argument;
            if (checkedCast && value != null && !target.IsInstanceOfType(value)) Fault<ArrayTypeMismatchException>(method, null, value);
            else Assert.That(method.Invoke(null, [null, value]), Is.SameAs(target.IsInstanceOfType(value) ? value : null),
                target.FullName + "/" + value?.GetType());
        }
    }

    [TestCase("ordinary context")]
    [TestCase("foreign target")]
    [TestCase("foreign flags")]
    [TestCase("different index")]
    [TestCase("different kind offset")]
    public void OpenTypeProofsRefuseUnownedOrInconsistentMetadata(string reason)
    {
        var fixture = OpenFixture(true, true, false);
        if (reason == "ordinary context") fixture = fixture with { Context = ((OpenGenericSharedMethodAnalysisContext)fixture.Context).OpenDefinition };
        if (reason is "foreign target" or "foreign flags" or "different index")
        {
            var owner = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Foreign", app.SystemTypes.SystemObjectType,
                MethodAttributes.Public | MethodAttributes.Static, []);
            var gp = new GenericParameterTypeAnalysisContext("T", reason == "different index" ? 1 : 0,
                LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None,
                reason == "different index" ? ((OpenGenericSharedMethodAnalysisContext)fixture.Context).OpenDefinition : owner);
            if (reason == "different index") ((OpenGenericSharedMethodAnalysisContext)fixture.Context).OpenDefinition.GenericParameters.Add(gp);
            var metadata = new RuntimeClassTypeAnalysisContext(gp, gp.DeclaringAssembly);
            if (reason == "foreign target") fixture.Call.SetOperand(2, metadata);
            else
            {
                var instruction = fixture.TypeFlags.Instructions.First();
                var memory = (MemoryOperand)instruction.Operands[1]; memory.Base = metadata; instruction.SetOperand(1, memory);
            }
        }
        if (reason == "different kind offset")
        {
            var load = fixture.Context.ControlFlowGraph!.Instructions.Single(instruction => instruction is { OpCode: OpCode.Move,
                Operands: [_, MemoryOperand { Addend: 0x2A }] });
            var memory = (MemoryOperand)load.Operands[1]; memory.Addend++; load.SetOperand(1, memory);
        }
        var graph = fixture.Context.ControlFlowGraph!;
        var before = graph.Instructions.Select(instruction => instruction.ToString()).ToArray();
        Assert.That(InlinedIsInstRecovery.Run(fixture.Context, Signature), Is.False);
        Assert.That(graph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before));
    }

    private Data OpenFixture(bool checkedCast, bool copies, bool constructed)
    {
        var fixture = Fixture(checkedCast, false, true, fixedTarget: true);
        var gp = new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            GenericParameterAttributes.None, fixture.Context);
        fixture.Context.GenericParameters.Add(gp);
        TypeAnalysisContext target = constructed
            ? new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!, [gp]) : gp;
        IOperand token = new RuntimeClassTypeAnalysisContext(target, target.DeclaringAssembly);
        if (copies)
        {
            var copy = new LocalVariable("targetCopy", new Register(null, "targetCopy")); fixture.Context.Locals.Add(copy);
            fixture.Assign.Instructions.Insert(0, new Instruction(-1, OpCode.Move, copy, token)); token = copy;
        }
        foreach (var instruction in fixture.Context.ControlFlowGraph!.Instructions)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (ReferenceEquals(operand, app.SystemTypes.SystemStringType)) instruction.SetOperand(index, token);
            else if (operand is MemoryOperand memory && ReferenceEquals(memory.Base, app.SystemTypes.SystemStringType))
            { memory.Base = token; instruction.SetOperand(index, memory); }
        }
        var shared = new OpenGenericSharedMethodAnalysisContext(fixture.Context, 1) { Locals = fixture.Context.Locals,
            ParameterLocals = fixture.Context.ParameterLocals, ControlFlowGraph = fixture.Context.ControlFlowGraph,
            Attributes = fixture.Context.Attributes, ImplAttributes = fixture.Context.ImplAttributes, Name = fixture.Context.Name,
            ReturnType = fixture.Context.ReturnType };
        return fixture with { Context = shared };
    }

    private sealed record Data(MethodAnalysisContext Context, Instruction Header, Instruction Element, Instruction Call, Instruction Query,
        Block Assign, Block TypeFlags, Block ObjectClass, Block Match);

    private Data Fixture(bool checkedCast, bool copies, bool skipNull, bool fixedTarget = false, bool literal = false)
    {
        var arrayType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType);
        var locals = new List<LocalVariable>();
        LocalVariable Local(string name, TypeAnalysisContext? type = null)
        { var value = new LocalVariable(name, new Register(null, name), type); locals.Add(value); return value; }
        var array = Local("array", arrayType); array.ParameterIndex = 0;
        var value = Local("value", app.SystemTypes.SystemObjectType); value.ParameterIndex = 1;
        var arrayClass = Local("arrayClass", new RuntimeClassTypeAnalysisContext(arrayType, arrayType.DeclaringAssembly));
        var element = Local("element", app.SystemTypes.SystemTypeType);
        var objectClass = Local("valueClass", new RuntimeClassTypeAnalysisContext(app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType.DeclaringAssembly));
        var assignResult = Local("assignResult", app.SystemTypes.SystemBooleanType); var queryResult = Local("queryResult");
        var kind = Local("kind"); var interop = Local("interop"); var guid = Local("guid");
        var objectSlot = Local("objectSlot"); var trueValue = Local("trueValue", app.SystemTypes.SystemObjectType);
        var falseValue = Local("falseValue", app.SystemTypes.SystemObjectType); var joined = Local("joined", app.SystemTypes.SystemObjectType);
        var graph = new ISILControlFlowGraph([]); var next = 0;
        Block Block() { var block = new Block { ID = graph.Blocks.Count }; graph.Blocks.Add(block); return block; }
        Instruction Add(Block block, OpCode opcode, params IOperand[] operands)
        { var instruction = new Instruction(next++, opcode, operands.ToList()); block.Instructions.Add(instruction); return instruction; }
        void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        void Jump(Block from, Block to) { Add(from, OpCode.Jump, to); Edge(from, to); }
        void Branch(Block block, LocalVariable condition, Block yes, Block no)
        { Add(block, OpCode.ConditionalJump, yes, condition); Edge(block, no); Edge(block, yes); }
        void Zero(Block block, IOperand tested, int width, Block yes, Block no)
        { var flag = Local("zero" + next, app.SystemTypes.SystemBooleanType); Add(block, OpCode.IntegerTestFlag, flag, tested, tested, new Immediate(width), new Immediate(0)); Branch(block, flag, yes, no); }
        void ByteEqual(Block block, IOperand tested, byte constant, Block yes, Block no)
        { var flag = Local("equal" + next, app.SystemTypes.SystemBooleanType); Add(block, OpCode.IntegerCompareFlag, flag, tested, new Immediate(constant), new Immediate(8), new Immediate(0)); Branch(block, flag, yes, no); }
        void Mask(Block block, IOperand source, byte mask, Block zero, Block nonzero)
        { var bits = Local("bits" + next); Add(block, OpCode.Move, bits, source); var flag = Local("mask" + next, app.SystemTypes.SystemBooleanType); Add(block, OpCode.IntegerTestFlag, flag, bits, new Immediate(mask), new Immediate(8), new Immediate(0)); Branch(block, flag, zero, nonzero); }
        var assign = Block(); var imported = Block(); var typeFlags = Block(); var varType = Block(); var mvar = Block();
        var interopBlock = Block(); var guidBlock = Block(); var queryBlock = Block(); var objectBlock = Block();
        var trueBlock = Block(); var falseBlock = Block(); var join = Block(); var fail = Block();
        var match = checkedCast ? Block() : join; var fast = checkedCast ? match : Block(); var com = checkedCast ? match : Block();
        var header = new Instruction(-1, OpCode.Move, arrayClass, new MemoryOperand(array) { WidthBits = 64 });
        var elementRead = new Instruction(-1, OpCode.Move, element, new MemoryOperand(arrayClass, addend: 64) { WidthBits = 64 });
        IOperand target = app.SystemTypes.SystemStringType;
        if (literal) Add(assign, OpCode.Move, value, new StringLiteral("literal"));
        if (!fixedTarget)
        {
            assign.Instructions.Add(header);
            if (copies)
            {
                var copy = Local("copiedClass", arrayClass.Type); Add(assign, OpCode.Move, copy, arrayClass);
                var memory = (MemoryOperand)elementRead.Operands[1]; memory.Base = copy; elementRead.SetOperand(1, memory);
            }
            assign.Instructions.Add(elementRead); target = element;
            if (copies) { var copy = Local("copiedElement", app.SystemTypes.SystemTypeType); Add(assign, OpCode.Move, copy, element); target = copy; }
        }
        Add(assign, OpCode.Move, objectClass, new MemoryOperand(value) { WidthBits = 64 });
        var call = Add(assign, OpCode.Call, new Immediate((long)Signature.IsAssignableFromVa), assignResult, target, objectClass);
        call.NativeArgumentRegisters = ["rcx", "rdx"];
        Zero(assign, assignResult, 8, imported, fast);
        Mask(imported, new MemoryOperand(objectClass, addend: Signature.ImportFlagsOffset) { WidthBits = 8 }, Signature.ImportFlagsMask, fail, typeFlags);
        Mask(typeFlags, new MemoryOperand(target, addend: Signature.TypeFlagsOffset) { WidthBits = 8 }, Signature.InterfaceFlagMask, varType, interopBlock);
        Add(varType, OpCode.Move, kind, new MemoryOperand(target, addend: Signature.ByvalTypeOffset) { WidthBits = 8 });
        ByteEqual(varType, kind, Signature.VarTypeCode, interopBlock, mvar); ByteEqual(mvar, kind, Signature.MVarTypeCode, interopBlock, objectBlock);
        Add(interopBlock, OpCode.Move, interop, new MemoryOperand(target, addend: Signature.InteropDataOffset) { WidthBits = 64 });
        Zero(interopBlock, interop, 64, objectBlock, guidBlock);
        Add(guidBlock, OpCode.Move, guid, new MemoryOperand(interop, addend: Signature.GuidOffset) { WidthBits = 64 });
        Zero(guidBlock, guid, 64, objectBlock, queryBlock);
        var query = Add(queryBlock, OpCode.Call, new Immediate((long)Signature.ComQueryInterfaceVa), queryResult,
            literal ? new StringLiteral("literal") : value, guid);
        query.NativeArgumentRegisters = ["rcx", "rdx"]; Zero(queryBlock, queryResult, 64, objectBlock, com);
        Add(objectBlock, OpCode.Move, objectSlot, new MemoryOperand(addend: (long)Signature.ObjectClassSlotVa) { WidthBits = 64 });
        var objectEqual = Local("objectEqual", app.SystemTypes.SystemBooleanType);
        Add(objectBlock, OpCode.IntegerCompareFlag, objectEqual, target, objectSlot, new Immediate(64), new Immediate(0));
        Branch(objectBlock, objectEqual, trueBlock, falseBlock);
        Add(trueBlock, OpCode.Move, trueValue, literal ? new StringLiteral("literal") : value); Jump(trueBlock, join);
        Add(falseBlock, OpCode.Move, falseValue, new Immediate(0)); Jump(falseBlock, join);
        if (checkedCast)
        {
            Add(join, OpCode.Phi, joined, trueValue, falseValue); Zero(join, joined, 64, fail, match);
            Add(fail, OpCode.Throw, app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ArrayTypeMismatchException")!); Edge(fail, graph.ExitBlock);
            Add(match, OpCode.Return, value); Edge(match, graph.ExitBlock);
        }
        else
        {
            var fastValue = Local("fastValue", app.SystemTypes.SystemObjectType); var comValue = Local("comValue", app.SystemTypes.SystemObjectType);
            var failedValue = Local("failedValue", app.SystemTypes.SystemObjectType);
            Add(fast, OpCode.Move, fastValue, value); Jump(fast, join); Add(com, OpCode.Move, comValue, value); Jump(com, join);
            Add(fail, OpCode.Move, failedValue, new Immediate(0)); Jump(fail, join);
            Add(join, OpCode.Phi, joined, trueValue, falseValue, fastValue, comValue, failedValue);
            Add(join, OpCode.Return, joined); Edge(join, graph.ExitBlock);
        }
        if (skipNull)
        {
            var guard = Block(); var nullReturn = Block(); Edge(graph.EntryBlock, guard);
            graph.Blocks.Remove(guard); graph.Blocks.Insert(2, guard);
            Zero(guard, value, 64, nullReturn, assign); Add(nullReturn, OpCode.Return, new Immediate(0)); Edge(nullReturn, graph.ExitBlock);
        }
        else Edge(graph.EntryBlock, assign);
        foreach (var block in graph.Blocks.Where(block => block != graph.EntryBlock && block != graph.ExitBlock)) block.CalculateBlockType();
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Test", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, [arrayType, app.SystemTypes.SystemObjectType])
        { Locals = locals, ParameterLocals = [array, value], ControlFlowGraph = graph };
        return new(context, header, elementRead, call, query, assign, typeFlags, objectBlock, match);
    }

    private static void Finish(MethodAnalysisContext context)
    { SsaSimplifier.Run(context); SsaForm.Remove(context); DeadCodeEliminator.Run(context); }
    private static object?[] Values() => [null, new object(), new string(['x']), new Exception("original"), new InvalidOperationException("original"),
        42, new List<string>(), new List<object>(), new[] { "x" }, new object[1], new int[1]];
    private static void Fault<T>(MethodInfo method, object? array, object? value) where T : Exception =>
        Assert.That(() => method.Invoke(null, [array, value]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<T>());
}
