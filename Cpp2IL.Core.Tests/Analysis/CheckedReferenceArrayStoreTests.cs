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

public class CheckedReferenceArrayStoreTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("int32")]
    [TestCase("sign32")]
    [TestCase("zero32")]
    [TestCase("insert32")]
    [TestCase("copy64")]
    public void SuccessfulTypeOrNullEdgesPermitTheOriginalStoreAndPreserveFailures(string indexKind)
    {
        var (context, store) = Context(indexKind);
        Assert.That(Recover(context, store), Is.True);
        foreach (var method in NativeArrayHelperTests.Compile(context))
        foreach (var covariant in new[] { false, true })
        foreach (var value in new object?[] { null, new string(['a']), new object(), 42 })
        {
            object[] array = covariant ? new string[2] : new object[2];
            var index = Index(indexKind, 1);
            if (covariant && value != null && value is not string)
            {
                Fault<ArrayTypeMismatchException>(method, array, index, value);
                Assert.That(array, Is.All.Null);
            }
            else
            {
                Assert.That(method.Invoke(null, [array, index, value]), Is.SameAs(value));
                Assert.That(array[1], Is.SameAs(value));
            }
            Fault<IndexOutOfRangeException>(method, new string[2], Index(indexKind, -1), "a");
            Fault<IndexOutOfRangeException>(method, new string[2], Index(indexKind, 2), "a");
            Fault<NullReferenceException>(method, null, index, value);
            // The caller's original type test precedes the helper's bounds check.
            Fault<ArrayTypeMismatchException>(method, new string[2], Index(indexKind, -1), new object());
        }
    }

    [TestCase("wide-index")]
    [TestCase("different-array")]
    [TestCase("different-value")]
    [TestCase("unguarded-edge")]
    [TestCase("escaped-value")]
    [TestCase("multiple-values")]
    [TestCase("numeric-value")]
    [TestCase("static-type-test")]
    [TestCase("late-index")]
    [TestCase("escaped-index")]
    public void MissingIdentityOrIncomingPathProofDoesNotAddACovarianceCheck(string mutation)
    {
        var (context, store) = Context(mutation == "wide-index" ? "wide" : mutation is "late-index" or "escaped-index" ? "sign32" : "int32");
        var graph = context.ControlFlowGraph!;
        if (mutation is "different-array" or "different-value")
        {
            var original = context.ParameterLocals[mutation == "different-array" ? 0 : 2];
            var other = new LocalVariable("other", new Register(null, "other"), original.Type) { ParameterIndex = 3 };
            var instruction = graph.Instructions.Single(i => i.OpCode == (mutation == "different-array" ? OpCode.GetType : OpCode.DynamicIsInst));
            instruction.SetOperand(mutation == "different-array" ? 1 : 2, other);
        }
        if (mutation == "unguarded-edge")
        {
            var guard = graph.Instructions.Last(i => i.OpCode == OpCode.ConditionalJump);
            guard.OpCode = OpCode.Jump; guard.SetOperands(graph.FindBlockByInstruction(store)!);
        }
        if (mutation == "escaped-value")
            graph.EntryBlock.Instructions.Add(new Instruction(20, OpCode.Move, new LocalVariable("address", new Register(null, "address")), new AddressOf(context.ParameterLocals[2])));
        if (mutation == "multiple-values")
        {
            graph.EntryBlock.Instructions.Add(new Instruction(20, OpCode.Move, context.ParameterLocals[2], new Immediate(0)));
            graph.EntryBlock.Instructions.Add(new Instruction(21, OpCode.Move, context.ParameterLocals[2], new StringLiteral("changed")));
        }
        if (mutation == "numeric-value") context.ParameterLocals[2].Type = app.SystemTypes.SystemInt64Type;
        if (mutation == "static-type-test")
        {
            var test = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.DynamicIsInst);
            test.OpCode = OpCode.IsInst; test.SetOperand(1, app.SystemTypes.SystemObjectType);
        }
        if (mutation == "late-index")
        {
            var definition = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.IntegerExtract);
            graph.FindBlockByInstruction(definition)!.Instructions.Remove(definition);
            var block = graph.FindBlockByInstruction(store)!;
            block.Instructions.Insert(block.Instructions.IndexOf(store) + 1, definition);
        }
        if (mutation == "escaped-index")
            graph.EntryBlock.Instructions.Add(new Instruction(20, OpCode.Move, new LocalVariable("address", new Register(null, "address")), new AddressOf(store.Operands[3])));
        Assert.That(Recover(context, store), Is.False);
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Call));
    }

    private bool Recover(MethodAnalysisContext context, Instruction store) => NativeArrayHelperRecovery.RecoverCall(context, store,
        NativeArrayHelperRecovery.MatchBody(NativeArrayHelperTests.StoreReference, 0x1000)!);

    private (MethodAnalysisContext Context, Instruction Store) Context(string indexKind)
    {
        var arrayType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType);
        var array = new LocalVariable("array", new Register(null, "array"), arrayType) { ParameterIndex = 0 };
        var indexType = indexKind == "int32" ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type;
        var inputIndex = new LocalVariable("index", new Register(null, "index"), indexType) { ParameterIndex = 1 };
        var value = new LocalVariable("value", new Register(null, "value"), app.SystemTypes.SystemObjectType) { ParameterIndex = 2 };
        var type = new LocalVariable("type", new Register(null, "type"), app.SystemTypes.SystemTypeType);
        var element = new LocalVariable("element", new Register(null, "element"), app.SystemTypes.SystemTypeType);
        var accepted = new LocalVariable("accepted", new Register(null, "accepted"), app.SystemTypes.SystemObjectType);
        var isNull = new LocalVariable("isNull", new Register(null, "isNull"), app.SystemTypes.SystemBooleanType);
        var rejected = new LocalVariable("rejected", new Register(null, "rejected"), app.SystemTypes.SystemBooleanType);
        var scratch = new LocalVariable("scratch", new Register(null, "scratch"));
        var index = new LocalVariable("narrowIndex", new Register(null, "narrowIndex"), app.SystemTypes.SystemInt64Type);
        var copy = new LocalVariable("copiedIndex", new Register(null, "copiedIndex"), app.SystemTypes.SystemInt64Type);
        var locals = new List<LocalVariable> { array, inputIndex, value, type, element, accepted, isNull, rejected, scratch, index, copy };
        var list = new List<Instruction>();
        IOperand storeIndex = inputIndex;
        if (indexKind is not "int32" and not "wide")
        {
            list.Add(indexKind == "insert32" ? new Instruction(0, OpCode.IntegerInsert, index, new Immediate(-1), inputIndex, new Immediate(32), new Immediate(0))
                : new Instruction(0, OpCode.IntegerExtract, index, inputIndex, new Immediate(32), new Immediate(0), new Immediate(indexKind == "zero32" ? 0 : 1)));
            storeIndex = index;
            if (indexKind == "copy64")
            { list.Add(new Instruction(1, OpCode.IntegerInsert, copy, new Immediate(-1), index, new Immediate(64), new Immediate(0))); storeIndex = copy; }
        }
        var store = new Instruction(8, OpCode.Call, new Immediate(0x1000), scratch, array, storeIndex, value);
        var failure = new Instruction(10, OpCode.Throw, app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ArrayTypeMismatchException")!);
        list.AddRange([
            new Instruction(1, OpCode.CheckEqual, isNull, value, new Immediate(0)),
            new Instruction(2, OpCode.ConditionalJump, store, isNull),
            new Instruction(3, OpCode.GetType, type, array),
            new Instruction(4, OpCode.GetElementType, element, type),
            new Instruction(5, OpCode.DynamicIsInst, accepted, element, value),
            new Instruction(6, OpCode.CheckEqual, rejected, accepted, new Immediate(0)),
            new Instruction(7, OpCode.ConditionalJump, failure, rejected), store,
            new Instruction(9, OpCode.Return, new ArrayAccess(array, storeIndex)), failure]);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, [arrayType, indexType, app.SystemTypes.SystemObjectType])
        { Locals = locals, ParameterLocals = [array, inputIndex, value], ControlFlowGraph = new ISILControlFlowGraph(list) };
        return (context, store);
    }

    private static object Index(string kind, int value) => kind == "int32" ? (object)value : (long)value;
    private static void Fault<T>(MethodInfo method, object? array, object index, object? value) where T : Exception =>
        Assert.That(() => method.Invoke(null, [array, index, value]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<T>());
}
