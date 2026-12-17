using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Analysis;

public class DynamicArrayTypeTestRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CovariantArrayTestsUseTheirActualElementTypeAndKeepObjectIdentity(bool copies)
    {
        var (context, header, element, call) = Context(copies);
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(header.OpCode, Is.EqualTo(OpCode.GetType));
        Assert.That(element.OpCode, Is.EqualTo(OpCode.GetElementType));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.DynamicIsInst));
        DeadCodeEliminator.Run(context);
        foreach (var method in ObjectTypeTestRecoveryTests.Compile(context))
        foreach (var array in Arrays())
        foreach (var value in Values())
        {
            var expected = array.GetType().GetElementType()!.IsInstanceOfType(value) ? value : null;
            Assert.That(method.Invoke(null, [array, value]), Is.SameAs(expected), $"{array.GetType()}: {value?.GetType()}");
        }
    }

    [Test]
    public void AnUnusedResultKeepsTheOriginalNullArrayFailure()
    {
        var (context, header, _, _) = Context(false);
        context.ControlFlowGraph!.Instructions.Last(instruction => instruction.OpCode == OpCode.Return).SetOperands(context.ParameterLocals[1]);
        LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context);
        Assert.That(header.OpCode, Is.EqualTo(OpCode.GetType));
        foreach (var method in ObjectTypeTestRecoveryTests.Compile(context))
        {
            Assert.That(() => method.Invoke(null, [null, new object()]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
            Assert.That(() => method.Invoke(null, [null, null]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
        }
    }

    [Test]
    public void AnOriginalNullValueBranchStillSkipsTheArrayHeaderRead()
    {
        var (context, header, element, call) = Context(false);
        var condition = new LocalVariable("isNull", new Register(null, "condition"), app.SystemTypes.SystemBooleanType);
        context.Locals!.Add(condition);
        var returnNull = new Instruction(7, OpCode.Return, new Immediate(0));
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(5, OpCode.CheckEqual, condition, context.ParameterLocals[1], new Immediate(0)),
            new Instruction(6, OpCode.ConditionalJump, returnNull, condition), header, element, call,
            new Instruction(4, OpCode.Return, call.Destination!), returnNull]);
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.DynamicIsInst));
        foreach (var method in ObjectTypeTestRecoveryTests.Compile(context))
        {
            Assert.That(method.Invoke(null, [null, null]), Is.Null);
            Assert.That(() => method.Invoke(null, [null, new object()]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
        }
    }

    [TestCase("offset")]
    [TestCase("width")]
    [TestCase("extra-reader")]
    [TestCase("not-array")]
    [TestCase("native-value")]
    [TestCase("generic-value")]
    [TestCase("multiple-target-definitions")]
    public void UnprovenNativePointerChainsRemainUnchanged(string mutation)
    {
        var (context, header, element, call) = Context(false);
        if (mutation is "offset" or "width")
        {
            var memory = (MemoryOperand)element.Operands[1];
            if (mutation == "offset") memory.Addend += 8;
            else memory.WidthBits = 32;
            element.SetOperand(1, memory);
        }
        if (mutation == "extra-reader")
            context.ControlFlowGraph!.Instructions.Last().SetOperands(header.Destination!);
        if (mutation == "not-array") context.ParameterLocals[0].Type = app.SystemTypes.SystemObjectType;
        if (mutation == "native-value") context.ParameterLocals[1].Type = app.SystemTypes.SystemIntPtrType;
        if (mutation == "generic-value")
            context.ParameterLocals[1].Type = new GenericParameterTypeAnalysisContext("T", 0,
                LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, context);
        if (mutation == "multiple-target-definitions")
        {
            var block = context.ControlFlowGraph!.Blocks.Single(candidate => candidate.Instructions.Contains(element));
            block.Instructions.Insert(block.Instructions.IndexOf(element), new Instruction(10, OpCode.Move, element.Destination!, new Immediate(0)));
        }
        DynamicArrayTypeTestRecovery.Run(context);
        Assert.That(header.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(element.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
    }

    private (MethodAnalysisContext Context, Instruction Header, Instruction Element, Instruction Call) Context(bool copies)
    {
        var arrayType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType);
        var array = new LocalVariable("array", new Register(null, "array"), arrayType) { ParameterIndex = 0 };
        var value = new LocalVariable("value", new Register(null, "value"), app.SystemTypes.SystemObjectType) { ParameterIndex = 1 };
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(arrayType, arrayType.DeclaringAssembly));
        var element = new LocalVariable("element", new Register(null, "element"));
        var copied = new LocalVariable("copied", new Register(null, "copied"));
        var result = new LocalVariable("result", new Register(null, "result"));
        var pointerSize = app.Binary.PointerSizeBytes;
        var headerRead = new Instruction(0, OpCode.Move, klass, new MemoryOperand(array) { WidthBits = pointerSize * 8 });
        var elementRead = new Instruction(1, OpCode.Move, element, new MemoryOperand(klass, addend: pointerSize * 8) { WidthBits = pointerSize * 8 });
        var call = new Instruction(3, OpCode.Call, new StringLiteral(nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst)), result, value, copies ? copied : element);
        var instructions = new List<Instruction> { headerRead, elementRead };
        if (copies) instructions.Add(new Instruction(2, OpCode.Move, copied, element));
        instructions.Add(call); instructions.Add(new Instruction(4, OpCode.Return, result));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Test", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, [arrayType, app.SystemTypes.SystemObjectType])
        {
            Locals = [array, value, klass, element, copied, result], ParameterLocals = [array, value],
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
        };
        return (context, headerRead, elementRead, call);
    }

    private static object[][] Arrays() => [new object[1], new string[1], new Exception[1], new InvalidOperationException[1],
        new IEnumerable<string>[1], new List<string>[1], new string[1][], new object[1][]];
    private static object?[] Values() => [null, new object(), new string(['x']), new Exception(), new InvalidOperationException(),
        42, new List<string>(), new List<object>(), new[] { "x" }, new object[1], new int[1]];
}
