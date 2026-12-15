using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class MetadataGuardPreservationTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false, false, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, false)]
    [TestCase(false, true, true)]
    [TestCase(true, false, false)]
    [TestCase(true, false, true)]
    [TestCase(true, true, false)]
    [TestCase(true, true, true)]
    public void MetadataPublicationAndItsConditionalEffectsAreNotDisposable(bool rgctx, bool capturedFlag, bool observedResult)
    {
        var context = Context();
        var flag = new LocalVariable("flag", new Register(null, "flag"));
        var condition = new LocalVariable("condition", new Register(null, "condition"));
        var result = new LocalVariable("result", new Register(null, "rax"));
        var info = new LocalVariable("method", new Register(null, "method"),
            new RuntimeMethodInfoAnalysisContext(context, context.DeclaringType!.DeclaringAssembly));
        var read = rgctx ? new MemoryOperand(info, addend: app.Binary.is32Bit ? 0x1c : 0x38)
            : new MemoryOperand(addend: 0x12345678) { WidthBits = 8 };
        var merge = new Instruction(6, OpCode.Return, observedResult ? result : new Immediate(7));
        var call = new Instruction(3, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"), result, new Immediate(0x87654321));
        var store = new Instruction(4, OpCode.Move, new MemoryOperand(addend: 0x12345678) { WidthBits = 8 }, new Immediate(1));
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, flag, read),
            new Instruction(1, OpCode.CheckNotEqual, condition, capturedFlag ? flag : read, new Immediate(0)),
            new Instruction(2, OpCode.ConditionalJump, merge, condition),
            call, store, new Instruction(5, OpCode.Jump, merge), merge,
        ]);
        AssertUnchanged(context, rgctx);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(call).And.Contain(store));
    }

    [TestCase("il2cpp_codegen_initialize_runtime_metadata", 0x11111111, 1)]
    [TestCase("il2cpp_codegen_initialize_method", 0x11111111, 1)]
    [TestCase("il2cpp_codegen_initialize_runtime_metadata", 0x22222222, 1)]
    [TestCase("il2cpp_codegen_initialize_runtime_metadata", 0x11111111, 99)]
    public void AnInitializerNameCannotAuthorizeDeletingAnArbitraryGuardOrStore(string name, long address, long value)
    {
        var context = Context();
        var condition = new LocalVariable("applicationCondition", new Register(null, "condition"));
        var merge = new Instruction(4, OpCode.Return, new Immediate(3));
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.ConditionalJump, merge, condition),
            new Instruction(1, OpCode.CallVoid, new StringLiteral(name), new Immediate(17)),
            new Instruction(2, OpCode.Move, new MemoryOperand(addend: address), new Immediate(value)),
            new Instruction(3, OpCode.Jump, merge), merge,
        ]);
        AssertUnchanged(context, false);
    }

    [Test]
    public void RegionValuesAndUnequalMergeInputsMustRemainOnTheirOriginalEdges()
    {
        var context = Context();
        var condition = new LocalVariable("condition", new Register(null, "condition"));
        var result = new LocalVariable("result", new Register(null, "rax"));
        var returned = new LocalVariable("returned", new Register(null, "returned"));
        var phi = new Instruction(4, OpCode.Phi, returned, new Immediate(7), result);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.ConditionalJump, phi, condition),
            new Instruction(1, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_method"), result, new Immediate(17)),
            new Instruction(2, OpCode.Move, new MemoryOperand(addend: 0x12345678), new Immediate(1)),
            new Instruction(3, OpCode.Jump, phi), phi, new Instruction(5, OpCode.Return, returned),
        ]);
        AssertUnchanged(context, false);
        Assert.That(phi.Operands.Count, Is.EqualTo(3));
    }

    private static void AssertUnchanged(MethodAnalysisContext context, bool rgctx)
    {
        var cfg = context.ControlFlowGraph!;
        var blocks = cfg.Blocks.ToArray();
        var instructions = cfg.Instructions.ToArray();
        var opcodes = instructions.Select(i => i.OpCode).ToArray();
        var operands = instructions.Select(i => i.Operands.ToArray()).ToArray();
        var successors = blocks.Select(b => b.Successors.ToArray()).ToArray();
        var predecessors = blocks.Select(b => b.Predecessors.ToArray()).ToArray();
        if (rgctx) MetadataInitGuardRemover.RunRgctx(context);
        else
        {
            MetadataInitGuardRemover.Run(context);
            MetadataInitGuardRemover.Run(cfg, 0x135);
        }
        Assert.That(cfg.Blocks, Is.EqualTo(blocks));
        Assert.That(cfg.Instructions, Is.EqualTo(instructions));
        for (var index = 0; index < instructions.Length; index++)
        {
            Assert.That(instructions[index].OpCode, Is.EqualTo(opcodes[index]));
            Assert.That(instructions[index].Operands, Is.EqualTo(operands[index]));
        }
        for (var index = 0; index < blocks.Length; index++)
        {
            Assert.That(blocks[index].Successors, Is.EqualTo(successors[index]));
            Assert.That(blocks[index].Predecessors, Is.EqualTo(predecessors[index]));
        }
    }

    private MethodAnalysisContext Context() => new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
        app.SystemTypes.SystemInt32Type, MethodAttributes.Static, []);
}
