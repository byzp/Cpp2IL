using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Graphing;

public class FinalBranchTests
{
    [TestCase(OpCode.Jump)]
    [TestCase(OpCode.IndirectJump)]
    public void AResolvedFinalBranchHasOnlyItsActualTarget(OpCode opcode)
    {
        var start = new Instruction(0, OpCode.Move, new Register(null, "rax"), new Immediate(1));
        var branch = new Instruction(1, opcode, start);
        var graph = new ISILControlFlowGraph([start, branch]);
        var loop = graph.FindBlockByInstruction(branch)!;
        Assert.That(loop.Successors, Is.EqualTo(new[] { loop }));
        Assert.That(loop.Predecessors, Is.EquivalentTo(new[] { graph.EntryBlock, loop }));
        Assert.That(graph.ExitBlock.Predecessors, Is.Empty);
        graph.RemoveUnreachableBlocks();
        Assert.That(graph.Instructions, Is.EqualTo(new[] { start, branch }));
    }

    [Test]
    public void AFinalConditionalBranchRetainsBothTheTakenPathAndFallthroughExit()
    {
        var start = new Instruction(0, OpCode.Move, new Register(null, "rax"), new Immediate(1));
        var branch = new Instruction(1, OpCode.ConditionalJump, start, new Register(null, "zf"));
        var graph = new ISILControlFlowGraph([start, branch]);
        var loop = graph.FindBlockByInstruction(branch)!;
        Assert.That(loop.BlockType, Is.EqualTo(BlockType.TwoWay));
        Assert.That(loop.Successors, Is.EquivalentTo(new[] { loop, graph.ExitBlock }));
        Assert.That(graph.ExitBlock.Predecessors, Is.EqualTo(new[] { loop }));
        Assert.That(branch.Operands[0], Is.SameAs(loop));
    }

    [Test]
    public void SplittingTheBackwardTargetDoesNotAttachAnExitToTheBranchSuffix()
    {
        var prefix = new Instruction(0, OpCode.Move, new Register(null, "rcx"), new Immediate(1));
        var target = new Instruction(1, OpCode.Move, new Register(null, "rax"), new Immediate(2));
        var branch = new Instruction(2, OpCode.Jump, target);
        var graph = new ISILControlFlowGraph([prefix, target, branch]);
        var entry = graph.FindBlockByInstruction(prefix)!;
        var loop = graph.FindBlockByInstruction(branch)!;
        Assert.That(entry.Successors, Is.EqualTo(new[] { loop }));
        Assert.That(loop.Successors, Is.EqualTo(new[] { loop }));
        Assert.That(loop.Predecessors, Is.EquivalentTo(new[] { entry, loop }));
        Assert.That(graph.ExitBlock.Predecessors, Is.Empty);
        Assert.That(branch.Operands[0], Is.SameAs(loop));
    }

    [TestCase(OpCode.Jump)]
    [TestCase(OpCode.IndirectJump)]
    [TestCase(OpCode.ConditionalJump)]
    public void AnUnresolvedFinalBranchStillLeavesTheCurrentBody(OpCode opcode)
    {
        var branch = new Instruction(0, opcode, new Register(null, "rax"), new Register(null, "zf"));
        var graph = new ISILControlFlowGraph([branch]);
        var owner = graph.FindBlockByInstruction(branch)!;
        Assert.That(owner.Successors, Is.EqualTo(new[] { graph.ExitBlock }));
        Assert.That(graph.ExitBlock.Predecessors, Is.EqualTo(new[] { owner }));
    }
}
