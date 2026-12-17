using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Graphing;

public class NopRemovalTests
{
    [Test]
    public void CleanupKeepsReferencedNopsAndEveryBranchTargetIdentity()
    {
        var condition = new Register(null, "condition");
        var entryTarget = new Instruction(3, OpCode.Nop);
        var returnTarget = new Instruction(6, OpCode.Return);
        var branch = new Instruction(0, OpCode.ConditionalJump, entryTarget, condition);
        var jump = new Instruction(2, OpCode.Jump, returnTarget);
        var secondJump = new Instruction(5, OpCode.Jump, returnTarget);
        var unreferenced = new List<Instruction> { new(1, OpCode.Nop), new(4, OpCode.Nop) };
        var graph = new ISILControlFlowGraph([branch, unreferenced[0], jump, entryTarget, unreferenced[1], secondJump, returnTarget]);
        // The graph initially uses block targets. Later analysis can retain
        // direct instruction references; exercise those references explicitly.
        branch.SetOperand(0, entryTarget); jump.SetOperand(0, returnTarget); secondJump.SetOperand(0, returnTarget);
        var before = graph.Instructions;
        graph.RemoveNops();
        Assert.That(graph.Instructions, Does.Contain(entryTarget).And.Contain(returnTarget));
        foreach (var nop in unreferenced) Assert.That(graph.Instructions, Does.Not.Contain(nop));
        Assert.That(branch.Operands[0], Is.SameAs(entryTarget));
        Assert.That(jump.Operands[0], Is.SameAs(returnTarget));
        Assert.That(secondJump.Operands[0], Is.SameAs(returnTarget));
        graph.RemoveNops();
        Assert.That(graph.Instructions.Count, Is.EqualTo(before.Count - unreferenced.Count));
    }
}
