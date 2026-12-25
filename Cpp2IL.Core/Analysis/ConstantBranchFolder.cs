using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public static class ConstantBranchFolder
{
    public static void Run(MethodAnalysisContext method)
    {
        if (Run(method.ControlFlowGraph!))
            method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph!);
    }

    public static bool Run(ISILControlFlowGraph graph)
    {
        // Phi inputs are indexed by the predecessor list. Do not edit a graph
        // whose alignment is already unknown (normal late recovery has no phis).
        if (graph.Blocks.Any(block => block.Instructions.Any(instruction => instruction.OpCode == OpCode.Phi
                && instruction.Operands.Count != block.Predecessors.Count + 1)))
            return false;

        var changed = false;

        foreach (var block in graph.Blocks.ToList())
        {
            if (block.Instructions.Count == 0)
                continue;

            var branch = block.Instructions[^1];

            if (branch is not { OpCode: OpCode.ConditionalJump, Operands: [_, Immediate condition] })
                continue;

            if (ResolveTarget(branch, graph) is not { } taken)
                continue;

            var destination = condition.Value != 0
                ? taken
                : block.Successors.FirstOrDefault(s => s != taken && s != graph.ExitBlock);

            if (destination == null)
                continue;
            if (block.Successors.Count > 2 || !block.Successors.Contains(destination))
                continue;

            branch.OpCode = OpCode.Jump;
            branch.SetOperands(destination);
            foreach (var successor in block.Successors.Where(successor => successor != destination).ToArray())
                Detach(block, successor);
            block.CalculateBlockType();
            changed = true;
        }

        if (!changed)
            return false;

        var reachable = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(graph.EntryBlock);
        while (pending.Count != 0)
        {
            var block = pending.Pop();
            if (!reachable.Add(block)) continue;
            foreach (var successor in block.Successors) pending.Push(successor);
        }
        // Dead descendants may also be predecessors of a live merge. Remove
        // their matching phi inputs before pruning the whole rejected region.
        foreach (var block in graph.Blocks.Where(block => block != graph.EntryBlock && block != graph.ExitBlock && !reachable.Contains(block)).ToArray())
            foreach (var successor in block.Successors.ToArray()) Detach(block, successor);
        graph.RemoveUnreachableBlocks();
        return true;
    }

    private static void Detach(Block predecessor, Block successor)
    {
        var index = successor.Predecessors.IndexOf(predecessor);
        if (index >= 0)
        {
            foreach (var phi in successor.Instructions.Where(instruction => instruction.OpCode == OpCode.Phi))
                phi.RemoveOperandAt(index + 1);
            successor.Predecessors.RemoveAt(index);
        }
        predecessor.Successors.Remove(successor);
    }

    private static Block? ResolveTarget(Instruction branch, ISILControlFlowGraph graph) => branch.Operands[0] switch
    {
        Block block => block,
        Instruction instruction => graph.FindBlockByInstruction(instruction),
        _ => null,
    };
}
