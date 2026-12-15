using System.Collections.Generic;
using System.Linq;

namespace Cpp2IL.Core.Graphs;

public class DominatorInfo
{
    public Dictionary<Block, List<Block>> DominanceTree = new();
    public Dictionary<Block, HashSet<Block>> DominanceFrontier = new();
    public Dictionary<Block, Block?> ImmediateDominators = new();
    public Dictionary<Block, Block?> ImmediatePostDominators = new();
    public Dictionary<Block, HashSet<Block>> PostDominators = new();

    private readonly Block[] blocks;
    private readonly Dictionary<Block, (int Start, int End)> intervals = new();
    private Dictionary<Block, HashSet<Block>>? materializedDominators;

    // Compatibility view for callers that explicitly need every dominator set.
    // Native recovery and SSA use the tree, so large methods never allocate the
    // quadratic collection of HashSets merely to calculate immediate dominators.
    public Dictionary<Block, HashSet<Block>> Dominators
    {
        get => materializedDominators ??= MaterializeDominators();
        set => materializedDominators = value;
    }

    internal bool HasMaterializedDominatorSets => materializedDominators != null;

    public DominatorInfo(ISILControlFlowGraph graph)
    {
        blocks = graph.Blocks.ToArray();
        var order = ReversePostOrder(graph.EntryBlock, new HashSet<Block>(blocks));
        var positions = order.Select((block, index) => (block, index)).ToDictionary(p => p.block, p => p.index);
        foreach (var block in blocks)
        {
            ImmediateDominators[block] = null;
            DominanceFrontier[block] = [];
        }
        if (order.Count == 0) return;
        ImmediateDominators[graph.EntryBlock] = graph.EntryBlock;
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in order.Skip(1))
            {
                Block? parent = null;
                foreach (var predecessor in block.Predecessors)
                {
                    if (!positions.ContainsKey(predecessor) || ImmediateDominators[predecessor] == null) continue;
                    parent = parent == null ? predecessor : Intersect(parent, predecessor, positions);
                }
                if (parent == ImmediateDominators[block]) continue;
                ImmediateDominators[block] = parent; changed = true;
            }
        }
        ImmediateDominators[graph.EntryBlock] = null;
        foreach (var block in blocks)
        {
            if (ImmediateDominators[block] is not { } parent) continue;
            if (!DominanceTree.TryGetValue(parent, out var children)) DominanceTree[parent] = children = [];
            children.Add(block);
        }
        BuildIntervals(graph.EntryBlock);
        foreach (var block in order)
        {
            var predecessors = block.Predecessors.Where(positions.ContainsKey).ToList();
            if (predecessors.Count < 2) continue;
            foreach (var predecessor in predecessors)
                for (Block? runner = predecessor; runner != null && runner != ImmediateDominators[block]; runner = ImmediateDominators[runner])
                    DominanceFrontier[runner].Add(block);
        }
    }

    public bool Dominates(Block a, Block b)
    {
        if (a == b) return true;
        if (materializedDominators != null)
            return materializedDominators.TryGetValue(b, out var set) && materializedDominators.ContainsKey(a) && set.Contains(a);
        return intervals.TryGetValue(a, out var ancestor) && intervals.TryGetValue(b, out var descendant)
            && ancestor.Start <= descendant.Start && descendant.End <= ancestor.End;
    }

    private Block Intersect(Block a, Block b, Dictionary<Block, int> positions)
    {
        while (a != b)
        {
            while (positions[a] > positions[b]) a = ImmediateDominators[a]!;
            while (positions[b] > positions[a]) b = ImmediateDominators[b]!;
        }
        return a;
    }

    private static List<Block> ReversePostOrder(Block entry, HashSet<Block> allowed)
    {
        var result = new List<Block>();
        if (!allowed.Contains(entry)) return result;
        var visited = new HashSet<Block> { entry };
        var pending = new Stack<(Block Block, int Successor)>(); pending.Push((entry, 0));
        while (pending.Count != 0)
        {
            var (block, index) = pending.Pop();
            if (index == block.Successors.Count) { result.Add(block); continue; }
            pending.Push((block, index + 1));
            var successor = block.Successors[index];
            if (allowed.Contains(successor) && visited.Add(successor)) pending.Push((successor, 0));
        }
        result.Reverse(); return result;
    }

    private void BuildIntervals(Block entry)
    {
        var pending = new Stack<(Block Block, bool Exit)>(); pending.Push((entry, false));
        var clock = 0;
        while (pending.Count != 0)
        {
            var (block, exit) = pending.Pop();
            if (exit) { intervals[block] = (intervals[block].Start, clock++); continue; }
            intervals[block] = (clock++, 0); pending.Push((block, true));
            if (DominanceTree.TryGetValue(block, out var children))
                for (var i = children.Count - 1; i >= 0; i--) pending.Push((children[i], false));
        }
    }

    private Dictionary<Block, HashSet<Block>> MaterializeDominators()
    {
        var result = new Dictionary<Block, HashSet<Block>>();
        foreach (var block in blocks)
        {
            var set = new HashSet<Block>();
            for (Block? current = block; current != null; current = ImmediateDominators[current]) set.Add(current);
            result[block] = set;
        }
        return result;
    }
}
