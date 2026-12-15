using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class DominatorInfoTests
{
    [TestCase("linear")]
    [TestCase("diamond")]
    [TestCase("loop")]
    [TestCase("irreducible")]
    [TestCase("self-loop")]
    [TestCase("unreachable")]
    [TestCase("no-exit")]
    [TestCase("random-1")]
    [TestCase("random-2")]
    [TestCase("random-3")]
    [TestCase("random-4")]
    public void DominanceImmediateParentsAndFrontiersMatchIndependentReachability(string shape)
    {
        var graph = Graph(16); var nodes = graph.Blocks.Where(b => b != graph.EntryBlock && b != graph.ExitBlock).ToArray();
        Edge(graph.EntryBlock, nodes[0]);
        if (shape == "unreachable")
        {
            Edge(nodes[0], nodes[1]); Edge(nodes[1], graph.ExitBlock);
            for (var i = 2; i + 1 < nodes.Length; i++) Edge(nodes[i], nodes[i + 1]); Edge(nodes[^1], nodes[2]);
        }
        else
        {
            for (var i = 0; i + 1 < nodes.Length; i++) Edge(nodes[i], nodes[i + 1]);
            if (shape == "no-exit") Edge(nodes[^1], nodes[0]); else Edge(nodes[^1], graph.ExitBlock);
            if (shape is "diamond" or "irreducible") Edge(nodes[0], nodes[2]);
            if (shape is "loop" or "irreducible") Edge(nodes[3], nodes[1]);
            if (shape == "irreducible") Edge(nodes[3], nodes[2]);
            if (shape == "self-loop") Edge(nodes[2], nodes[2]);
            if (shape.StartsWith("random-"))
            {
                var random = new Random(int.Parse(shape[7..]));
                for (var i = 0; i < 80; i++) Edge(nodes[random.Next(nodes.Length)], nodes[random.Next(nodes.Length)]);
            }
        }
        var reachable = Reach(graph.EntryBlock, null);
        var without = graph.Blocks.ToDictionary(b => b, b => Reach(graph.EntryBlock, b));
        bool Expected(Block a, Block b) => a == b || reachable.Contains(a) && reachable.Contains(b) && !without[a].Contains(b);
        var info = new DominatorInfo(graph);
        foreach (var a in graph.Blocks)
        foreach (var b in graph.Blocks)
            Assert.That(info.Dominates(a, b), Is.EqualTo(Expected(a, b)), $"{shape}: {a.ID} dominates {b.ID}");
        foreach (var block in graph.Blocks)
        {
            var strict = graph.Blocks.Where(a => a != block && Expected(a, block)).ToArray();
            var expectedParent = strict.SingleOrDefault(candidate => strict.All(other => candidate == other || !Expected(candidate, other)));
            Assert.That(info.ImmediateDominators[block], Is.SameAs(expectedParent), $"{shape}: parent of {block.ID}");
            var expectedFrontier = graph.Blocks.Where(b => reachable.Contains(b) && b.Predecessors.Any(p => reachable.Contains(p) && Expected(block, p))
                && !(block != b && Expected(block, b))).ToHashSet();
            Assert.That(info.DominanceFrontier[block], Is.EquivalentTo(expectedFrontier), $"{shape}: frontier of {block.ID}");
            var children = info.DominanceTree.TryGetValue(block, out var list) ? list : [];
            Assert.That(children, Is.EquivalentTo(info.ImmediateDominators.Where(p => p.Value == block).Select(p => p.Key)));
        }
        Assert.That(info.HasMaterializedDominatorSets, Is.False);
        foreach (var block in graph.Blocks)
            Assert.That(info.Dominators[block], Is.EquivalentTo(graph.Blocks.Where(a => Expected(a, block))));
        foreach (var a in graph.Blocks)
        foreach (var b in graph.Blocks) Assert.That(info.Dominates(a, b), Is.EqualTo(Expected(a, b)));
    }

    [Test]
    public void FiftyThousandBlocksDoNotAllocateQuadraticDominatorSets()
    {
        var graph = Graph(50000); var nodes = graph.Blocks.Where(b => b != graph.EntryBlock && b != graph.ExitBlock).ToArray();
        Edge(graph.EntryBlock, nodes[0]);
        for (var i = 0; i + 1 < nodes.Length; i++) Edge(nodes[i], nodes[i + 1]);
        Edge(nodes[^1], graph.ExitBlock);
        var before = GC.GetAllocatedBytesForCurrentThread();
        var info = new DominatorInfo(graph);
        var allocated = GC.GetAllocatedBytesForCurrentThread() - before;
        Assert.That(allocated, Is.LessThan(128L * 1024 * 1024));
        Assert.That(info.HasMaterializedDominatorSets, Is.False);
        Assert.That(info.ImmediateDominators[graph.ExitBlock], Is.SameAs(nodes[^1]));
        Assert.That(info.Dominates(nodes[40000], nodes[49999]), Is.True);
        Assert.That(info.Dominates(nodes[49999], nodes[40000]), Is.False);
        Assert.That(info.DominanceFrontier.Values.All(set => set.Count == 0), Is.True);
        Assert.That(info.HasMaterializedDominatorSets, Is.False);
    }

    [Test]
    public void ExplicitDominatorDictionaryRemainsAMutableCompatibilityView()
    {
        var graph = Graph(1); var node = graph.Blocks.Single(b => b != graph.EntryBlock && b != graph.ExitBlock);
        Edge(graph.EntryBlock, node); Edge(node, graph.ExitBlock);
        var info = new DominatorInfo(graph);
        Assert.That(info.Dominates(graph.EntryBlock, node), Is.True);
        info.Dominators[node].Remove(graph.EntryBlock);
        Assert.That(info.Dominates(graph.EntryBlock, node), Is.False);
        info.Dominators = new Dictionary<Block, HashSet<Block>> { [node] = [node] };
        Assert.That(info.Dominates(node, graph.ExitBlock), Is.False);
    }

    private static ISILControlFlowGraph Graph(int count)
    {
        var graph = new ISILControlFlowGraph([]);
        graph.Blocks = [graph.EntryBlock, graph.ExitBlock];
        graph.EntryBlock.Successors.Clear(); graph.ExitBlock.Predecessors.Clear();
        for (var i = 0; i < count; i++) graph.Blocks.Add(new Block { ID = i + 2 });
        return graph;
    }
    private static void Edge(Block from, Block to)
    {
        if (!from.Successors.Contains(to)) from.Successors.Add(to);
        if (!to.Predecessors.Contains(from)) to.Predecessors.Add(from);
    }
    private static HashSet<Block> Reach(Block entry, Block? excluded)
    {
        var visited = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(entry);
        while (pending.Count != 0)
        {
            var block = pending.Pop();
            if (block == excluded || !visited.Add(block)) continue;
            foreach (var successor in block.Successors) pending.Push(successor);
        }
        return visited;
    }
}
