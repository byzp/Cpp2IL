using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

// Instruction positions stay fixed during post-SSA propagation. Index their
// reads/writes, updating only changed instructions, and cache block liveness
// separately for each local. A write kills the preceding value after its reads.
internal sealed class LocalUseIndex
{
    private const byte DirectRead = 1, MemoryRead = 2, Write = 4;
    private readonly ISILControlFlowGraph _graph;
    private readonly Dictionary<Block, int> _blockIds = [];
    private readonly Dictionary<Block, Dictionary<LocalVariable, SortedList<int, byte>>> _accesses = [];
    private readonly Dictionary<Instruction, Dictionary<LocalVariable, byte>> _snapshots = [];
    private readonly Dictionary<LocalVariable, byte[]> _live = [];

    internal LocalUseIndex(ISILControlFlowGraph graph)
    {
        _graph = graph;
        foreach (var block in graph.Blocks)
        {
            _blockIds[block] = _blockIds.Count;
            _accesses[block] = [];
            for (var index = 0; index < block.Instructions.Count; index++)
                Update(block, index, block.Instructions[index]);
        }
    }

    internal void Update(Block block, int index, Instruction instruction)
    {
        var entries = _accesses[block];
        if (_snapshots.TryGetValue(instruction, out var previous))
            foreach (var pair in previous)
            {
                entries[pair.Key].Remove(index);
                _live.Remove(pair.Key);
            }
        var next = Collect(instruction);
        _snapshots[instruction] = next;
        foreach (var pair in next)
        {
            if (!entries.TryGetValue(pair.Key, out var positions))
                entries[pair.Key] = positions = [];
            positions[index] = pair.Value;
            _live.Remove(pair.Key);
        }
    }

    internal bool IsUsedAfter(Block block, int index, LocalVariable local, out bool usedByMemory)
    {
        if (First(block, index, local, out var access))
        {
            var read = ReadKind(access);
            usedByMemory = read == MemoryRead;
            return read != 0;
        }
        var live = LiveIn(local);
        byte kinds = 0;
        foreach (var successor in block.Successors)
            kinds |= live[_blockIds[successor]];
        usedByMemory = (kinds & MemoryRead) != 0;
        return kinds != 0;
    }

    private byte[] LiveIn(LocalVariable local)
    {
        if (_live.TryGetValue(local, out var result))
            return result;
        result = new byte[_blockIds.Count];
        var transparent = new bool[_blockIds.Count];
        var pending = new Queue<Block>();
        foreach (var block in _graph.Blocks)
        {
            var id = _blockIds[block];
            if (!First(block, 0, local, out var access))
                transparent[id] = true;
            else if ((result[id] = ReadKind(access)) != 0)
                pending.Enqueue(block);
        }
        while (pending.Count != 0)
        {
            var block = pending.Dequeue();
            foreach (var predecessor in block.Predecessors)
            {
                var id = _blockIds[predecessor];
                var combined = (byte)(result[id] | result[_blockIds[block]]);
                if (!transparent[id] || combined == result[id]) continue;
                result[id] = combined;
                pending.Enqueue(predecessor);
            }
        }
        _live[local] = result;
        return result;
    }

    private bool First(Block block, int index, LocalVariable local, out byte access)
    {
        access = 0;
        if (!_accesses[block].TryGetValue(local, out var positions)) return false;
        var left = 0; var right = positions.Count;
        while (left < right)
        {
            var middle = left + (right - left) / 2;
            if (positions.Keys[middle] < index) left = middle + 1;
            else right = middle;
        }
        if (left == positions.Count) return false;
        access = positions.Values[left];
        return true;
    }

    private static byte ReadKind(byte access) => (access & DirectRead) != 0 ? DirectRead
        : (access & MemoryRead) != 0 ? MemoryRead : (byte)0;

    private static Dictionary<LocalVariable, byte> Collect(Instruction instruction)
    {
        var result = new Dictionary<LocalVariable, byte>();
        var writeIndex = -1;
        if (instruction.Destination is LocalVariable destination)
        {
            Add(destination, Write);
            writeIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        }
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            if (index == writeIndex || index == 1 && instruction is { OpCode: OpCode.IntegerInsert,
                    Operands: [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }) continue;
            Read(instruction.Operands[index], DirectRead);
        }
        return result;

        void Add(LocalVariable local, byte kind) => result[local] = (byte)((result.TryGetValue(local, out var previous) ? previous : 0) | kind);
        void Read(IOperand operand, byte kind)
        {
            switch (operand)
            {
                case LocalVariable local: Add(local, kind); break;
                case MemoryOperand memory:
                    if (memory.Base != null) Read(memory.Base, MemoryRead);
                    if (memory.Index != null) Read(memory.Index, MemoryRead);
                    break;
                case FieldReference { Field.IsStatic: false, Local: { } owner }: Add(owner, MemoryRead); break;
                case AddressOf address: Read(address.Target, MemoryRead); break;
                case ArrayAccess array: Add(array.Array, MemoryRead); Read(array.Index, MemoryRead); break;
                case ArrayLength array: Add(array.Array, MemoryRead); break;
            }
        }
    }
}
