using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Native scalar stack slots are byte ranges, not independent variables for
// each offset or access type. Bind overlapping ranges before SSA splits them.
internal static class NativeScalarStackStorage
{
    internal const string SizesKey = "NativeScalarStackStorageSizes";

    // The streamed metadata writer needs every local's value type before it
    // starts filling method bodies. Run only the same native stack binding
    // stage that determines those byte extents, then restore the caller's
    // analysis state. No SSA, type propagation or IL bodies are retained.
    internal static int[] CollectSizes(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph;
        var parameters = method.ParameterOperands;
        var warnings = method.AnalysisWarnings;
        var sizes = method.GetExtraData<Dictionary<string, int>>(SizesKey);
        var buffers = method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey);
        var arguments = method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackValueArguments.TypesKey);
        try
        {
            method.AnalysisWarnings = [];
            method.ParameterOperands = method.AppContext.InstructionSet.GetParameterOperandsFromMethod(method);
            method.ControlFlowGraph = new ISILControlFlowGraph(method.AppContext.InstructionSet.GetIsilFromMethod(method));
            method.RemoveExtraData(SizesKey);
            method.RemoveExtraData(NativeStackReturnBuffers.TypesKey);
            StackAnalyzer.Analyze(method);
            return method.GetExtraData<Dictionary<string, int>>(SizesKey)?.Values.Where(size => size > 8).Distinct().ToArray() ?? [];
        }
        finally
        {
            method.ControlFlowGraph = graph;
            method.ParameterOperands = parameters;
            method.AnalysisWarnings = warnings;
            if (sizes == null) method.RemoveExtraData(SizesKey); else method.PutExtraData(SizesKey, sizes);
            if (buffers == null) method.RemoveExtraData(NativeStackReturnBuffers.TypesKey); else method.PutExtraData(NativeStackReturnBuffers.TypesKey, buffers);
            if (arguments == null) method.RemoveExtraData(NativeStackValueArguments.TypesKey); else method.PutExtraData(NativeStackValueArguments.TypesKey, arguments);
        }
    }
    private sealed record Region(int Start, int Size, Register Storage)
    {
        internal long End => (long)Start + Size;
    }

    internal static void Bind(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, int>? stackDepths = null)
    {
        method.RemoveExtraData(SizesKey);
        var graph = method.ControlFlowGraph!;
        var addresses = Addresses(graph);
        var accesses = new List<StackOffset>();
        foreach (var instruction in graph.Instructions)
        foreach (var operand in instruction.Operands)
        {
            if (operand is StackOffset { WidthBits: > 0 } stack) accesses.Add(stack);
            if (operand is MemoryOperand memory && StackAccess(memory, addresses[instruction]) is { } alias) accesses.Add(alias);
        }
        var boxes = NativeBoxedStackStorage.Find(method, stackDepths);
        accesses.AddRange(boxes.Values);
        var regions = new List<Region>();
        var pending = accesses.OrderBy(access => access.Offset).ThenBy(access => access.WidthBits).ToArray();
        for (var index = 0; index < pending.Length;)
        {
            var start = pending[index].Offset;
            var end = (long)start + pending[index].WidthBits / 8;
            var group = new List<StackOffset> { pending[index++] };
            while (index < pending.Length && pending[index].Offset < end)
            {
                end = System.Math.Max(end, (long)pending[index].Offset + pending[index].WidthBits / 8);
                group.Add(pending[index++]);
            }
            if (group.Select(access => (access.Offset, access.WidthBits, access.IsFloatingPoint)).Distinct().Count() < 2
                && !boxes.Values.Any(slot => slot.Offset >= start && (long)slot.Offset + slot.WidthBits / 8 <= end)) continue;
            if (group.Any(access => access.WidthBits is not (8 or 16 or 32 or 64)))
            {
                method.AddWarning("Overlapping native stack storage has an unrecovered non-scalar access");
                continue;
            }
            if (end - start is <= 0 or > 4096) throw new DecompilerException("Cannot bound overlapping native scalar stack storage");
            var size = (int)(end - start);
            var name = "native_scalar_stack_" + (start < 0 ? "m" + (-(long)start).ToString("X") : start.ToString("X"));
            regions.Add(new Region(start, size, new Register(null, name) { IsStorage = true, LocalStorageSizeBytes = size }));
        }
        if (regions.Count == 0) return;
        method.PutExtraData(SizesKey, regions.ToDictionary(region => region.Storage.Name, region => region.Size));

        foreach (var instruction in graph.Instructions)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (index == 3 && boxes.TryGetValue(instruction, out var boxed))
            {
                var region = regions.FirstOrDefault(candidate => boxed.Offset >= candidate.Start
                    && (long)boxed.Offset + boxed.WidthBits / 8 <= candidate.End);
                if (region != null) instruction.SetOperand(index, new AddressOf(Access(region, boxed)));
                continue;
            }
            var addressed = operand as AddressOf;
            var slot = (addressed?.Target ?? operand) as StackOffset?;
            if (slot is { } stack)
            {
                var region = regions.FirstOrDefault(candidate => stack.Offset >= candidate.Start && stack.Offset < candidate.End);
                if (region == null) continue;
                var memory = Access(region, stack);
                instruction.SetOperand(index, addressed != null ? new AddressOf(memory) : memory);
            }
            else if (operand is MemoryOperand memory && StackAccess(memory, addresses[instruction]) is { } alias)
            {
                var region = regions.FirstOrDefault(candidate => alias.Offset >= candidate.Start && alias.Offset < candidate.End);
                if (region != null) instruction.SetOperand(index, Access(region, alias));
            }
        }

        // A stack-passed formal is already initialized by the original caller.
        // Preserve that value as an ordinary parameter and seed its byte range.
        var seeds = new List<Instruction>();
        var displacement = method.IsStatic ? 0 : 1;
        for (var parameter = 0; parameter < method.Parameters.Count; parameter++)
        {
            if (parameter + displacement >= method.ParameterOperands.Count
                || method.ParameterOperands[parameter + displacement] is not StackOffset slot) continue;
            var region = regions.FirstOrDefault(candidate => slot.Offset >= candidate.Start && slot.Offset < candidate.End);
            if (region == null) continue;
            var type = method.Parameters[parameter].ParameterType;
            var width = NativeFieldSpanAnalysisContext.Width(type) ?? TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes);
            if (width is not (1 or 2 or 4 or 8)) throw new DecompilerException("Cannot bind the width of an incoming scalar stack value");
            slot.WidthBits = (int)width * 8;
            slot.IsFloatingPoint = type.FullName is "System.Single" or "System.Double";
            var name = slot.Offset < 0 ? "stack_-" + (-(long)slot.Offset).ToString("X") : "stack_" + slot.Offset.ToString("X");
            seeds.Add(new Instruction(-1, OpCode.Move, Access(region, slot), new Register(null, name)));
        }
        graph.EntryBlock.Instructions.InsertRange(0, seeds);
    }

    private static MemoryOperand Access(Region region, StackOffset slot)
    {
        if (slot.WidthBits > 0 && (long)slot.Offset + slot.WidthBits / 8 > region.End)
            throw new DecompilerException("Native scalar stack access exceeds its bound storage");
        return new MemoryOperand(region.Storage, addend: (long)slot.Offset - region.Start)
        {
            IsLocalStorage = true, WidthBits = slot.WidthBits, RequiredAlignment = slot.RequiredAlignment,
            IsFloatingPoint = slot.IsFloatingPoint, SignExtend = slot.SignExtend, ClearUpper32 = slot.ClearUpper32,
        };
    }

    private static StackOffset? StackAccess(MemoryOperand memory, Dictionary<int, int> addresses)
    {
        if (memory.Base is not Register register || !addresses.TryGetValue(register.Number, out var start)) return null;
        if (memory.Index != null || memory.Scale != 0) throw new DecompilerException("Cannot prove indexed access to overlapping scalar stack storage");
        var offset = start + memory.Addend;
        if (offset is < int.MinValue or > int.MaxValue) throw new DecompilerException("Native scalar stack alias offset overflows");
        return new StackOffset((int)offset)
        {
            WidthBits = memory.WidthBits, RequiredAlignment = memory.RequiredAlignment,
            IsFloatingPoint = memory.IsFloatingPoint, SignExtend = memory.SignExtend, ClearUpper32 = memory.ClearUpper32,
        };
    }

    private static Dictionary<Instruction, Dictionary<int, int>> Addresses(ISILControlFlowGraph graph)
    {
        var outputs = graph.Blocks.ToDictionary(block => block, _ => new Dictionary<int, int>());
        var states = new Dictionary<Instruction, Dictionary<int, int>>();
        var queue = new Queue<Block>(graph.Blocks); var queued = new HashSet<Block>(graph.Blocks);
        var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) throw new DecompilerException("Scalar stack address analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = block == graph.EntryBlock || block.Predecessors.Count == 0 ? new Dictionary<int, int>()
                : new Dictionary<int, int>(outputs[block.Predecessors[0]]);
            foreach (var predecessor in block.Predecessors.Skip(1))
                foreach (var pair in state.ToArray())
                    if (!outputs[predecessor].TryGetValue(pair.Key, out var value) || value != pair.Value) state.Remove(pair.Key);
            foreach (var instruction in block.Instructions)
            {
                states[instruction] = new Dictionary<int, int>(state);
                int? address = null;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: StackOffset stack }] }) address = stack.Offset;
                else if (instruction is { OpCode: OpCode.Move, Operands: [_, Register copied] } && state.TryGetValue(copied.Number, out var value)) address = value;
                if (instruction.Destination is Register destination)
                {
                    state.Remove(destination.Number);
                    if (address is { } offset) state[destination.Number] = offset;
                }
                if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
                    foreach (var register in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                        state.Remove(new Register(null, register).Number);
            }
            if (state.Count == outputs[block].Count && state.All(pair => outputs[block].TryGetValue(pair.Key, out var value) && value == pair.Value)) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        return states;
    }

    internal static void VerifyInitialized(MethodAnalysisContext method)
    {
        if (method.GetExtraData<Dictionary<string, int>>(SizesKey) is not { } sizes) return;
        var typed = method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey);
        var graph = method.ControlFlowGraph!;
        var aliases = LocalAddresses(graph);
        var universe = new HashSet<(string, int)>(sizes.SelectMany(pair => Enumerable.Range(0, pair.Value).Select(offset => (pair.Key, offset))));
        var outputs = graph.Blocks.ToDictionary(block => block, block => block == graph.EntryBlock ? new HashSet<(string, int)>() : new HashSet<(string, int)>(universe));
        var inputs = new Dictionary<Block, HashSet<(string, int)>>();
        var queue = new Queue<Block>(graph.Blocks); var queued = new HashSet<Block>(graph.Blocks); var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) throw new DecompilerException("Scalar stack initialization analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = block == graph.EntryBlock || block.Predecessors.Count == 0 ? new HashSet<(string, int)>() : new HashSet<(string, int)>(universe);
            foreach (var predecessor in block.Predecessors) state.IntersectWith(outputs[predecessor]);
            inputs[block] = new HashSet<(string, int)>(state);
            foreach (var instruction in block.Instructions) Transfer(instruction, state, false);
            if (state.SetEquals(outputs[block])) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        foreach (var block in graph.Blocks)
        {
            var state = inputs[block];
            foreach (var instruction in block.Instructions) Transfer(instruction, state, true);
        }

        void Transfer(Instruction instruction, HashSet<(string, int)> initialized, bool validate)
        {
            var written = new List<(string, int)>();
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                if (instruction.Operands[index] is not MemoryOperand { IsLocalStorage: true, Base: LocalVariable local } memory) continue;
                // Typed argument/return regions were bound and initialized by
                // NativeReturnBufferInitialization. They can coexist with raw
                // scalar regions but do not belong to this byte-range table.
                if (!sizes.TryGetValue(local.Register.Name, out var size))
                {
                    if (local.Register.IsStorage && local.Register.LocalStorageSizeBytes == 0 && local.Type is { } type
                        && typed != null && typed.TryGetValue(local.Register.Name, out var storageType) && type.FullName == storageType.FullName) continue;
                    throw new DecompilerException("Unregistered native scalar stack storage");
                }
                var width = memory.WidthBits / 8;
                if (width <= 0 || memory.Addend < 0 || memory.Addend + width > size)
                    throw new DecompilerException("Cannot prove a scalar stack byte range");
                var write = index == 0 && instruction.OpCode == OpCode.Move;
                foreach (var offset in Enumerable.Range((int)memory.Addend, width))
                {
                    if (!write && validate && !initialized.Contains((local.Register.Name, offset)))
                        throw new DecompilerException("Native scalar stack read depends on an uninitialized byte");
                    if (write) written.Add((local.Register.Name, offset));
                }
            }
            initialized.UnionWith(written);
            if (!validate) return;
            foreach (var operand in instruction.Operands)
            {
                var alias = Address(operand, aliases[instruction]);
                if (alias == null) continue;
                if (!sizes.TryGetValue(alias.Value.Name, out var size))
                {
                    if (typed?.ContainsKey(alias.Value.Name) == true) continue;
                    throw new DecompilerException("Unregistered native scalar stack address");
                }
                // Producing/copying an address is not a read of its bytes.
                if (instruction.OpCode == OpCode.Move && instruction.Operands[0] is LocalVariable) continue;
                if (alias.Value.Offset < 0 || alias.Value.Offset > size)
                    throw new DecompilerException("Cannot prove a scalar stack address range");
                if (instruction is { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext boxedType, var value] }
                    && ReferenceEquals(operand, value) && NativeScalarValueLayout.Width(boxedType) is { } boxedWidth)
                {
                    if (alias.Value.Offset + boxedWidth > size)
                        throw new DecompilerException("Boxing exceeds its native scalar stack storage");
                    foreach (var offset in Enumerable.Range(alias.Value.Offset, boxedWidth))
                        if (!initialized.Contains((alias.Value.Name, offset)))
                            throw new DecompilerException("Boxing reads an uninitialized native stack byte");
                    continue;
                }
                foreach (var offset in Enumerable.Range(alias.Value.Offset, size - alias.Value.Offset))
                    if (!initialized.Contains((alias.Value.Name, offset)))
                        throw new DecompilerException("Native scalar stack address escapes with uninitialized bytes");
                // A byte region is not the complete native stack frame. An
                // opaque callee/returned pointer could access adjacent storage.
                // Keep these paths unresolved until their extent is proved.
                throw new DecompilerException("Cannot prove a bounded native scalar stack address escape");
            }
        }
    }

    private static (string Name, int Offset)? Address(IOperand operand, Dictionary<LocalVariable, (string Name, int Offset)> aliases)
        => operand switch
        {
            AddressOf { Target: MemoryOperand { IsLocalStorage: true, Base: LocalVariable local } memory }
                => (local.Register.Name, checked((int)memory.Addend)),
            LocalVariable local when aliases.TryGetValue(local, out var alias) => alias,
            _ => null,
        };

    private static Dictionary<Instruction, Dictionary<LocalVariable, (string Name, int Offset)>> LocalAddresses(ISILControlFlowGraph graph)
    {
        var outputs = graph.Blocks.ToDictionary(block => block, _ => new Dictionary<LocalVariable, (string Name, int Offset)>());
        var states = new Dictionary<Instruction, Dictionary<LocalVariable, (string Name, int Offset)>>();
        var queue = new Queue<Block>(graph.Blocks); var queued = new HashSet<Block>(graph.Blocks); var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) throw new DecompilerException("Scalar local address analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = block == graph.EntryBlock || block.Predecessors.Count == 0 ? new Dictionary<LocalVariable, (string Name, int Offset)>()
                : new Dictionary<LocalVariable, (string Name, int Offset)>(outputs[block.Predecessors[0]]);
            foreach (var predecessor in block.Predecessors.Skip(1))
                foreach (var pair in state.ToArray())
                    if (!outputs[predecessor].TryGetValue(pair.Key, out var value) || value != pair.Value) state.Remove(pair.Key);
            foreach (var instruction in block.Instructions)
            {
                states[instruction] = new Dictionary<LocalVariable, (string Name, int Offset)>(state);
                var alias = instruction is { OpCode: OpCode.Move, Operands: [_, var source] } ? Address(source, state) : null;
                if (instruction.Destination is LocalVariable local)
                {
                    state.Remove(local);
                    if (alias is { } address) state[local] = address;
                }
            }
            if (state.Count == outputs[block].Count && state.All(pair => outputs[block].TryGetValue(pair.Key, out var value) && value == pair.Value)) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        return states;
    }
}
