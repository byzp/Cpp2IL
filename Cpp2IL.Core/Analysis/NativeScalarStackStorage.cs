using System.Collections.Generic;
using System.Linq;
using System.Reflection;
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
    private sealed record Region(int Start, int Size, Register Storage, HashSet<(Instruction, int)>? BoundOperands = null)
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
                // Skip warning if no byte in [start .. end) is ever READ anywhere in the CFG (pure dead stores).
                var anyRead = false;
                foreach (var ins in graph.Instructions)
                {
                    for (var oi = 0; oi < ins.Operands.Count; oi++)
                    {
                        if (oi == 0 && ins.OpCode == OpCode.Move) continue;
                        var op = ins.Operands[oi];
                        if (op is StackOffset so)
                        {
                            var w = System.Math.Max(1, so.WidthBits / 8);
                            if (so.Offset < end && (long)so.Offset + w > start) { anyRead = true; break; }
                        }
                        else if (op is AddressOf { Target: StackOffset ao } && ao.Offset < end && (long)ao.Offset + 1 > start)
                        { anyRead = true; break; }
                    }
                    if (anyRead) break;
                }
                if (anyRead)
                    method.AddWarning("Overlapping native stack storage has an unrecovered non-scalar access");
                continue;
            }
            if (end - start is <= 0 or > 4096) throw new DecompilerException("Cannot bound overlapping native scalar stack storage");
            var size = (int)(end - start);
            if (!RequiresByteStorage(graph, method, start, end, boxes, addresses, out var boundOperands)) continue;
            var name = "native_scalar_stack_" + (start < 0 ? "m" + (-(long)start).ToString("X") : start.ToString("X"));
            regions.Add(new Region(start, size, new Register(null, name) { IsStorage = true, LocalStorageSizeBytes = size }, boundOperands));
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
                if (region.BoundOperands != null && !region.BoundOperands.Contains((instruction, index))) continue;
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

    private readonly record struct DefShape(int Offset, int WidthBits, bool IsFloatingPoint, bool IsUninitialized, Instruction? Writer = null, int WriteOpIdx = -1)
    {
        internal static readonly DefShape Uninit = new(0, 0, false, true, null, -1);
    }

    // Per-web (def-use connected component) byte-storage partitioning:
    // - When boxed, address-taken, or pointer-aliased, returns true with boundOperands = null (bind all).
    // - Otherwise runs reaching-definition dataflow + Union-Find over def-use webs; only webs with
    //   mismatched width/offset/FP or uninitialized reads are bound to byte storage, leaving dataflow-disjoint
    //   single-shape webs (e.g. a dead or separate managed-ref spill sharing the same stack offset) untouched.
    private static bool RequiresByteStorage(ISILControlFlowGraph graph, MethodAnalysisContext method,
        int start, long end, Dictionary<Instruction, StackOffset> boxes, Dictionary<Instruction, Dictionary<int, int>> addresses,
        out HashSet<(Instruction, int)>? boundOperands)
    {
        boundOperands = null;
        var size = (int)(end - start);
        if (boxes.Values.Any(slot => slot.Offset < end && (long)slot.Offset + slot.WidthBits / 8 > start))
            return true;

        foreach (var instruction in graph.Instructions)
        {
            foreach (var operand in instruction.Operands)
            {
                if (operand is AddressOf { Target: StackOffset addrSlot } && addrSlot.Offset >= start && addrSlot.Offset < end)
                    return true;
                if (operand is MemoryOperand mem && StackAccess(mem, addresses[instruction]) is { } alias
                    && alias.Offset < end && (long)alias.Offset + System.Math.Max(1, alias.WidthBits / 8) > start)
                    return true;
                if (operand is StackOffset s && s.Offset < end && (long)s.Offset + System.Math.Max(1, s.WidthBits / 8) > start
                    && s.WidthBits is not (8 or 16 or 32 or 64))
                    return true;
            }
        }

        // Seed entry bytes from incoming stack parameters if any overlap [start, end).
        var entryState = new HashSet<DefShape>[size];
        for (var i = 0; i < size; i++) entryState[i] = [DefShape.Uninit];
        var displacement = method.IsStatic ? 0 : 1;
        for (var p = 0; p < method.Parameters.Count; p++)
        {
            if (p + displacement >= method.ParameterOperands.Count
                || method.ParameterOperands[p + displacement] is not StackOffset paramSlot) continue;
            if (paramSlot.Offset >= end || paramSlot.Offset < start) continue;
            var type = method.Parameters[p].ParameterType;
            var w = NativeFieldSpanAnalysisContext.Width(type) ?? TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes);
            if (w is not (1 or 2 or 4 or 8)) return true;
            var shape = new DefShape(paramSlot.Offset, (int)w * 8, type.FullName is "System.Single" or "System.Double", false);
            for (var b = paramSlot.Offset - start; b < paramSlot.Offset - start + (int)w && b < size; b++)
                if (b >= 0) entryState[b] = [shape];
        }

        HashSet<DefShape>[] EmptyState()
        {
            var arr = new HashSet<DefShape>[size];
            for (var i = 0; i < size; i++) arr[i] = [];
            return arr;
        }

        HashSet<DefShape>[] CloneState(HashSet<DefShape>[] src)
        {
            var arr = new HashSet<DefShape>[size];
            for (var i = 0; i < size; i++) arr[i] = new HashSet<DefShape>(src[i]);
            return arr;
        }

        var blockOuts = graph.Blocks.ToDictionary(b => b, _ => EmptyState());
        var queue = new Queue<Block>(graph.Blocks);
        var queued = new HashSet<Block>(graph.Blocks);
        var visits = 0;

        while (queue.Count > 0)
        {
            if (++visits > 500000) return true;
            var block = queue.Dequeue();
            queued.Remove(block);

            HashSet<DefShape>[] state;
            if (block == graph.EntryBlock || block.Predecessors.Count == 0)
            {
                state = CloneState(entryState);
            }
            else
            {
                state = EmptyState();
                foreach (var pred in block.Predecessors)
                    for (var b = 0; b < size; b++)
                        state[b].UnionWith(blockOuts[pred][b]);
            }

            foreach (var ins in block.Instructions)
            {
                if (ins.Destination is StackOffset writeSlot)
                {
                    var writeBytes = writeSlot.WidthBits / 8;
                    if (writeSlot.Offset < end && (long)writeSlot.Offset + writeBytes > start)
                    {
                        if (writeSlot.Offset < start || (long)writeSlot.Offset + writeBytes > end) return true;
                        var shape = new DefShape(writeSlot.Offset, writeSlot.WidthBits, writeSlot.IsFloatingPoint, false, ins, 0);
                        for (var b = writeSlot.Offset - start; b < writeSlot.Offset - start + writeBytes; b++)
                            state[b] = [shape];
                    }
                }
            }

            var same = true;
            for (var b = 0; b < size; b++)
                if (!blockOuts[block][b].SetEquals(state[b])) { same = false; break; }
            if (same) continue;
            blockOuts[block] = state;
            foreach (var succ in block.Successors)
                if (queued.Add(succ)) queue.Enqueue(succ);
        }

        // Build Union-Find connected components over all stack-access occurrences overlapping [start, end).
        var parent = new Dictionary<(Instruction, int), (Instruction, int)>();
        var webNeedsByteStorage = new Dictionary<(Instruction, int), bool>();

        (Instruction, int) Find((Instruction, int) x)
        {
            if (!parent.TryGetValue(x, out var p)) { parent[x] = x; return x; }
            if (p.Equals(x)) return x;
            return parent[x] = Find(p);
        }

        void Union((Instruction, int) a, (Instruction, int) b)
        {
            var ra = Find(a);
            var rb = Find(b);
            if (ra.Equals(rb)) return;
            parent[rb] = ra;
            var need = (webNeedsByteStorage.TryGetValue(ra, out var na) && na)
                || (webNeedsByteStorage.TryGetValue(rb, out var nb) && nb);
            webNeedsByteStorage[ra] = need;
        }

        void MarkNeed((Instruction, int) x) => webNeedsByteStorage[Find(x)] = true;

        var anyParamOverlap = false;
        foreach (var block in graph.Blocks)
        {
            HashSet<DefShape>[] state;
            if (block == graph.EntryBlock || block.Predecessors.Count == 0)
            {
                state = CloneState(entryState);
            }
            else
            {
                state = EmptyState();
                foreach (var pred in block.Predecessors)
                    for (var b = 0; b < size; b++)
                        state[b].UnionWith(blockOuts[pred][b]);
            }

            foreach (var ins in block.Instructions)
            {
                for (var idx = 0; idx < ins.Operands.Count; idx++)
                {
                    if (ins.Operands[idx] is not StackOffset readSlot) continue;
                    var isWriteOnly = idx == 0 && ins.OpCode == OpCode.Move;
                    if (isWriteOnly) continue;
                    var readBytes = readSlot.WidthBits / 8;
                    if (readSlot.Offset >= end || (long)readSlot.Offset + readBytes <= start) continue;
                    if (readSlot.Offset < start || (long)readSlot.Offset + readBytes > end) return true;
                    var occ = (ins, idx);
                    Find(occ);
                    for (var b = readSlot.Offset - start; b < readSlot.Offset - start + readBytes; b++)
                    {
                        if (state[b].Count == 0) { MarkNeed(occ); continue; }
                        foreach (var def in state[b])
                        {
                            if (def.Writer != null) Union(occ, (def.Writer, def.WriteOpIdx));
                            else if (!def.IsUninitialized) anyParamOverlap = true;
                            if (def.IsUninitialized || def.Offset != readSlot.Offset
                                || def.WidthBits != readSlot.WidthBits || def.IsFloatingPoint != readSlot.IsFloatingPoint)
                                MarkNeed(occ);
                        }
                    }
                }

                if (ins.Destination is StackOffset writeSlot)
                {
                    var writeBytes = writeSlot.WidthBits / 8;
                    if (writeSlot.Offset < end && (long)writeSlot.Offset + writeBytes > start)
                    {
                        if (writeSlot.Offset < start || (long)writeSlot.Offset + writeBytes > end) return true;
                        var wOcc = (ins, 0);
                        Find(wOcc);
                        var shape = new DefShape(writeSlot.Offset, writeSlot.WidthBits, writeSlot.IsFloatingPoint, false, ins, 0);
                        for (var b = writeSlot.Offset - start; b < writeSlot.Offset - start + writeBytes; b++)
                            state[b] = [shape];
                    }
                }
            }
        }

        var selected = new HashSet<(Instruction, int)>();
        foreach (var occ in parent.Keys)
            if (webNeedsByteStorage.TryGetValue(Find(occ), out var need) && need)
                selected.Add(occ);

        if (selected.Count == 0) return false;
        // If an incoming stack parameter overlaps this region and is read in a byte-storage web,
        // keep full-region binding so entry parameter seeding stays consistent.
        if (anyParamOverlap) return true;
        boundOperands = selected;
        return true;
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
        var empty = new Dictionary<int, int>();
        // Fast skip: if no instruction takes AddressOf(StackOffset), no register can alias a stack slot.
        if (!graph.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: StackOffset }] }))
        {
            var trivial = new Dictionary<Instruction, Dictionary<int, int>>();
            foreach (var ins in graph.Instructions) trivial[ins] = empty;
            return trivial;
        }
        var outputs = graph.Blocks.ToDictionary(block => block, _ => new Dictionary<int, int>());
        var queue = new Queue<Block>(graph.Blocks); var queued = new HashSet<Block>(graph.Blocks);
        var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) throw new DecompilerException("Scalar stack address analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = EntryState(graph, block, outputs);
            foreach (var instruction in block.Instructions)
                StepAddress(instruction, state);
            if (state.Count == outputs[block].Count && state.All(pair => outputs[block].TryGetValue(pair.Key, out var value) && value == pair.Value)) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        var states = new Dictionary<Instruction, Dictionary<int, int>>();
        foreach (var block in graph.Blocks)
        {
            var state = EntryState(graph, block, outputs);
            foreach (var instruction in block.Instructions)
            {
                states[instruction] = state.Count == 0 ? empty : new Dictionary<int, int>(state);
                StepAddress(instruction, state);
            }
        }
        return states;

        static Dictionary<int, int> EntryState(ISILControlFlowGraph g, Block b, Dictionary<Block, Dictionary<int, int>> outs)
        {
            if (b == g.EntryBlock || b.Predecessors.Count == 0) return new Dictionary<int, int>();
            var first = outs[b.Predecessors[0]];
            if (first.Count == 0) return new Dictionary<int, int>();
            var s = new Dictionary<int, int>(first);
            for (var p = 1; p < b.Predecessors.Count && s.Count > 0; p++)
            {
                var po = outs[b.Predecessors[p]];
                foreach (var pair in s.ToArray())
                    if (!po.TryGetValue(pair.Key, out var value) || value != pair.Value) s.Remove(pair.Key);
            }
            return s;
        }

        static void StepAddress(Instruction instruction, Dictionary<int, int> state)
        {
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
                // Multi-field AutoLayout structs (e.g. ValueTuple<bool, int>) are marshaled field-by-field:
                // writing one initializes ONLY its defined field bytes (not native padding), and reading
                // directly into one observes ONLY its defined field bytes.
                var autoLayoutType = write
                    ? (instruction.Operands.Count > 1 ? OperandType(instruction.Operands[1]) : null)
                    : ExpectedReadType(graph, instruction, index, method);
                bool[]? definedMask = autoLayoutType != null
                    && NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(autoLayoutType, false, out var autoPlan)
                    && autoPlan.SizeBytes == width
                    ? autoPlan.DefinedBytes
                    : null;
                for (var rel = 0; rel < width; rel++)
                {
                    if (definedMask != null && !definedMask[rel]) continue;
                    var offset = (int)memory.Addend + rel;
                    if (!write && validate && !initialized.Contains((local.Register.Name, offset)))
                        throw new DecompilerException("Native scalar stack read depends on an uninitialized byte");
                    if (write) written.Add((local.Register.Name, offset));
                }
            }
            // Also record bytes initialized by managed `out` parameters passed into this call.
            for (var opIdx = 0; opIdx < instruction.Operands.Count; opIdx++)
            {
                var operand = instruction.Operands[opIdx];
                var alias = Address(operand, aliases[instruction]);
                if (alias == null || !sizes.TryGetValue(alias.Value.Name, out var size)) continue;
                if (TryGetManagedByRefEscape(instruction, opIdx, out var byRefWidth, out var isPureOut)
                    && alias.Value.Offset >= 0 && alias.Value.Offset + byRefWidth <= size && isPureOut)
                {
                    foreach (var offset in Enumerable.Range(alias.Value.Offset, byRefWidth))
                        written.Add((alias.Value.Name, offset));
                }
            }
            initialized.UnionWith(written);
            if (!validate) return;
            for (var opIdx = 0; opIdx < instruction.Operands.Count; opIdx++)
            {
                var operand = instruction.Operands[opIdx];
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
                if (TryGetManagedByRefEscape(instruction, opIdx, out var byRefWidth, out var isPureOut))
                {
                    if (alias.Value.Offset + byRefWidth > size)
                        throw new DecompilerException("Cannot prove a bounded native scalar stack address escape");
                    if (!isPureOut)
                    {
                        foreach (var offset in Enumerable.Range(alias.Value.Offset, byRefWidth))
                            if (!initialized.Contains((alias.Value.Name, offset)))
                                throw new DecompilerException("Native scalar stack address escapes with uninitialized bytes");
                    }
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

    private static TypeAnalysisContext? OperandType(IOperand operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null,
    };

    private static TypeAnalysisContext? ExpectedReadType(ISILControlFlowGraph graph, Instruction instruction, int operandIndex, MethodAnalysisContext method)
    {
        if (instruction.OpCode == OpCode.Move && operandIndex == 1 && instruction.Operands[0] is LocalVariable dest)
        {
            if (dest.Type != null && NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(dest.Type, false, out _))
                return dest.Type;
            // If `dest` is a single-definition scratch local whose EVERY consumer (following Move and
            // full-width 0-offset IntegerExtract) expects the same AutoLayoutFieldPlan type, propagate
            // that expected AutoLayout type so padding bytes aren't falsely required to be initialized.
            var consumerType = UniqueAutoLayoutConsumerType(graph, instruction, dest, method, new HashSet<LocalVariable>());
            if (consumerType != null)
                return consumerType;
            return dest.Type;
        }
        if (instruction.OpCode == OpCode.Return && operandIndex == 0 && !method.IsVoid)
            return method.ReturnType;
        if (instruction.OpCode is OpCode.Call or OpCode.CallVoid && instruction.Operands[0] is MethodAnalysisContext calleeDirect
            && instruction.NativeArgumentRegisters == null)
        {
            var argStart = (instruction.OpCode == OpCode.Call ? 2 : 1) + (calleeDirect.IsStatic ? 0 : 1);
            var paramIdx = operandIndex - argStart;
            if (paramIdx >= 0 && paramIdx < calleeDirect.Parameters.Count)
                return calleeDirect.Parameters[paramIdx].ParameterType;
        }
        return null;
    }

    private static TypeAnalysisContext? UniqueAutoLayoutConsumerType(ISILControlFlowGraph graph, Instruction producer,
        LocalVariable dest, MethodAnalysisContext method, HashSet<LocalVariable> visited)
    {
        if (!visited.Add(dest)) return null;
        if (graph.Instructions.Count(i => ReferenceEquals(i.Destination, dest)) != 1) return null;

        TypeAnalysisContext? consumerType = null;
        var anyUse = false;
        foreach (var ins in graph.Instructions)
        {
            if (ReferenceEquals(ins, producer)) continue;
            if (!DeadCodeEliminator.UsedLocals(ins).Contains(dest)) continue;
            anyUse = true;
            TypeAnalysisContext? expected = null;
            if (ins.OpCode == OpCode.Return && ins.Operands.Count == 1 && ReferenceEquals(ins.Operands[0], dest) && !method.IsVoid)
                expected = method.ReturnType;
            else if (ins.OpCode == OpCode.Move && ins.Operands is [FieldReference field, var src] && ReferenceEquals(src, dest))
                expected = field.Field.FieldType;
            else if (ins.OpCode == OpCode.Move && ins.Operands is [LocalVariable nextDest, var copySrc] && ReferenceEquals(copySrc, dest))
                expected = UniqueAutoLayoutConsumerType(graph, ins, nextDest, method, visited);
            else if (ins.OpCode == OpCode.IntegerExtract
                && ins.Operands is [LocalVariable extDest, var extSrc, Immediate extWidth, Immediate { Value: 0 }, Immediate { Value: 0 }]
                && ReferenceEquals(extSrc, dest))
            {
                var nested = UniqueAutoLayoutConsumerType(graph, ins, extDest, method, visited);
                if (nested != null && NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(nested, false, out var plan)
                    && plan.SizeBytes * 8 == extWidth.Value)
                    expected = nested;
            }
            else if (ins.OpCode is OpCode.Call or OpCode.CallVoid && ins.Operands[0] is MethodAnalysisContext callee && ins.NativeArgumentRegisters == null)
            {
                var argStart = (ins.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
                for (var a = argStart; a < ins.Operands.Count; a++)
                {
                    if (!ReferenceEquals(ins.Operands[a], dest)) continue;
                    var pIdx = a - argStart;
                    if (pIdx >= 0 && pIdx < callee.Parameters.Count)
                        expected = callee.Parameters[pIdx].ParameterType;
                }
            }
            if (expected == null || !NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(expected, false, out _))
                return null;
            if (consumerType != null && consumerType.FullName != expected.FullName)
                return null;
            consumerType = expected;
        }
        return anyUse ? consumerType : null;
    }

    private static bool TryGetManagedByRefEscape(Instruction instruction, int operandIndex, out int widthBytes, out bool isPureOut)
    {
        widthBytes = 0;
        isPureOut = false;
        if (instruction.OpCode is not (OpCode.Call or OpCode.CallVoid)
            || instruction.NativeArgumentRegisters != null
            || instruction.Operands.Count == 0
            || instruction.Operands[0] is not MethodAnalysisContext callee)
            return false;

        var argStart = instruction.OpCode == OpCode.Call ? 2 : 1;
        if (operandIndex < argStart) return false;

        TypeAnalysisContext? elemType = null;
        if (!callee.IsStatic && operandIndex == argStart)
        {
            if (callee.DeclaringType is { IsValueType: true } receiverType)
                elemType = receiverType;
        }
        else
        {
            var paramIdx = operandIndex - argStart - (callee.IsStatic ? 0 : 1);
            if (paramIdx >= 0 && paramIdx < callee.Parameters.Count)
            {
                var param = callee.Parameters[paramIdx];
                if (param.ParameterType is ByRefTypeAnalysisContext byRef)
                {
                    elemType = byRef.ElementType;
                    isPureOut = param.Attributes.HasFlag(ParameterAttributes.Out) && !param.Attributes.HasFlag(ParameterAttributes.In);
                }
            }
        }

        if (elemType == null) return false;
        var width = NativeScalarValueLayout.Width(elemType)
            ?? (NativeScalarValueLayout.MemoryWidth(elemType) is { } bits ? bits / 8 : (int?)null);
        if (width is not > 0) return false;
        widthBytes = width.Value;
        return true;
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
