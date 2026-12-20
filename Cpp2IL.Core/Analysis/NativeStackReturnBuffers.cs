using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A native structure result is written into existing storage, rather than
// replacing an independent scalar stack slot. Bind it before SSA splits slots.
internal static class NativeStackReturnBuffers
{
    internal const string TypesKey = "NativeStackReturnBufferTypes";
    private sealed record Region(int Start, long Size, TypeAnalysisContext Type, Register Storage)
    {
        internal long End => Start + Size;
    }

    internal static void Bind(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        if (!graph.Instructions.Any(instruction => instruction.HasNativeReturnBuffer)) return;
        var states = StackAddresses(graph, method.AppContext.Binary is PE);
        var possibleStackPointers = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var instruction in graph.Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [Register destination, var source] }
                    && (source is AddressOf { Target: StackOffset } || source is Register copied && possibleStackPointers.Contains(copied.Number)))
                    changed |= possibleStackPointers.Add(destination.Number);
        }
        var regions = new List<Region>();
        foreach (var instruction in graph.Instructions)
        {
            if (!instruction.HasNativeReturnBuffer) continue;
            var target = instruction.Operands[0] as MethodAnalysisContext;
            if (target == null && instruction.Operands[0] is Immediate address
                && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                && candidates.Count == 1) target = candidates[0];
            if (target == null) continue; // later resolution must retain the address
            var offset = Address(instruction.NativeReturnBuffer!, states[instruction]);
            if (offset == null)
            {
                if (instruction.NativeReturnBuffer is Register pointer && possibleStackPointers.Contains(pointer.Number))
                    throw new DecompilerException("Cannot bind a path-dependent native stack return-buffer address");
                continue; // caller-owned argument/field/pointer, not private stack
            }
            var size = TypeSizes.UnboxedSize(target.ReturnType, method.AppContext.Binary.PointerSizeBytes);
            if (size <= 0 || offset.Value >= 0 || (long)offset.Value + size > 0)
                throw new DecompilerException("Cannot prove a private native stack return-buffer region");
            var existing = regions.FirstOrDefault(region => region.Start < (long)offset.Value + size && offset.Value < region.End);
            if (existing != null && (existing.Start != offset.Value || existing.Size != size || existing.Type.FullName != target.ReturnType.FullName))
                throw new DecompilerException("Cannot recover overlapping native stack return buffers with different layouts");
            if (existing == null)
                regions.Add(new Region(offset.Value, size, target.ReturnType,
                    new Register(null, "native_stack_buffer_" + (-offset.Value).ToString("X")) { IsStorage = true }));
            instruction.SetOperand(instruction.Operands.Count - 1, new AddressOf(new StackOffset(offset.Value)));
        }

        if (regions.Count == 0) return;
        var storageTypes = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(TypesKey) ?? []);
        foreach (var region in regions) storageTypes[region.Storage.Name] = region.Type;
        method.PutExtraData(TypesKey, storageTypes);
        foreach (var instruction in graph.Instructions)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            var addressed = operand as AddressOf;
            var slot = (addressed?.Target ?? operand) as StackOffset?;
            if (slot is { } stack)
            {
                var region = regions.FirstOrDefault(candidate => stack.Offset >= candidate.Start && stack.Offset < candidate.End);
                if (region == null)
                {
                    if (regions.Any(candidate => stack.WidthBits > 0 && stack.Offset < candidate.End
                        && (long)stack.Offset + stack.WidthBits / 8 > candidate.Start))
                        throw new DecompilerException("Native stack access crosses a return-buffer boundary");
                    continue;
                }
                if (addressed != null)
                {
                    if (stack.Offset != region.Start)
                        throw new DecompilerException("Cannot recover an interior native stack return-buffer address");
                    instruction.SetOperand(index, new AddressOf(region.Storage));
                }
                else
                {
                    if (stack.WidthBits <= 0 || (long)stack.Offset + stack.WidthBits / 8 > region.End)
                        throw new DecompilerException("Cannot prove the width of a native stack return-buffer access");
                    instruction.SetOperand(index, new MemoryOperand(region.Storage, addend: stack.Offset - region.Start)
                    {
                        WidthBits = stack.WidthBits, RequiredAlignment = stack.RequiredAlignment,
                        IsFloatingPoint = stack.IsFloatingPoint, SignExtend = stack.SignExtend, ClearUpper32 = stack.ClearUpper32,
                    });
                }
            }
            else if (operand is MemoryOperand { Base: Register baseRegister, Index: null, Scale: 0 } memory
                && states[instruction].TryGetValue(baseRegister.Number, out var baseOffset))
            {
                var offset = (long)baseOffset + memory.Addend;
                var region = regions.FirstOrDefault(candidate => offset >= candidate.Start && offset < candidate.End);
                if (region == null) continue;
                if (memory.WidthBits <= 0 || offset + memory.WidthBits / 8 > region.End)
                    throw new DecompilerException("Cannot prove an aliased native stack return-buffer access");
                memory.Base = region.Storage;
                memory.Addend = offset - region.Start;
                instruction.SetOperand(index, memory);
            }
        }
        NativeReturnBufferInitialization.Verify(method, storageTypes);
    }

    internal static int? Address(IOperand operand, Dictionary<int, int> state) => operand switch
    {
        AddressOf { Target: StackOffset stack } => stack.Offset,
        Register register when state.TryGetValue(register.Number, out var offset) => offset,
        _ => null,
    };

    internal static Dictionary<Instruction, Dictionary<int, int>> StackAddresses(ISILControlFlowGraph graph, bool windows)
    {
        var savedRegisters = new HashSet<int>(graph.Instructions.SelectMany(instruction => instruction.Operands).OfType<Register>()
            .Where(register => register.Name is "rbx" or "rbp" or "r12" or "r13" or "r14" or "r15"
                || windows && register.Name is "rsi" or "rdi").Select(register => register.Number));
        var outputs = graph.Blocks.ToDictionary(block => block, _ => new Dictionary<int, int>());
        var inputs = new Dictionary<Instruction, Dictionary<int, int>>();
        var queue = new Queue<Block>(graph.Blocks); var queued = new HashSet<Block>(graph.Blocks);
        var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) throw new DecompilerException("Native stack address analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = block == graph.EntryBlock || block.Predecessors.Count == 0 ? new Dictionary<int, int>()
                : new Dictionary<int, int>(outputs[block.Predecessors[0]]);
            foreach (var predecessor in block.Predecessors.Skip(1))
                foreach (var pair in state.ToArray())
                    if (!outputs[predecessor].TryGetValue(pair.Key, out var value) || value != pair.Value) state.Remove(pair.Key);
            foreach (var instruction in block.Instructions)
            {
                inputs[instruction] = new Dictionary<int, int>(state);
                int? address = null;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, var source] }) address = Address(source, state);
                if (instruction.Destination is Register destination)
                {
                    state.Remove(destination.Number);
                    if (address is { } offset) state[destination.Number] = offset;
                }
                if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                    foreach (var pair in state.ToArray())
                    {
                        if (!savedRegisters.Contains(pair.Key)) state.Remove(pair.Key);
                    }
            }
            if (state.Count == outputs[block].Count && state.All(pair => outputs[block].TryGetValue(pair.Key, out var value) && value == pair.Value)) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        return inputs;
    }
}
