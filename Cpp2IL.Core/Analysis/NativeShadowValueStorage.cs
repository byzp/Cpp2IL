using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// The incoming Win64 home area is private scratch once its contents have
// been defined. Preserve one address across split stores and loop iterations.
internal static class NativeShadowValueStorage
{
    internal static void Bind(MethodAnalysisContext method,
        IReadOnlyList<(Instruction Call, int Operand, TypeAnalysisContext Type)> arguments,
        Dictionary<Instruction, Dictionary<int, int>> addresses, HashSet<int> bound)
    {
        var graph = method.ControlFlowGraph!;
        var instructions = graph.Instructions;
        var known = arguments.ToDictionary(argument => (argument.Call, argument.Operand), argument => argument.Type);
        var attempted = new HashSet<int>();
        foreach (var argument in arguments)
        {
            var offset = NativeStackReturnBuffers.Address(argument.Call.Operands[argument.Operand], addresses[argument.Call]);
            if (offset is not (>= 8 and <= 0x20) || offset.Value % 8 != 0 || bound.Contains(offset.Value)
                || NativeScalarValueLayout.MemoryWidth(argument.Type) != 64 || NativeReferenceValueCopies.ContainsReferences(argument.Type)) continue;
            try { NativeStackValueArguments.RequireStorageLayout(argument.Type, false, false); }
            catch (DecompilerException) { continue; }
            var start = offset.Value;
            if (!attempted.Add(start)) continue;
            var replacements = new List<(Instruction Instruction, int Index, MemoryOperand? Memory)>();
            var effects = new Dictionary<Instruction, (int Read, int Write)>();
            var valid = true;
            foreach (var instruction in instructions)
            {
                var read = 0; var write = 0;
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    var operand = instruction.Operands[index];
                    if (Access(operand, addresses[instruction]) is { } memory && memory.Offset < start + 8L
                        && start < memory.Offset + Math.Max(1, memory.Width / 8L))
                    {
                        if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall
                            || memory.Width is not (8 or 16 or 32 or 64) || memory.Offset < start || memory.Offset + memory.Width / 8L > start + 8
                            || memory.Operand.RequiredAlignment != 0) { valid = false; break; }
                        var relative = checked((int)(memory.Offset - start));
                        var bits = ((1 << (memory.Width / 8)) - 1) << relative;
                        if (instruction.OpCode == OpCode.Move && index == 0) write |= bits;
                        else read |= bits;
                        var replacement = memory.Operand;
                        replacement.Base = null; replacement.Addend = relative;
                        replacement.IsLocalStorage = relative == 0 && memory.Width == 64;
                        replacements.Add((instruction, index, replacement));
                        continue;
                    }
                    var nested = operand is AddressOf address ? address.Target : operand;
                    // An unknown index can reach this storage even when the
                    // known frame base lies outside its eight-byte window.
                    if (nested is MemoryOperand { Base: Register frameBase, Index: not null }
                        && addresses[instruction].ContainsKey(frameBase.Number))
                    { valid = false; break; }
                    if (nested is MemoryOperand { Base: Register pointer }
                        && addresses[instruction].TryGetValue(pointer.Number, out var pointerOffset) && pointerOffset >= start && pointerOffset < start + 8)
                    { valid = false; break; }
                    if (nested is MemoryOperand { Index: Register addressIndex }
                        && addresses[instruction].TryGetValue(addressIndex.Number, out var indexOffset) && indexOffset >= start && indexOffset < start + 8)
                    { valid = false; break; }
                    var pointed = NativeStackReturnBuffers.Address(operand, addresses[instruction]);
                    if (pointed == null || pointed < start || pointed >= start + 8) continue;
                    if (index == instruction.DestinationOperandIndex && instruction.Destination is Register) continue;
                    if (pointed != start) { valid = false; break; }
                    if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                    {
                        if (instruction.HasNativeReturnBuffer || instruction.NativeArgumentRegisters != null
                            || !known.TryGetValue((instruction, index), out var type)
                            || !NativeMethodInfoDispatchRecovery.SameType(type, argument.Type)) { valid = false; break; }
                        read |= 0xff;
                    }
                    else if (instruction.OpCode != OpCode.Move || index != 1 || instruction.Destination is not Register)
                    { valid = false; break; }
                    if (operand is AddressOf) replacements.Add((instruction, index, null));
                }
                if (!valid) break;
                if (read != 0 || write != 0) effects[instruction] = (read, write);
            }
            if (!valid || !replacements.Any(replacement => replacement.Memory == null) || !Initialized(graph, effects)) continue;
            var name = "native_reused_argument_" + start.ToString("X");
            var types = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
            if (types.ContainsKey(name)) continue;
            var storage = new Register(null, name) { IsStorage = true, LocalStorageSizeBytes = 8 };
            foreach (var replacement in replacements)
            {
                if (replacement.Memory is not { } memory) replacement.Instruction.SetOperand(replacement.Index, new AddressOf(storage));
                else { memory.Base = storage; replacement.Instruction.SetOperand(replacement.Index, memory); }
            }
            types[name] = argument.Type; method.PutExtraData(NativeStackReturnBuffers.TypesKey, types);
            bound.Add(start);
        }
    }

    private static bool Initialized(ISILControlFlowGraph graph, Dictionary<Instruction, (int Read, int Write)> effects)
    {
        var output = graph.Blocks.ToDictionary(block => block, block => block == graph.EntryBlock ? 0 : 0xff);
        var inputs = new Dictionary<Block, int>();
        var queue = new Queue<Block>(graph.Blocks); var queued = new HashSet<Block>(graph.Blocks); var visits = 0;
        while (queue.Count != 0)
        {
            if (++visits > 500000) return false;
            var block = queue.Dequeue(); queued.Remove(block);
            var state = block == graph.EntryBlock || block.Predecessors.Count == 0 ? 0 : 0xff;
            foreach (var predecessor in block.Predecessors) state &= output[predecessor];
            inputs[block] = state;
            foreach (var instruction in block.Instructions) if (effects.TryGetValue(instruction, out var effect)) state |= effect.Write;
            if (state == output[block]) continue;
            output[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        foreach (var block in graph.Blocks)
        {
            var state = inputs[block];
            foreach (var instruction in block.Instructions)
                if (effects.TryGetValue(instruction, out var effect))
                {
                    if ((state & effect.Read) != effect.Read) return false;
                    state |= effect.Write;
                }
        }
        return true;
    }

    private static (long Offset, int Width, MemoryOperand Operand)? Access(IOperand operand, Dictionary<int, int> addresses) => operand switch
    {
        StackOffset slot => (slot.Offset, slot.WidthBits, new MemoryOperand { WidthBits = slot.WidthBits, IsFloatingPoint = slot.IsFloatingPoint,
            SignExtend = slot.SignExtend, ClearUpper32 = slot.ClearUpper32, RequiredAlignment = slot.RequiredAlignment }),
        MemoryOperand { Base: Register register, Index: null, Scale: 0 } memory when addresses.TryGetValue(register.Number, out var offset)
            => (offset + memory.Addend, memory.WidthBits, memory),
        _ => null,
    };
}
