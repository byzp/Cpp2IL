using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A private vector spill can initialize four separately addressed floats.
// Preserve the snapshot at the original load before binding scalar stack slots.
internal static class NativePackedScalarStackCopies
{
    private sealed record Copy(Block Block, Instruction Load, MemoryOperand Source, Register Vector,
        List<(Block Block, Instruction Store, StackOffset Slot)> Stores);

    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.AppContext.InstructionSet is not X86InstructionSet
            || method.IsStatic || method.Parameters.Count != 0 || method.GenericParameters.Count != 0
            || method.ReturnType.FullName != "System.Int32"
            || method.DeclaringType is not { IsValueType: true, IsEnumType: false, GenericParameters.Count: 0 } owner
            || owner is GenericInstanceTypeAnalysisContext || method.ParameterOperands.FirstOrDefault() is not Register receiver)
            return false;
        var fields = owner.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0)
            .OrderBy(field => field.Offset).ToArray();
        if (fields.Length < 4 || fields.Any(field => field.FieldType.FullName != "System.Single")
            || fields.Where((field, index) => field.Offset != index * 4).Any()) return false;
        try { NativeStackValueArguments.RequireStorageLayout(owner, emitted: true, allowReferences: false); }
        catch (DecompilerException) { return false; }

        var graph = method.ControlFlowGraph!;
        var body = new List<(Block Block, Instruction Instruction)>();
        var visited = new HashSet<Block>();
        for (var block = graph.EntryBlock; block != graph.ExitBlock; block = block.Successors[0])
        {
            if (!visited.Add(block) || block.Successors.Count != 1) return false;
            body.AddRange(block.Instructions.Select(instruction => (block, instruction)));
        }
        // Only exact scalar receiver calls may observe these private slots.
        // Their speculative XMM operands are not actual native inputs.
        foreach (var (_, instruction) in body)
        {
            if (instruction.OpCode is OpCode.NotImplemented or OpCode.IndirectCall or OpCode.IndirectJump or OpCode.MemoryBarrier) return false;
            if (!instruction.IsCall) continue;
            if (instruction.IsVirtualCall || instruction.IsNonReturning || instruction.HasNativeReturnBuffer
                || instruction.Operands[0] is not Immediate target
                || !method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var callees)
                || callees.Count != 1 || callees[0] is not { IsStatic: false, Parameters.Count: 0, GenericParameters.Count: 0,
                    DeclaringType.FullName: "System.Single", ReturnType.FullName: "System.Int32" }) return false;
        }
        var aliases = new HashSet<int> { receiver.Number };
        var preserved = new HashSet<int>(body.SelectMany(item => item.Instruction.Operands.SelectMany(Registers))
            .Where(register => register.Name is "rbx" or "rbp" or "rsi" or "rdi" or "r12" or "r13" or "r14" or "r15")
            .Select(register => register.Number));
        var copies = new List<Copy>();
        for (var position = 0; position < body.Count; position++)
        {
            var (block, instruction) = body[position];
            if (instruction is { OpCode: OpCode.Move, Operands: [Register vector,
                    MemoryOperand { Base: Register source, Index: null, Scale: 0, WidthBits: 128, RequiredAlignment: 0,
                        IsLocalStorage: false } memory] }
                && aliases.Contains(source.Number) && memory.Addend >= 0 && memory.Addend % 4 == 0
                && memory.Addend <= fields.Length * 4L - 16)
            {
                var stores = new List<(Block, Instruction, StackOffset)>();
                var valid = true; var called = false;
                for (var next = position + 1; next < body.Count; next++)
                {
                    var (storeBlock, use) = body[next];
                    var reads = use.SourcesAndConstants.Any(operand => Registers(operand).Any(register => register.Number == vector.Number));
                    if (reads)
                    {
                        if (use.IsCall) { }
                        else if (!called && use is { OpCode: OpCode.Move,
                                     Operands: [StackOffset { WidthBits: 128, RequiredAlignment: 0 } slot, Register stored] }
                                 && stored.Number == vector.Number && slot.Offset < 0 && (long)slot.Offset + 16 <= 0)
                            stores.Add((storeBlock, use, slot));
                        else { valid = false; break; }
                    }
                    if (use.Destination is Register destination && destination.Number == vector.Number) break;
                    called |= use.IsCall;
                }
                if (valid && stores.Count != 0) copies.Add(new Copy(block, instruction, memory, vector, stores));
            }
            if (instruction.Destination is Register assigned)
            {
                var same = instruction is { OpCode: OpCode.Move, Operands: [_, Register moved] } && aliases.Contains(moved.Number);
                aliases.Remove(assigned.Number);
                if (same) aliases.Add(assigned.Number);
            }
            if (instruction.IsCall)
                aliases.IntersectWith(preserved);
        }
        if (copies.Count == 0 || !PrivateScalarUses(graph, body, copies)) return false;
        var ordinal = 0;
        var names = new HashSet<string>(body.SelectMany(item => item.Instruction.Operands.SelectMany(Registers)).Select(register => register.Name));
        foreach (var copy in copies)
        {
            var snapshots = new Register[4]; snapshots[0] = copy.Vector;
            for (var lane = 1; lane < 4; lane++)
            {
                string name; do name = "TEMP_PACKED_FLOAT_SNAPSHOT_" + ++ordinal; while (!names.Add(name));
                snapshots[lane] = new Register(null, name);
            }
            for (var lane = 0; lane < 4; lane++)
            {
                var memory = copy.Source; memory.Addend += lane * 4; memory.WidthBits = 32; memory.IsFloatingPoint = true;
                if (lane == 0) copy.Load.SetOperands(snapshots[lane], memory);
                else copy.Block.Instructions.Insert(copy.Block.Instructions.IndexOf(copy.Load) + lane,
                    new Instruction(copy.Load.Index, OpCode.Move, snapshots[lane], memory));
            }
            foreach (var (block, store, original) in copy.Stores)
            for (var lane = 0; lane < 4; lane++)
            {
                var slot = original; slot.Offset += lane * 4; slot.WidthBits = 32; slot.IsFloatingPoint = true;
                if (lane == 0) store.SetOperands(slot, snapshots[lane]);
                else block.Instructions.Insert(block.Instructions.IndexOf(store) + lane,
                    new Instruction(store.Index, OpCode.Move, slot, snapshots[lane]));
            }
        }
        return copies.Count != 0;
    }

    private static bool PrivateScalarUses(ISILControlFlowGraph graph, List<(Block Block, Instruction Instruction)> body, List<Copy> copies)
    {
        var windows = copies.SelectMany(copy => copy.Stores).Select(store => store.Slot.Offset).Distinct().ToArray();
        var stores = new HashSet<Instruction>(copies.SelectMany(copy => copy.Stores).Select(store => store.Store));
        var addresses = NativeStackReturnBuffers.StackAddresses(graph, windows: true);
        bool Overlaps(long offset, int width) => windows.Any(start => offset < start + 16L && start < offset + width);
        bool Contains(long offset, int width) => windows.Any(start => start <= offset && offset + width <= start + 16L);
        foreach (var (_, instruction) in body)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (operand is StackOffset stack && Overlaps(stack.Offset, Math.Max(1, stack.WidthBits / 8)))
            {
                if (stores.Contains(instruction) && index == 0) continue;
                if (stack.WidthBits is not (8 or 16 or 32 or 64) || !Contains(stack.Offset, stack.WidthBits / 8)) return false;
                continue;
            }
            if (operand is MemoryOperand memory && memory.Base is Register basis
                && addresses[instruction].TryGetValue(basis.Number, out var start))
            {
                var offset = (long)start + memory.Addend;
                if (!Overlaps(offset, Math.Max(1, memory.WidthBits / 8))) continue;
                if (memory.Index != null || memory.Scale != 0 || memory.WidthBits is not (8 or 16 or 32 or 64)
                    || !Contains(offset, memory.WidthBits / 8)) return false;
                continue;
            }
            var pointer = NativeStackReturnBuffers.Address(operand, addresses[instruction]);
            if (pointer is not { } pointed || !Overlaps(pointed, 1)) continue;
            if (instruction.IsCall)
            {
                // The only physical argument is Single's receiver. Ignore
                // speculative arguments; actual scalar addresses stay bounded.
                if (index == (instruction.OpCode == OpCode.Call ? 2 : 1) && !Contains(pointed, 4)) return false;
                continue;
            }
            if (index == 0 && instruction.Destination is Register) continue;
            if (instruction is { OpCode: OpCode.Move, Operands: [Register, _] } && index == 1) continue;
            return false;
        }
        return true;
    }

    private static IEnumerable<Register> Registers(IOperand operand) => operand switch
    {
        Register register => [register],
        MemoryOperand memory => (memory.Base == null ? [] : Registers(memory.Base)).Concat(memory.Index == null ? [] : Registers(memory.Index)),
        AddressOf address => Registers(address.Target),
        _ => [],
    };
}
