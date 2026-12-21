using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A boxing helper reads the pointed value, not an SSA version of that value.
// Recover its exact scalar byte range while native stack addresses still exist.
internal static class NativeBoxedStackStorage
{
    internal static Dictionary<Instruction, StackOffset> Find(MethodAnalysisContext method,
        IReadOnlyDictionary<Instruction, int>? stackDepths)
    {
        var result = new Dictionary<Instruction, StackOffset>();
        if (stackDepths == null || method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet) return result;
        var cfg = method.ControlFlowGraph!;
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        var calls = cfg.Instructions.Where(instruction => instruction is { OpCode: OpCode.Call, Operands.Count: >= 4 }
            && (instruction.Operands[0] is StringLiteral { Value: "il2cpp_value_box" or "il2cpp_vm_object_box" }
                || instruction.Operands[0] is Immediate function && function.UnsignedValue != 0
                    && (function.UnsignedValue == keys.il2cpp_value_box || function.UnsignedValue == keys.il2cpp_vm_object_box))).ToArray();
        if (calls.Length == 0) return result;
        var addresses = NativeStackReturnBuffers.StackAddresses(cfg, true);
        var types = TypeStates(method);
        foreach (var instruction in calls)
        {
            if (instruction is not { OpCode: OpCode.Call, Operands: [var target, _, var classValue, var value, ..] }
                || instruction.IsVirtualCall || instruction.IsNonReturning || instruction.HasNativeReturnBuffer
                || !(target is StringLiteral { Value: "il2cpp_value_box" or "il2cpp_vm_object_box" }
                    || target is Immediate function && function.UnsignedValue != 0
                        && (function.UnsignedValue == keys.il2cpp_value_box || function.UnsignedValue == keys.il2cpp_vm_object_box))
                || instruction.NativeArgumentRegisters is { } registers
                    && (registers.Count < 2 || registers[0] != "rcx" || registers[1] != "rdx")
                || Type(classValue, types[instruction], method) is not { IsValueType: true } type
                || NativeScalarValueLayout.Width(type) is not { } width
                || NativeStackReturnBuffers.Address(value, addresses[instruction]) is not { } start
                || !stackDepths.TryGetValue(instruction, out var depth)) continue;
            var end = (long)start + width;
            var formal = method.ParameterOperands.OfType<StackOffset>().Any(slot => slot.Offset == start);
            if (!(start < 0 && start >= depth && end <= 0 || start >= 8 && end <= 0x28 || formal)) continue;
            result.Add(instruction, new StackOffset(start) { WidthBits = width * 8,
                IsFloatingPoint = type.FullName is "System.Single" or "System.Double" });
        }
        return result;
    }

    private static TypeAnalysisContext? Type(IOperand operand, Dictionary<int, TypeAnalysisContext> state, MethodAnalysisContext method)
    {
        if (operand is TypeAnalysisContext type) return type;
        if (operand is Register register) return state.TryGetValue(register.Number, out var value) ? value : null;
        if (operand is not MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } memory)
            return null;
        var usage = method.AppContext.LibCpp2IlContext.GetRawTypeGlobalByAddress(unchecked((ulong)memory.Addend));
        return usage is { Type: MetadataUsageType.TypeInfo, IsValid: true }
            ? method.AppContext.ResolveIl2CppType(usage.AsType()) : null;
    }

    private static Dictionary<Instruction, Dictionary<int, TypeAnalysisContext>> TypeStates(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var outputs = cfg.Blocks.ToDictionary(block => block, _ => new Dictionary<int, TypeAnalysisContext>());
        var states = new Dictionary<Instruction, Dictionary<int, TypeAnalysisContext>>();
        var queue = new Queue<Block>(cfg.Blocks); var queued = new HashSet<Block>(cfg.Blocks); var visits = 0;
        while (queue.Count != 0)
        {
            if (++visits > 500000) throw new DecompilerException("Boxing class analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = block == cfg.EntryBlock || block.Predecessors.Count == 0 ? new Dictionary<int, TypeAnalysisContext>()
                : new Dictionary<int, TypeAnalysisContext>(outputs[block.Predecessors[0]]);
            foreach (var predecessor in block.Predecessors.Skip(1))
                foreach (var pair in state.ToArray())
                    if (!outputs[predecessor].TryGetValue(pair.Key, out var value) || !ReferenceEquals(pair.Value, value)) state.Remove(pair.Key);
            foreach (var instruction in block.Instructions)
            {
                states[instruction] = new Dictionary<int, TypeAnalysisContext>(state);
                var type = instruction is { OpCode: OpCode.Move, Operands: [Register, var source] } ? Type(source, state, method) : null;
                if (instruction.Destination is Register destination)
                {
                    state.Remove(destination.Number);
                    if (type != null) state[destination.Number] = type;
                }
                if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
                    foreach (var name in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                        state.Remove(new Register(null, name).Number);
            }
            if (state.Count == outputs[block].Count && state.All(pair => outputs[block].TryGetValue(pair.Key, out var value)
                && ReferenceEquals(value, pair.Value))) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        return states;
    }
}
