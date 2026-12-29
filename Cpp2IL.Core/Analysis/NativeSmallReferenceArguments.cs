using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A one-word reference value can be constructed through its stack address and
// later passed in a GPR. Its address denotes storage across intervening writes.
internal static class NativeSmallReferenceArguments
{
    internal static void Bind(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, int> depths)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } pe
            || method.AppContext.InstructionSet is not InstructionSets.X86InstructionSet
            || method.UnderlyingPointer != 0 && !pe.IsExceptionHandlerFree(method.UnderlyingPointer)) return;
        var graph = method.ControlFlowGraph!;
        var addresses = NativeStackReturnBuffers.StackAddresses(graph, true);
        var dominance = new DominatorInfo(graph);
        var candidates = graph.Instructions.Where(instruction => instruction.IsCall)
            .Select(instruction => (Call: instruction, Target: Target(method, instruction)))
            .Where(pair => pair.Target is { IsStatic: false, IsVoid: true, Name: ".ctor", DeclaringType: { } type }
                && Supported(type) && !pair.Call.IsVirtualCall && !pair.Call.HasNativeReturnBuffer)
            .Select(pair => (pair.Call, Target: pair.Target!, Index: pair.Call.OpCode == OpCode.Call ? 2 : 1))
            .Where(pair => pair.Index < pair.Call.Operands.Count)
            .Select(pair => (pair.Call, pair.Target, pair.Index, Offset: NativeStackReturnBuffers.Address(pair.Call.Operands[pair.Index], addresses[pair.Call])))
            .Where(pair => pair.Offset != null).ToArray();

        foreach (var candidate in candidates)
        {
            var start = candidate.Offset!.Value;
            var type = candidate.Target.DeclaringType!;
            if (candidates.Count(pair => pair.Offset == start) != 1) continue;
            var zeros = graph.Instructions.Where(instruction => instruction is
                { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 64 } slot, Immediate { Value: 0 }] }
                && slot.Offset == start && Before(instruction, candidate.Call)).ToArray();
            if (zeros is not [var zero] || !PrivateHome(start, zero)) continue;
            var loads = graph.Instructions.Where(instruction => instruction is
                { OpCode: OpCode.Move, Operands: [Register, StackOffset { WidthBits: 64, IsFloatingPoint: false, RequiredAlignment: 0 } slot] }
                && slot.Offset == start).ToArray();
            if (loads.Length == 0 || loads.Any(load => !Before(candidate.Call, load) || !ValueArgument(load, type))) continue;
            var allowedLoads = new HashSet<Instruction>(loads);
            if (graph.Instructions.Any(instruction => EscapesOrOverlaps(instruction))) continue;
            NativeStackValueArguments.RequireStorageLayout(type, false, true);
            var storage = new Register(null, "native_reference_argument_" + start.ToString("X"))
                { IsStorage = true };
            zero.SetOperands(storage, new VectorZeroLiteral());
            candidate.Call.SetOperand(0, candidate.Target);
            candidate.Call.SetOperand(candidate.Index, new AddressOf(storage));
            foreach (var load in loads) load.SetOperand(1, storage);
            foreach (var instruction in graph.Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [Register, AddressOf { Target: StackOffset slot }] } && slot.Offset == start)
                    instruction.SetOperand(1, new AddressOf(storage));
            var types = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
            types[storage.Name] = type;
            method.PutExtraData(NativeStackReturnBuffers.TypesKey, types);

            bool EscapesOrOverlaps(Instruction instruction)
            {
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    var operand = instruction.Operands[index];
                    if (operand is StackOffset slot && slot.Offset < (long)start + 8 && start < (long)slot.Offset + System.Math.Max(1, slot.WidthBits / 8))
                    {
                        if (ReferenceEquals(instruction, zero) || allowedLoads.Contains(instruction)) continue;
                        return true;
                    }
                    if (operand is AddressOf { Target: StackOffset pointed } && pointed.Offset >= start && pointed.Offset < (long)start + 8)
                    {
                        if (pointed.Offset == start && (ReferenceEquals(instruction, candidate.Call) && index == candidate.Index
                            || instruction is { OpCode: OpCode.Move, Operands: [Register, AddressOf] } && index == 1)) continue;
                        return true;
                    }
                    if (operand is MemoryOperand { Base: Register pointer } memory && addresses[instruction].TryGetValue(pointer.Number, out var offset)
                        && offset + memory.Addend < (long)start + 8 && start < offset + memory.Addend + System.Math.Max(1, memory.WidthBits / 8)) return true;
                    if (operand is Register alias && addresses[instruction].TryGetValue(alias.Number, out var address) && address >= start && address < (long)start + 8)
                    {
                        if (instruction.DestinationOperandIndex == index && instruction.Destination is Register) continue;
                        if (address == start && ReferenceEquals(instruction, candidate.Call) && index == candidate.Index) continue;
                        if (instruction is { OpCode: OpCode.Move, Operands: [Register, Register] } && index == 1) continue;
                        return true;
                    }
                }
                return false;
            }
        }

        bool Before(Instruction first, Instruction second)
        {
            var firstBlock = graph.FindBlockByInstruction(first)!;
            var secondBlock = graph.FindBlockByInstruction(second)!;
            return firstBlock == secondBlock ? firstBlock.Instructions.IndexOf(first) < firstBlock.Instructions.IndexOf(second)
                : dominance.Dominates(firstBlock, secondBlock);
        }

        bool PrivateHome(int start, Instruction zero)
        {
            if ((start & 7) != 0) return false;
            if (start < 0) return depths.TryGetValue(zero, out var depth) && start >= depth + 32 && (long)start + 8 <= 0;
            return start is >= 8 and <= 32 && !method.ParameterOperands.OfType<StackOffset>()
                .Any(input => input.Offset < (long)start + 8 && start < (long)input.Offset + 8);
        }

        bool ValueArgument(Instruction load, TypeAnalysisContext type)
        {
            var block = graph.FindBlockByInstruction(load)!;
            var values = new HashSet<int> { ((Register)load.Operands[0]).Number };
            for (var index = block.Instructions.IndexOf(load) + 1; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction is { OpCode: OpCode.Move, Operands: [Register copied, Register source] } && values.Contains(source.Number))
                { values.Add(copied.Number); continue; }
                var reads = instruction.Operands.Select((operand, position) => (operand, position))
                    .Where(pair => !(pair.position == instruction.DestinationOperandIndex && instruction.Destination is Register)
                        && Registers(pair.operand).Any(register => values.Contains(register.Number))).ToArray();
                if (reads.Length != 0)
                {
                    var target = Target(method, instruction);
                    if (target == null || !instruction.IsCall || instruction.HasNativeReturnBuffer || instruction.NativeArgumentRegisters != null) return false;
                    var first = (instruction.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
                    return reads.All(pair => pair.operand is Register && pair.position >= first && pair.position - first < target.Parameters.Count
                        && NativeMethodInfoDispatchRecovery.SameType(type, target.Parameters[pair.position - first].ParameterType));
                }
                if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return) return false;
                if (instruction.Destination is Register destination) values.Remove(destination.Number);
                if (values.Count == 0) return false;
            }
            return false;
        }
    }

    private static bool Supported(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type is GenericInstanceTypeAnalysisContext || TypeSizes.UnboxedSize(type, 8) != 8
            || type.Definition?.HasCctor == true || type.Methods.Any(method => method.Name == ".cctor")) return false;
        return type.Fields.Where(field => !field.IsStatic).ToArray() is [var field] && field.Offset == 0
            && NativeReferenceValueCopies.IsReference(field.FieldType);
    }

    private static MethodAnalysisContext? Target(MethodAnalysisContext method, Instruction instruction) => instruction.IsCall && instruction.Operands.Count != 0
        ? instruction.Operands[0] is MethodAnalysisContext target ? target
            : instruction.Operands[0] is Immediate address && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                && candidates.Count == 1 ? candidates[0] : null
        : null;

    private static IEnumerable<Register> Registers(IOperand operand)
    {
        if (operand is Register register) yield return register;
        else if (operand is AddressOf addressed)
            foreach (var nested in Registers(addressed.Target)) yield return nested;
        else if (operand is MemoryOperand memory)
        {
            if (memory.Base is Register pointer) yield return pointer;
            if (memory.Index is Register index) yield return index;
        }
    }
}
