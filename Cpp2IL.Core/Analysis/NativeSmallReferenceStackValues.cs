using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A scalar reference-bearing result still owns managed storage. A constructor
// changes its contents through an address, not by assigning an SSA register.
internal static class NativeSmallReferenceStackValues
{
    internal static void Bind(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, int> depths)
    {
        var type = method.ReturnType;
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.AppContext.InstructionSet is not InstructionSets.X86InstructionSet
            || !type.IsValueType
            || type is GenericInstanceTypeAnalysisContext || TypeSizes.UnboxedSize(type, 8) != 8
            || !NativeReferenceValueCopies.ContainsReferences(type)
            || type.Definition?.HasCctor == true || type.Methods.Any(method => method.Name == ".cctor")) return;
        var fields = type.Fields.Where(field => !field.IsStatic).ToArray();
        if (fields.Length != 1 || fields[0].Offset != 0 || !NativeReferenceValueCopies.IsReference(fields[0].FieldType)) return;
        var graph = method.ControlFlowGraph!;
        var body = new List<Instruction>();
        var seen = new HashSet<Graphs.Block>();
        for (var block = graph.EntryBlock; block != graph.ExitBlock; block = block.Successors[0])
        {
            if (!seen.Add(block) || block.Successors.Count != 1) return;
            body.AddRange(block.Instructions);
        }
        if (body.Any(instruction => instruction.Operands.SelectMany(Registers).Any(register => register.Name == "rsp"))) return;
        if (body.LastOrDefault() is not { OpCode: OpCode.Return, Operands: [Register returned] }) return;
        var load = body.LastOrDefault(instruction => instruction.Destination is Register destination && destination.Number == returned.Number);
        if (load is not { OpCode: OpCode.Move, Operands: [_, StackOffset { WidthBits: 64, IsFloatingPoint: false } slot] }) return;
        var loadIndex = body.IndexOf(load);
        var values = new HashSet<int> { returned.Number };
        foreach (var instruction in body.Skip(loadIndex + 1))
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [Register copied, Register source] } && values.Contains(source.Number))
            { values.Add(copied.Number); continue; }
            if (instruction is { OpCode: OpCode.Return, Operands: [Register result] } && values.Contains(result.Number)) continue;
            if (instruction.Operands.Where((_, index) => index != 0 || instruction.Destination is not Register)
                .SelectMany(Registers).Any(register => values.Contains(register.Number))) return;
            if (instruction.Destination is Register destination) values.Remove(destination.Number);
        }
        var addresses = NativeStackReturnBuffers.StackAddresses(graph, true);
        var constructors = body.Take(loadIndex).Where(Constructs).ToArray();
        if (constructors.Length != 1) return;
        var construction = constructors[0];
        var zero = body.Take(body.IndexOf(construction)).LastOrDefault(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [StackOffset written, Immediate { Value: 0 }] }
            && written.Offset == slot.Offset && written.WidthBits == 64);
        if (zero == null && !InitializesCompleteValue(Target(construction)!))
            throw new DecompilerException("Cannot preserve native reference constructor storage without an initial value or a complete native constructor write");
        var first = zero ?? body.Take(body.IndexOf(construction) + 1).LastOrDefault(instruction => instruction.Operands
            .Any(operand => operand is AddressOf { Target: StackOffset addressed } && addressed.Offset == slot.Offset));
        if (first == null) return;
        var firstIndex = body.IndexOf(first);
        if (slot.Offset < 0)
        {
            if (!depths.TryGetValue(first, out var depth) || slot.Offset < depth + 32 || (long)slot.Offset + 8 > 0) return;
        }
        else if (!method.Parameters.Where((parameter, index) => index + (method.IsStatic ? 0 : 1) < method.ParameterOperands.Count
            && method.ParameterOperands[index + (method.IsStatic ? 0 : 1)] is StackOffset input && input.Offset == slot.Offset
            && NativeReferenceValueCopies.IsReference(parameter.ParameterType)).Any()) return;
        // Earlier scalar reads belong to the incoming parameter. An earlier
        // address could keep observing that storage across the new lifetime.
        foreach (var prefix in body.Take(firstIndex))
        foreach (var operand in prefix.Operands)
            if (operand is AddressOf { Target: StackOffset pointed } && !SeparateReturnBuffer(pointed)) return;
        Instruction? constructor = null;
        for (var index = firstIndex + (zero != null ? 1 : 0); index < body.Count; index++)
        {
            var instruction = body[index];
            if (ReferenceEquals(instruction, load)) continue;
            var receiverIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            var constructs = index < loadIndex && Constructs(instruction);
            if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
            {
                if (!constructs || constructor != null) return;
                constructor = instruction;
            }
            for (var operandIndex = 0; operandIndex < instruction.Operands.Count; operandIndex++)
            {
                var operand = instruction.Operands[operandIndex];
                if (operand is AddressOf { Target: StackOffset addressed } && addressed.Offset != slot.Offset) return;
                if (operand is StackOffset access && access.Offset < (long)slot.Offset + 8
                    && slot.Offset < (long)access.Offset + System.Math.Max(1, access.WidthBits / 8)) return;
                if (operand is MemoryOperand { Base: Register pointer } memory && addresses[instruction].TryGetValue(pointer.Number, out var offset)
                    && offset + memory.Addend < (long)slot.Offset + 8 && slot.Offset < offset + memory.Addend + System.Math.Max(1, memory.WidthBits / 8)) return;
                if (NativeStackReturnBuffers.Address(operand, addresses[instruction]) != slot.Offset) continue;
                if (constructs && operandIndex == receiverIndex) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [Register, _] } && operandIndex == 1) continue;
                return;
            }
        }
        if (constructor == null) return;
        // Do not silently turn a reference lane used as an integer into a
        // structure. This narrow path consumes it as the complete result.
        NativeStackValueArguments.RequireStorageLayout(type, false, true);
        var storage = new Register(null, "native_reference_result_" + slot.Offset.ToString("X")) { IsStorage = true };
        var types = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
        types[storage.Name] = type;
        method.PutExtraData(NativeStackReturnBuffers.TypesKey, types);
        zero?.SetOperands(storage, new VectorZeroLiteral());
        constructor.SetOperand(0, Target(construction)!);
        constructor.SetOperand(1, new AddressOf(storage));
        load.SetOperand(1, storage);
        foreach (var instruction in body.Skip(firstIndex).Take(loadIndex - firstIndex))
        for (var index = 0; index < instruction.Operands.Count; index++)
            if (instruction.Operands[index] is AddressOf { Target: StackOffset addressed } && addressed.Offset == slot.Offset)
                instruction.SetOperand(index, new AddressOf(storage));

        bool Constructs(Instruction instruction) => Target(instruction) is { IsStatic: false, IsVoid: true, Name: ".ctor" } target
            && target.DeclaringType?.FullName == type.FullName && instruction.OpCode == OpCode.CallVoid
            && !instruction.IsVirtualCall && !instruction.HasNativeReturnBuffer && instruction.Operands.Count > 1
            && NativeStackReturnBuffers.Address(instruction.Operands[1], addresses[instruction]) == slot.Offset;

        bool SeparateReturnBuffer(StackOffset pointed)
        {
            foreach (var call in body.Take(firstIndex).Where(instruction => instruction.HasNativeReturnBuffer))
            {
                var target = Target(call);
                if (target == null || NativeStackReturnBuffers.Address(call.NativeReturnBuffer!, addresses[call]) != pointed.Offset
                    || !NativeReturnBufferInitialization.HasCompleteValueOutput(target)) continue;
                var size = TypeSizes.UnboxedSize(target.ReturnType, method.AppContext.Binary.PointerSizeBytes);
                if (size <= 0 || pointed.Offset < (long)slot.Offset + 8 && slot.Offset < (long)pointed.Offset + size) continue;
                // An address to another proved buffer may only be copied or
                // passed as that exact output. Do not permit a prior escape.
                foreach (var instruction in body.Take(firstIndex))
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    if (index == 0 && instruction.Destination is Register) continue;
                    if (NativeStackReturnBuffers.Address(instruction.Operands[index], addresses[instruction]) != pointed.Offset) continue;
                    if (instruction.OpCode == OpCode.Move && instruction.Destination is Register) continue;
                    if (ReferenceEquals(instruction, call) && index == instruction.Operands.Count - 1) continue;
                    return false;
                }
                return true;
            }
            return false;
        }

        MethodAnalysisContext? Target(Instruction instruction)
        {
            if (!instruction.IsCall) return null;
            if (instruction.Operands[0] is MethodAnalysisContext known) return known;
            return instruction.Operands[0] is Immediate address && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                && candidates.Count == 1 ? candidates[0] : null;
        }

        static IEnumerable<Register> Registers(IOperand operand)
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

    // No CLR zero may replace a native byte read. Admit an unseeded value only
    // when its entire reference field is written directly from the matching
    // argument, with no old-value read or other instruction before the return.
    internal static bool InitializesCompleteValue(MethodAnalysisContext constructor)
    {
        var type = constructor.DeclaringType;
        if (constructor.AppContext.Binary is not PE { is32Bit: false } || constructor.AppContext.InstructionSet is not InstructionSets.X86InstructionSet
            || constructor.IsStatic || !constructor.IsVoid || constructor.Name != ".ctor" || type is not { IsValueType: true }
            || type is GenericInstanceTypeAnalysisContext || type.Definition?.HasCctor == true || type.Methods.Any(method => method.Name == ".cctor")
            || TypeSizes.UnboxedSize(type, 8) != 8 || constructor.Parameters.Count != 1) return false;
        var fields = type.Fields.Where(field => !field.IsStatic).ToArray();
        if (fields.Length != 1 || fields[0].Offset != 0 || !NativeReferenceValueCopies.IsReference(fields[0].FieldType)
            || fields[0].FieldType.FullName != constructor.Parameters[0].ParameterType.FullName) return false;
        constructor.EnsureRawBytes();
        if (constructor.RawBytes.Length == 0) return false;
        var body = constructor.AppContext.InstructionSet.GetIsilFromMethod(constructor).Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
        var parameters = constructor.AppContext.InstructionSet.GetParameterOperandsFromMethod(constructor);
        return parameters.Count >= 2 && body is
            [{ OpCode: OpCode.Move, Operands: [MemoryOperand { Base: Register receiver, Index: null, Scale: 0, Addend: 0,
                WidthBits: 64, RequiredAlignment: 0, IsFloatingPoint: false }, Register input] }, { OpCode: OpCode.Return, Operands.Count: 0 }]
            && Equals(receiver, parameters[0]) && Equals(input, parameters[1]);
    }
}
