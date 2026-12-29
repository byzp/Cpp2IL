using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// MSVC can reuse its caller-provided argument slots for a complete small value
// after reading the incoming argument. Preserve the two storage lifetimes;
// taking the new value's address must not take the address of the CLR parameter.
internal static class NativeReusedArgumentStorage
{
    internal static void Bind(MethodAnalysisContext method,
        IReadOnlyList<(Instruction Call, int Operand, TypeAnalysisContext Type)> arguments,
        Dictionary<Instruction, Dictionary<int, int>> addresses)
    {
        var graph = method.ControlFlowGraph!;
        var known = arguments.ToDictionary(argument => (argument.Call, argument.Operand), argument => argument.Type);
        var homes = graph.Blocks.SelectMany(block => block.Instructions.Select((instruction, index) => (instruction, block, index)))
            .ToDictionary(pair => pair.instruction, pair => (pair.block, pair.index));
        DominatorInfo? dominators = null;
        var bound = new HashSet<int>();
        foreach (var argument in arguments)
        {
            var start = NativeStackReturnBuffers.Address(argument.Call.Operands[argument.Operand], addresses[argument.Call]);
            if (start is not { } offset || offset < 8 || offset % 8 != 0 || bound.Contains(offset)
                || NativeScalarValueLayout.MemoryWidth(argument.Type) != 64) continue;
            var incoming = method.Parameters.Where((_, index) => index + (method.IsStatic ? 0 : 1) < method.ParameterOperands.Count
                && method.ParameterOperands[index + (method.IsStatic ? 0 : 1)] is StackOffset slot && slot.Offset == offset).ToArray();
            // The four shadow slots and an exact 8-byte incoming argument are
            // caller-provided storage. Never include the native return address.
            if (offset >= 0x28 && incoming.Length != 1) continue;
            if (incoming.Length > 1 || incoming is [var input] && input.ParameterType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                && !NativeReferenceValueCopies.IsReference(input.ParameterType) && NativeScalarValueLayout.Width(input.ParameterType) != 8) continue;
            var writes = graph.Instructions.Where(instruction => instruction.OpCode == OpCode.Move
                && Access(instruction.Operands[0], addresses[instruction]) is { } access
                && access.Offset < offset + 8L && offset < access.Offset + System.Math.Max(1, access.Width / 8L)).ToArray();
            if (writes is not [var writer] || Access(writer.Operands[0], addresses[writer]) is not { Offset: var written, Width: 64, Floating: false }
                || written != offset || InCycle(homes[writer].block) || !Before(writer, argument.Call)) continue;
            var replacements = new List<(Instruction Instruction, int Operand, bool Address)>();
            var valid = true;
            foreach (var instruction in graph.Instructions)
            {
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    if (index == 0 && instruction.Destination is Register
                        || index == 1 && instruction.OpCode is OpCode.Call or OpCode.IndirectCall) continue;
                    var operand = instruction.Operands[index];
                    if (Access(operand, addresses[instruction]) is { } access
                        && access.Offset < offset + 8L && offset < access.Offset + System.Math.Max(1, access.Width / 8L))
                    {
                        if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                        { valid = false; break; }
                        if (access.Offset != offset || access.Width != 64 || access.Floating)
                        { valid = false; break; }
                        if (ReferenceEquals(instruction, writer) || Before(writer, instruction))
                            replacements.Add((instruction, index, false));
                        else if (incoming.Length != 1 || operand is not StackOffset || !Before(instruction, writer))
                        { valid = false; break; }
                        continue;
                    }
                    if (operand is MemoryOperand { Base: Register memoryBase, Index: not null }
                        && addresses[instruction].TryGetValue(memoryBase.Number, out var baseOffset) && baseOffset == offset)
                    { valid = false; break; }
                    var pointed = NativeStackReturnBuffers.Address(operand, addresses[instruction]);
                    if (pointed == null || pointed < offset || pointed >= offset + 8L) continue;
                    if (pointed != offset) { valid = false; break; }
                    if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                    {
                        if (instruction.HasNativeReturnBuffer || !Before(writer, instruction)
                            || !known.TryGetValue((instruction, index), out var type)
                            || !NativeMethodInfoDispatchRecovery.SameType(type, argument.Type))
                        { valid = false; break; }
                    }
                    else if (instruction.OpCode != OpCode.Move || index != 1 || instruction.Destination is not Register)
                    { valid = false; break; }
                    if (operand is AddressOf { Target: StackOffset }) replacements.Add((instruction, index, true));
                }
                if (!valid) break;
            }
            if (!valid || !replacements.Any(replacement => replacement.Address)) continue;
            var name = "native_reused_argument_" + offset.ToString("X");
            var types = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
            if (types.ContainsKey(name)) continue;
            var storage = new Register(null, name) { IsStorage = true, LocalStorageSizeBytes = 8 };
            types[name] = argument.Type;
            method.PutExtraData(NativeStackReturnBuffers.TypesKey, types);
            foreach (var replacement in replacements)
            {
                if (replacement.Address) replacement.Instruction.SetOperand(replacement.Operand, new AddressOf(storage));
                else replacement.Instruction.SetOperand(replacement.Operand,
                    new MemoryOperand(storage) { IsLocalStorage = true, WidthBits = 64 });
            }
            bound.Add(offset);
        }
        NativeShadowValueStorage.Bind(method, arguments, addresses, bound);

        bool Before(Instruction first, Instruction second) => homes[first].block == homes[second].block
            ? homes[first].index < homes[second].index
            : (dominators ??= new DominatorInfo(graph)).Dominates(homes[first].block, homes[second].block);

        bool InCycle(Block block)
        {
            var pending = new Stack<Block>(block.Successors);
            var seen = new HashSet<Block>();
            while (pending.Count != 0)
            {
                var current = pending.Pop();
                if (ReferenceEquals(current, block)) return true;
                if (!seen.Add(current)) continue;
                foreach (var successor in current.Successors) pending.Push(successor);
            }
            return false;
        }
    }

    private static (long Offset, int Width, bool Floating)? Access(IOperand operand, Dictionary<int, int> addresses)
        => operand switch
        {
            StackOffset slot => (slot.Offset, slot.WidthBits, slot.IsFloatingPoint),
            MemoryOperand { Base: Register register, Index: null, Scale: 0 } memory when addresses.TryGetValue(register.Number, out var offset)
                => (offset + memory.Addend, memory.WidthBits, memory.IsFloatingPoint),
            _ => null,
        };
}
