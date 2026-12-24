using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Native klass identity is CLR runtime-type identity. Materialize Type only
// when every use of the complete captured-header/copy component is equality.
// Keep GetType at each original header read, including its null failure.
internal static class ExactTypeIdentityRecovery
{
    private sealed class Group(Instruction header, LocalVariable receiver)
    {
        internal readonly Instruction Header = header;
        internal readonly LocalVariable Receiver = receiver;
        internal readonly HashSet<LocalVariable> Values = [(LocalVariable)header.Destination!];
        internal readonly HashSet<Group> Dependencies = [];
        internal readonly HashSet<Instruction> Comparisons = [];
        internal readonly List<(Instruction AddIns, Instruction CallIns, LocalVariable Value)> ReflectionCalls = [];
        internal bool Valid = true;
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var instructions = graph.Instructions;
        var bits = method.AppContext.Binary.PointerSizeBytes * 8;
        if (!instructions.Any(instruction => Equality(instruction, bits))) return false;
        var definitions = MetadataValueProof.Definitions(instructions);
        var groups = instructions.Where(instruction => instruction is { OpCode: OpCode.Move, Destination: LocalVariable }
                && definitions.TryGetValue((LocalVariable)instruction.Destination!, out var definition) && ReferenceEquals(instruction, definition)
                && instruction.Operands[1] is MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0, Addend: 0,
                    IsFloatingPoint: false, SignExtend: false, IsLocalStorage: false } memory
                && memory.WidthBits == bits && (bits == 32 || !memory.ClearUpper32) && ManagedObject(receiver.Type))
            .Select(instruction => new Group(instruction, (LocalVariable)((MemoryOperand)instruction.Operands[1]).Base!)).ToArray();
        if (groups.Length == 0) return false;
        var blocks = graph.Blocks.SelectMany(block => block.Instructions.Select((instruction, index) => (instruction, block, index)))
            .ToDictionary(value => value.instruction, value => (value.block, value.index));
        var dominators = new DominatorInfo(graph);
        bool Dominates(Instruction definition, Instruction reader) => blocks.TryGetValue(definition, out var before)
            && blocks.TryGetValue(reader, out var after) && (before.block == after.block ? before.index < after.index
                : dominators.Dominates(before.block, after.block));
        var readers = new Dictionary<LocalVariable, HashSet<Instruction>>();
        foreach (var instruction in instructions)
        foreach (var local in DeadCodeEliminator.UsedLocals(instruction))
        {
            if (!readers.TryGetValue(local, out var uses)) readers[local] = uses = [];
            uses.Add(instruction);
        }
        var owners = new Dictionary<LocalVariable, Group>();
        foreach (var group in groups)
        {
            var pending = new Queue<LocalVariable>(); pending.Enqueue((LocalVariable)group.Header.Destination!);
            while (pending.Count != 0)
            {
                var value = pending.Dequeue(); owners[value] = group;
                if (!readers.TryGetValue(value, out var uses)) continue;
                foreach (var use in uses)
                    if (use is { OpCode: OpCode.Move, Operands: [LocalVariable alias, LocalVariable source] }
                        && ReferenceEquals(source, value) && definitions.TryGetValue(alias, out var definition)
                        && ReferenceEquals(definition, use) && Dominates(definitions[value], use) && group.Values.Add(alias)) pending.Enqueue(alias);
            }
        }
        TypeAnalysisContext? ConstantType(IOperand value, Instruction reader)
        {
            var seen = new HashSet<LocalVariable>();
            while (value is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] } && Dominates(definition, reader))
            { value = source; reader = definition; }
            if (value is RuntimeClassTypeAnalysisContext klass) value = klass.RepresentedType;
            return value is TypeAnalysisContext type && MetadataValueProof.IsClosedClassToken(type) ? type : null;
        }
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var byvalArgOffset = 4L * ptrSize;
        var getTypeObjVa = method.AppContext.GetOrCreateKeyFunctionAddresses().il2cpp_vm_reflection_get_type_object;
        foreach (var group in groups)
        foreach (var value in group.Values)
        {
            if (!readers.TryGetValue(value, out var uses)) continue;
            foreach (var use in uses)
            {
                if (!Dominates(definitions[value], use)) { group.Valid = false; continue; }
                if (use is { OpCode: OpCode.Move, Operands: [LocalVariable alias, LocalVariable source] }
                    && ReferenceEquals(source, value) && group.Values.Contains(alias)) continue;
                // Accept `&klass->byval_arg` (`Add typePtr, value, 4*ptrSize`) used solely as the argument to
                // `il2cpp_vm_reflection_get_type_object` (returning the exact same runtime `System.Type` object).
                if (use is { OpCode: OpCode.Add, Operands: [LocalVariable typePtr, LocalVariable addBase, Immediate { Value: var addOff }] }
                    && ReferenceEquals(addBase, value) && addOff == byvalArgOffset
                    && definitions.TryGetValue(typePtr, out var tpDef) && ReferenceEquals(tpDef, use)
                    && readers.TryGetValue(typePtr, out var tpUses) && tpUses.Count > 0
                    && tpUses.All(u => IsReflectionGetTypeObjectCall(u, typePtr, getTypeObjVa) && Dominates(use, u)))
                {
                    foreach (var callUse in tpUses)
                        group.ReflectionCalls.Add((use, callUse, value));
                    continue;
                }
                if (!Equality(use, bits) || !ReferenceEquals(use.Operands[1], value) && !ReferenceEquals(use.Operands[2], value))
                { group.Valid = false; continue; }
                var other = ReferenceEquals(use.Operands[1], value) ? use.Operands[2] : use.Operands[1];
                if (other is LocalVariable local && owners.TryGetValue(local, out var dependency)) group.Dependencies.Add(dependency);
                else if (ConstantType(other, use) == null) { group.Valid = false; continue; }
                group.Comparisons.Add(use);
            }
        }
        // A bad raw-pointer reader of either side rejects their whole connected
        // comparison component, rather than mixing Type and native klass values.
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var group in groups)
                if (group.Valid && (group.Comparisons.Count == 0 || group.Dependencies.Any(dependency => !dependency.Valid)))
                { group.Valid = false; changed = true; }
        }
        var accepted = groups.Where(group => group.Valid).ToArray();
        if (accepted.Length == 0) return false;
        foreach (var comparison in accepted.SelectMany(group => group.Comparisons).Distinct())
        {
            var left = comparison.Operands[1]; var right = comparison.Operands[2];
            if (left is not LocalVariable localLeft || !owners.ContainsKey(localLeft)) left = ConstantType(left, comparison)!;
            if (right is not LocalVariable localRight || !owners.ContainsKey(localRight)) right = ConstantType(right, comparison)!;
            if (comparison.OpCode == OpCode.IntegerCompareFlag) comparison.OpCode = OpCode.CheckEqual;
            comparison.SetOperands(comparison.Operands[0], left, right);
        }
        foreach (var group in accepted)
        {
            group.Header.OpCode = OpCode.GetType;
            group.Header.SetOperands(group.Header.Operands[0], group.Receiver);
            foreach (var value in group.Values) value.Type = method.AppContext.SystemTypes.SystemTypeType;
            foreach (var (addIns, callIns, val) in group.ReflectionCalls)
            {
                if (callIns.Destination is LocalVariable callDst)
                {
                    callIns.OpCode = OpCode.Move;
                    callIns.SetOperands(callDst, val);
                    callIns.NativeArgumentRegisters = null;
                    callIns.NativeStackArgumentOffsets = null;
                    callDst.Type = method.AppContext.SystemTypes.SystemTypeType;
                }
                addIns.OpCode = OpCode.Nop;
                addIns.SetOperands();
            }
        }
        return true;
    }

    private static bool IsReflectionGetTypeObjectCall(Instruction ins, LocalVariable typePtr, ulong getTypeObjVa)
    {
        if (ins.OpCode != OpCode.Call || ins.Operands.Count < 3 || ins.Destination is not LocalVariable)
            return false;
        var isTarget = ins.Operands[0] is StringLiteral { Value: "il2cpp_vm_reflection_get_type_object" }
            || (getTypeObjVa != 0 && ins.Operands[0] is Immediate { UnsignedValue: var va } && va == getTypeObjVa);
        return isTarget && ReferenceEquals(ins.Operands[2], typePtr);
    }

    private static bool Equality(Instruction instruction, int bits) => instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
        && instruction.Operands.Count == 3 || instruction is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, _, _, Immediate width, Immediate { Value: (int)IntegerFlag.Zero }] }
            && width.Value == bits;

    private static bool ManagedObject(TypeAnalysisContext? type) => type is { IsValueType: false }
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext);
}
