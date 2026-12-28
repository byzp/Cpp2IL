using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// A reference Clear includes a conditional array clear. Do not recover just
// its count/version stores, or expose the BCL's private collection fields.
internal static class NativeReferenceListClearRecovery
{
    internal static bool Run(MethodAnalysisContext method, Func<GenericInstanceTypeAnalysisContext, NativeListClearRecovery.Clear?> find)
    {
        var graph = method.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(graph.Instructions);
        var changed = false;
        foreach (var block in graph.Blocks.ToArray())
        {
            var body = block.Instructions.Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
            for (var start = 0; start < body.Length; start++)
            {
                var load = body[start];
                if (CountLoad(load) is not { } count
                    || NativeListClearRecovery.Receiver(count.Storage) is not { Type: GenericInstanceTypeAnalysisContext type } receiver
                    || find(type) is not { ItemsOffset: { } itemsOffset, ArrayClear: { } arrayClear } clear
                    || !NativeListClearRecovery.Field(count.Storage, receiver, clear.SizeOffset, "_size")) continue;
                var region = new HashSet<Instruction> { load };
                var end = start + 1;
                if (end >= body.Length || body[end] is not { OpCode: OpCode.Move, Operands: [LocalVariable version, var versionStorage] }
                    || !NativeListClearRecovery.Field(versionStorage, receiver, clear.VersionOffset, "_version")) continue;
                region.Add(body[end++]);
                var value = version;
                if (end < body.Length && NativeListClearRecovery.Mask(body[end], value) is { } masked)
                { value = masked; region.Add(body[end++]); }
                if (end >= body.Length || body[end] is not { OpCode: OpCode.Add, Operands: [LocalVariable incremented, var input, Immediate { Value: 1 }] }
                    || !ReferenceEquals(input, value)) continue;
                value = incremented; region.Add(body[end++]);
                if (end < body.Length && NativeListClearRecovery.Mask(body[end], value) is { } truncated)
                { value = truncated; region.Add(body[end++]); }
                if (end + 1 >= body.Length
                    || body[end] is not { OpCode: OpCode.Move, Operands: [var versionTarget, var updated] }
                    || !ReferenceEquals(updated, value) || !NativeListClearRecovery.Field(versionTarget, receiver, clear.VersionOffset, "_version")
                    || body[end + 1] is not { OpCode: OpCode.Move, Operands: [var sizeTarget, Immediate { Value: 0 }] }
                    || !NativeListClearRecovery.Field(sizeTarget, receiver, clear.SizeOffset, "_size")) continue;
                region.Add(body[end++]); region.Add(body[end++]);
                if (body[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block join, var condition] } branch
                    || !SignedNonPositive(condition, count.Local, definitions, region)
                    || body.Skip(end).Any(instruction => !ReferenceEquals(instruction, branch) && !region.Contains(instruction))) continue;
                region.Add(branch);
                if (block.Successors.Count != 2 || !block.Successors.Contains(join)
                    || block.Successors.Single(successor => !ReferenceEquals(successor, join)) is not { } arm
                    || ReferenceEquals(arm, block) || ReferenceEquals(join, block) || ReferenceEquals(join, graph.ExitBlock)
                    || arm.Predecessors.Count != 1 || !ReferenceEquals(arm.Predecessors[0], block)
                    || arm.Successors.Count != 1 || !ReferenceEquals(arm.Successors[0], join)) continue;
                var armBody = arm.Instructions.Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
                if (armBody.Length == 0 || armBody[0] is not { OpCode: OpCode.Move, Operands: [LocalVariable array, var arrayStorage] } arrayLoad
                    || !Items(arrayStorage, receiver, type, itemsOffset)) continue;
                region.Add(arrayLoad);
                var armEnd = 1; var length = count.Local;
                while (armEnd < armBody.Length && NativeListClearRecovery.Mask(armBody[armEnd], length) is { } projected)
                { length = projected; region.Add(armBody[armEnd++]); }
                // Raw calls retain register identities and must prove their
                // ABI slots. Already remapped managed calls have no identities
                // but can still carry the unused hidden zero until trimming.
                if (armEnd >= armBody.Length || armBody[armEnd] is not { OpCode: OpCode.CallVoid, Operands: [var target, var argument, Immediate { Value: 0 }, var size, ..], IsNonReturning: false, IsVirtualCall: false, HasNativeReturnBuffer: false } arrayCall
                    || !ReferenceEquals(target, arrayClear) || !ReferenceEquals(argument, array) || !ReferenceEquals(size, length)
                    || arrayCall.Operands.Count != 4 && (arrayCall.Operands.Count != 5 || arrayCall.Operands[4] is not Immediate { Value: 0 })
                    || arrayCall.NativeArgumentRegisters != null && method.AppContext.InstructionSet.CallingConventionResolver?.HasManagedArgumentLayout(arrayCall, arrayClear) != true) continue;
                region.Add(arrayCall); armEnd++;
                if (armEnd < armBody.Length && armBody[armEnd] is { OpCode: OpCode.Jump, Operands: [var destination] } jump && ReferenceEquals(destination, join))
                { region.Add(jump); armEnd++; }
                if (armEnd != armBody.Length || !region.IsSubsetOf(body.Skip(start).Concat(armBody))) continue;
                var locals = new HashSet<LocalVariable>(region.Select(instruction => instruction.Destination).OfType<LocalVariable>());
                if (locals.Contains(receiver)
                    || locals.Any(local => !definitions.TryGetValue(local, out var definition) || !region.Contains(definition))
                    || region.Any(instruction => !ReferenceEquals(instruction, load) && instruction.Sources.OfType<LocalVariable>().Any(local => !locals.Contains(local)))
                    || graph.Instructions.Any(instruction => !region.Contains(instruction) && DeadCodeEliminator.UsedLocals(instruction).Any(locals.Contains))) continue;
                // All original storage reads/writes, the signed predicate and
                // the only conditional side effect have now been accounted for.
                load.OpCode = OpCode.CallVoid; load.SetOperands(clear.Method, receiver);
                foreach (var instruction in region.Where(instruction => !ReferenceEquals(instruction, load) && !ReferenceEquals(instruction, branch)))
                { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); }
                branch.OpCode = OpCode.Jump; branch.SetOperands(join);
                block.CalculateBlockType(); graph.RemoveEdge(block, arm);
                changed = true; break;
            }
        }
        if (changed) graph.RemoveUnreachableBlocks();
        return changed;
    }

    private static (LocalVariable Local, IOperand Storage)? CountLoad(Instruction instruction) => instruction switch
    {
        { OpCode: OpCode.Move, Operands: [LocalVariable local, var storage] } => (local, storage),
        { OpCode: OpCode.IntegerInsert, Operands: [LocalVariable local, _, var storage, Immediate { Value: 32 }, Immediate { Value: 0 }] } => (local, storage),
        _ => null,
    };

    private static bool Items(IOperand operand, LocalVariable receiver, GenericInstanceTypeAnalysisContext type, int offset) => operand switch
    {
        MemoryOperand { Base: var basis, Index: null, Scale: 0, Addend: var addend, WidthBits: 64, IsFloatingPoint: false, IsLocalStorage: false }
            => ReferenceEquals(basis, receiver) && addend == offset,
        FieldReference { Field: ConcreteGenericFieldAnalysisContext field, Local: var local, Offset: var addend }
            => ReferenceEquals(local, receiver) && addend == offset && field.Name == "_items" && !field.IsStatic
                && field.DeclaringType is GenericInstanceTypeAnalysisContext owner && ReferenceEquals(owner.GenericType, type.GenericType)
                && owner.GenericArguments.Count == 1 && ReferenceEquals(owner.GenericArguments[0], type.GenericArguments[0])
                && type.GenericType.Fields.Contains(field.BaseFieldContext)
                && field.FieldType is SzArrayTypeAnalysisContext array && ReferenceEquals(array.ElementType, type.GenericArguments[0]),
        _ => false,
    };

    private static bool SignedNonPositive(IOperand condition, LocalVariable count, Dictionary<LocalVariable, Instruction> definitions, HashSet<Instruction> region)
    {
        if (condition is not LocalVariable local || !definitions.TryGetValue(local, out var combine)
            || combine is not { OpCode: OpCode.Or, Operands: [_, var left, var right] }) return false;
        var proof = new HashSet<Instruction> { combine };
        if (!(Zero(left) && Negative(right) || Zero(right) && Negative(left))) return false;
        region.UnionWith(proof); return true;

        bool Zero(IOperand operand) => Test(operand, 0);
        bool Negative(IOperand operand)
        {
            if (operand is not LocalVariable sign || !definitions.TryGetValue(sign, out var compare)
                || compare is not { OpCode: OpCode.CheckNotEqual, Operands: [_, var first, var second] }) return false;
            if (!(Test(first, 3) && Overflow(second) || Test(second, 3) && Overflow(first))) return false;
            proof.Add(compare); return true;
        }
        bool Overflow(IOperand operand) => operand is Immediate { Value: 0 } || Test(operand, 2);
        bool Test(IOperand operand, int flag)
        {
            if (operand is not LocalVariable value || !definitions.TryGetValue(value, out var test)
                || test is not { OpCode: OpCode.IntegerTestFlag, Operands: [_, var first, var second, Immediate { Value: 32 }, Immediate kind] }
                || kind.Value != flag || !ReferenceEquals(first, count) || !ReferenceEquals(second, count)) return false;
            proof.Add(test); return true;
        }
    }
}
