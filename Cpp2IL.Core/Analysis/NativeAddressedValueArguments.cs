using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Calls resolved after stack binding can retain the address of a private
// aggregate copy. A managed by-value signature consumes the copy's value.
internal static class NativeAddressedValueArguments
{
    internal const string CopiesKey = "NativeAddressedValueCopies";
    internal const string CallFramesKey = "NativeAddressedValueCallFrames";
    internal readonly record struct NativeCopy(int Offset, int WidthBits, int FrameDepth, int RequiredAlignment = 0);

    internal static void Capture(MethodAnalysisContext method, Func<Instruction, int?> depthAt)
    {
        method.RemoveExtraData(CopiesKey);
        method.RemoveExtraData(CallFramesKey);
        if (method.AppContext?.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet) return;
        var copies = new Dictionary<Instruction, NativeCopy>();
        var frames = new Dictionary<Instruction, int>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if ((instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
                && depthAt(instruction) is { } frame) frames.Add(instruction, frame);
            if (instruction is { OpCode: OpCode.Move, Operands: [StackOffset slot, _] }
                && depthAt(instruction) is { } depth)
                copies.Add(instruction, new NativeCopy(slot.Offset, slot.WidthBits, depth, slot.RequiredAlignment));
        }
        if (copies.Count == 0) return;
        method.PutExtraData(CopiesKey, copies);
        method.PutExtraData(CallFramesKey, frames);
    }

    internal static void Recover(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet) return;
        var graph = method.ControlFlowGraph!;
        var plans = new Dictionary<(Instruction Call, int Index), LocalVariable>();
        foreach (var call in graph.Instructions)
        {
            if (!call.IsCall || call.Operands[0] is not MethodAnalysisContext target) continue;
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            for (var parameter = 0; parameter < target.Parameters.Count && first + parameter < call.Operands.Count; parameter++)
            {
                var expected = target.Parameters[parameter].ParameterType;
                if (!expected.IsValueType || expected.IsEnumType || TypeSizes.UnboxedSize(expected, 8) <= 8
                    || call.Operands[first + parameter] is not AddressOf { Target: LocalVariable local }) continue;
                if (local.Type == null || !NativeMethodInfoDispatchRecovery.SameType(local.Type, expected)
                    || local.IsThis || local.ParameterIndex != null || local.Register.IsStorage
                    || local.Register.LocalStorageSizeBytes != 0)
                    throw new DecompilerException("Cannot prove an exact private addressed native value argument");
                NativeStackValueArguments.RequireLayout(expected, emitted: true, allowReferences: true);
                plans.Add((call, first + parameter), local);
            }
        }
        if (plans.Count == 0) return;

        foreach (var local in plans.Values.Distinct())
        {
            // Each lifetime may be consumed once. An independent full copy
            // starts another lifetime, as when a compiler reuses a stack slot.
            foreach (var instruction in graph.Instructions)
            {
                var uses = instruction.Operands.Select((operand, index) => (operand, index))
                    .Where(pair => Instruction.EnumerateOperandLocals(pair.operand).Contains(local)).ToArray();
                if (uses.Length == 0) continue;
                if (uses.Length == 1 && uses[0].index == 0 && IsCopy(instruction, local)) continue;
                if (uses.Length != 1 || !plans.TryGetValue((instruction, uses[0].index), out var planned)
                    || !ReferenceEquals(planned, local) || !HasPrivateCopy(method, instruction, local))
                    throw new DecompilerException("Addressed native value storage is incomplete, shared or observable");
            }
        }

        // Keep refusals atomic: no call changes until every storage use passes.
        foreach (var plan in plans) plan.Key.Call.SetOperand(plan.Key.Index, plan.Value);
    }

    private static bool HasPrivateCopy(MethodAnalysisContext method, Instruction call, LocalVariable local)
    {
        var graph = method.ControlFlowGraph!;
        var block = graph.FindBlockByInstruction(call)!;
        if (method.GetExtraData<Dictionary<Instruction, int>>(CallFramesKey) is not { } frames
            || !frames.TryGetValue(call, out var callFrame)) return false;
        for (var index = block.Instructions.IndexOf(call) - 1; index >= 0; index--)
        {
            var previous = block.Instructions[index];
            if (IsCopy(previous, local))
                return CompleteNativeCopy(method, previous, local, callFrame)
                    && CompleteSource(previous.Operands[1], block, index, local.Type!, method, []);
            if (previous.IsCall || previous.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier
                || previous.Operands.Any(operand => Instruction.EnumerateOperandLocals(operand).Contains(local))) return false;
        }
        return false;
    }

    private static bool CompleteNativeCopy(MethodAnalysisContext method, Instruction instruction, LocalVariable local, int callFrame)
    {
        var size = TypeSizes.UnboxedSize(local.Type!, 8);
        if (method.GetExtraData<Dictionary<Instruction, NativeCopy>>(CopiesKey) is not { } copies
            || !copies.TryGetValue(instruction, out var copy) || copy.WidthBits != size * 8
            || copy.Offset < copy.FrameDepth || copy.Offset >= 0 || copy.Offset + size > 0
            // The callee owns the outgoing shadow space. The copy must still
            // be allocated and remain outside that space at the actual call.
            || copy.Offset < (long)callFrame + 0x20
            || ((long)copy.Offset + 8) % 16 != 0
            || copy.RequiredAlignment != 0 && (copy.RequiredAlignment is not (2 or 4 or 8 or 16)
                || ((long)copy.Offset + 8) % copy.RequiredAlignment != 0)
            || method.GetExtraData<Dictionary<string, List<StackOffset>>>(StackAnalyzer.StackSlotAccessesKey) is not { } accesses
            || !accesses.TryGetValue(local.Register.Name, out var own) || own.Count == 0) return false;
        // Other names can describe overlapping physical bytes after SSA.
        // Refuse them even when managed type propagation hid a narrow write.
        return accesses.Values.SelectMany(slots => slots).Where(slot => slot.Offset < copy.Offset + size
                && slot.Offset + Math.Max(1, slot.WidthBits / 8L) > copy.Offset)
            .All(slot => slot.Offset == copy.Offset && slot.WidthBits == size * 8)
            && !method.ControlFlowGraph!.Instructions.SelectMany(other => other.Operands)
                .SelectMany(operand => Instruction.EnumerateOperandLocals(operand))
                .Any(other => !ReferenceEquals(other, local) && other.Register.Name == local.Register.Name);
    }

    private static bool CompleteSource(IOperand source, Block block, int before, TypeAnalysisContext expected,
        MethodAnalysisContext method, HashSet<(LocalVariable Local, Block Block, int Before)> active)
    {
        if (source is FieldReference { Field: NativeAggregateFieldAnalysisContext aggregate })
        {
            if (!NativeMethodInfoDispatchRecovery.SameType(aggregate.ValueType, expected)) return false;
            aggregate.RequireManagedLayout();
            return true;
        }
        if (source is not LocalVariable local || local.Type == null
            || !NativeMethodInfoDispatchRecovery.SameType(local.Type, expected) || local.IsThis
            || local.Register.LocalStorageSizeBytes != 0) return false;
        var state = (local, block, before);
        if (!active.Add(state)) return false;
        try
        {
            if (local.ParameterIndex is { } parameter)
                return parameter >= 0 && parameter < method.Parameters.Count
                    && NativeMethodInfoDispatchRecovery.SameType(method.Parameters[parameter].ParameterType, expected);
            for (var index = before - 1; index >= 0; index--)
            {
                var definition = block.Instructions[index];
                if (!ReferenceEquals(definition.Destination, local)) continue;
                if (definition.OpCode == OpCode.Move)
                    return CompleteSource(definition.Operands[1], block, index, expected, method, active);
                return definition.OpCode == OpCode.Call && definition.Operands[0] is MethodAnalysisContext target
                    && NativeMethodInfoDispatchRecovery.SameType(target.ReturnType, expected);
            }
            // SSA removal can place a complete value in each incoming block.
            // Every path must establish it before the private native copy;
            // an entry path without a definition or an unproven cycle refuses.
            return block.Predecessors.Count != 0 && block.Predecessors.All(predecessor =>
                CompleteSource(local, predecessor, predecessor.Instructions.Count, expected, method, active));
        }
        finally { active.Remove(state); }
    }

    private static bool IsCopy(Instruction instruction, LocalVariable local)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] }
            || !ReferenceEquals(destination, local) || Instruction.EnumerateOperandLocals(source).Contains(local)) return false;
        var sourceType = source switch
        {
            LocalVariable value => value.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null,
        };
        return sourceType != null && NativeMethodInfoDispatchRecovery.SameType(sourceType, local.Type!);
    }
}
