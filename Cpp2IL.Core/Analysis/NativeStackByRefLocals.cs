using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// When a private stack struct slot is passed by managed ByRef (or value-type `this`)
// to a resolved call (such as Unity's `Transform::get_position_Injected(out Vector3)`),
// bind the complete typed struct region before NativeScalarStackStorage can tear it
// into unrelated scalar byte chunks (e.g. 8B + 4B for a 12-byte Vector3).
internal static class NativeStackByRefLocals
{
    private sealed record Region(int Start, int Size, TypeAnalysisContext Type, Register Storage)
    {
        internal long End => (long)Start + Size;
    }

    internal static void Bind(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }) return;
        var graph = method.ControlFlowGraph!;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        var calls = new List<(Instruction Call, MethodAnalysisContext Target)>();
        foreach (var ins in graph.Instructions)
        {
            if (!ins.IsCall || ins.NativeArgumentRegisters != null || ins.Operands.Count == 0)
                continue;
            var target = ins.Operands[0] as MethodAnalysisContext;
            if (target == null && ins.Operands[0] is Immediate addr
                && method.AppContext.MethodsByAddress.TryGetValue(addr.UnsignedValue, out var candidates)
                && candidates.Count == 1)
                target = candidates[0];
            if (target == null) continue;

            var hasStructByRef = (!target.IsStatic && target.DeclaringType is { IsValueType: true, IsEnumType: false } dt
                && NativeScalarValueLayout.Width(dt) == null)
                || target.Parameters.Any(p => p.ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } et }
                    && NativeScalarValueLayout.Width(et) == null);
            if (hasStructByRef)
                calls.Add((ins, target));
        }
        if (calls.Count == 0) return;

        var states = NativeStackReturnBuffers.StackAddresses(graph, true);
        var regions = new List<Region>();

        foreach (var (call, target) in calls)
        {
            var argStart = call.OpCode == OpCode.Call ? 2 : 1;

            if (!target.IsStatic && target.DeclaringType is { IsValueType: true, IsEnumType: false } receiverType
                && NativeScalarValueLayout.Width(receiverType) == null
                && argStart < call.Operands.Count)
            {
                TryAddCandidate(call.Operands[argStart], receiverType, states[call]);
            }

            var paramStart = argStart + (target.IsStatic ? 0 : 1);
            for (var p = 0; p < target.Parameters.Count && paramStart + p < call.Operands.Count; p++)
            {
                if (target.Parameters[p].ParameterType is not ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } elemType })
                    continue;
                if (NativeScalarValueLayout.Width(elemType) != null)
                    continue;
                TryAddCandidate(call.Operands[paramStart + p], elemType, states[call]);
            }
        }

        if (regions.Count == 0) return;

        // Validate every candidate region against all stack accesses in the graph:
        // keep only regions with no boundary-crossing accesses, no interior AddressOf, proven alignment,
        // compatible call uses, and valid widths.
        var validRegions = new List<Region>();
        foreach (var region in regions)
        {
            if (ValidateRegion(method, graph, states, region))
                validRegions.Add(region);
        }
        if (validRegions.Count == 0) return;

        var storageTypes = new Dictionary<string, TypeAnalysisContext>(
            method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
        foreach (var region in validRegions)
            storageTypes[region.Storage.Name] = region.Type;
        method.PutExtraData(NativeStackReturnBuffers.TypesKey, storageTypes);

        foreach (var instruction in graph.Instructions)
        {
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                var addressed = operand as AddressOf;
                var slot = (addressed?.Target ?? operand) as StackOffset?;
                if (slot is { } stack)
                {
                    var region = validRegions.FirstOrDefault(r => stack.Offset >= r.Start && stack.Offset < r.End);
                    if (region == null) continue;
                    if (addressed != null)
                    {
                        instruction.SetOperand(index, new AddressOf(region.Storage));
                    }
                    else
                    {
                        instruction.SetOperand(index, new MemoryOperand(region.Storage, addend: stack.Offset - region.Start)
                        {
                            WidthBits = stack.WidthBits,
                            RequiredAlignment = 0, // verified 16-byte Win64 stack alignment in ValidateRegion
                            IsFloatingPoint = stack.IsFloatingPoint,
                            SignExtend = stack.SignExtend,
                            ClearUpper32 = stack.ClearUpper32,
                        });
                    }
                }
                else if (operand is MemoryOperand { Base: Register baseReg, Index: null, Scale: 0 } mem
                    && states[instruction].TryGetValue(baseReg.Number, out var baseOff))
                {
                    var abs = (long)baseOff + mem.Addend;
                    var region = validRegions.FirstOrDefault(r => abs >= r.Start && abs < r.End);
                    if (region == null) continue;
                    mem.Base = region.Storage;
                    mem.Addend = abs - region.Start;
                    mem.RequiredAlignment = 0;
                    instruction.SetOperand(index, mem);
                }
            }
        }

        void TryAddCandidate(IOperand op, TypeAnalysisContext elemType, Dictionary<int, int> state)
        {
            var size = TypeSizes.UnboxedSize(elemType, ptrSize);
            if (size is < 8 or > 4096) return;
            var start = NativeStackReturnBuffers.Address(op, state);
            if (start == null || start.Value >= 0 || (long)start.Value + size > 0) return;

            if (!NativeStackValueArguments.IsManagedWholeValueLayout(elemType))
            {
                try { NativeStackValueArguments.RequireStorageLayout(elemType, emitted: false, allowReferences: true); }
                catch (DecompilerException) { return; }
            }

            var existing = regions.FirstOrDefault(r => r.Start < (long)start.Value + size && start.Value < r.End);
            if (existing != null)
            {
                // If an overlapping candidate has a different layout, reject both conservatively.
                if (existing.Start != start.Value || existing.Size != size || existing.Type.FullName != elemType.FullName)
                    regions.Remove(existing);
                return;
            }

            regions.Add(new Region(start.Value, checked((int)size), elemType,
                new Register(null, "native_stack_byref_" + (-start.Value).ToString("X")) { IsStorage = true }));
        }
    }

    private static bool ValidateRegion(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        Dictionary<Instruction, Dictionary<int, int>> states,
        Region region)
    {
        foreach (var instruction in graph.Instructions)
        {
            // Reject if any call passes &region.Start to an incompatible parameter/receiver type
            // (e.g. MSVC reusing a stack slot for Il2CppFakeBox<Enum> in a disjoint error path).
            if (instruction.IsCall && instruction.Operands.Count > 0)
            {
                var callee = instruction.Operands[0] as MethodAnalysisContext;
                if (callee == null && instruction.Operands[0] is Immediate addr
                    && method.AppContext.MethodsByAddress.TryGetValue(addr.UnsignedValue, out var cands) && cands.Count == 1)
                    callee = cands[0];
                if (callee != null && instruction.NativeArgumentRegisters == null)
                {
                    var argStart = instruction.OpCode == OpCode.Call ? 2 : 1;
                    for (var opIdx = argStart; opIdx < instruction.Operands.Count; opIdx++)
                    {
                        var passedAddr = NativeStackReturnBuffers.Address(instruction.Operands[opIdx], states[instruction]);
                        if (passedAddr == null || passedAddr.Value < region.Start || passedAddr.Value >= region.End) continue;
                        if (passedAddr.Value != region.Start) return false;

                        TypeAnalysisContext? expected = null;
                        if (!callee.IsStatic && opIdx == argStart)
                            expected = callee.DeclaringType;
                        else
                        {
                            var pIdx = opIdx - argStart - (callee.IsStatic ? 0 : 1);
                            if (pIdx >= 0 && pIdx < callee.Parameters.Count)
                                expected = callee.Parameters[pIdx].ParameterType is ByRefTypeAnalysisContext br ? br.ElementType : callee.Parameters[pIdx].ParameterType;
                        }
                        if (expected == null || expected.FullName != region.Type.FullName)
                            return false;
                    }
                }
            }

            foreach (var operand in instruction.Operands)
            {
                var addressed = operand as AddressOf;
                var slot = (addressed?.Target ?? operand) as StackOffset?;
                if (slot is { } stack)
                {
                    if (addressed != null)
                    {
                        if (stack.Offset > region.Start && stack.Offset < region.End)
                            return false;
                        continue;
                    }
                    var widthBytes = stack.WidthBits / 8;
                    if (stack.Offset >= region.End || (long)stack.Offset + System.Math.Max(1, widthBytes) <= region.Start)
                        continue;
                    if (stack.Offset < region.Start || widthBytes <= 0
                        || stack.WidthBits is not (8 or 16 or 32 or 64 or 128)
                        || (long)stack.Offset + widthBytes > region.End)
                        return false;
                    if (stack.RequiredAlignment != 0
                        && !(stack.WidthBits == 128 && stack.RequiredAlignment == 16 && ((long)stack.Offset + 8) % 16 == 0))
                        return false;
                }
                else if (operand is MemoryOperand { Base: Register baseReg } mem
                    && states[instruction].TryGetValue(baseReg.Number, out var baseOff))
                {
                    if (mem.Index != null || mem.Scale != 0)
                    {
                        if (baseOff >= region.Start && baseOff < region.End)
                            return false;
                        continue;
                    }
                    var abs = (long)baseOff + mem.Addend;
                    var widthBytes = mem.WidthBits / 8;
                    if (abs >= region.End || abs + System.Math.Max(1, widthBytes) <= region.Start)
                        continue;
                    if (abs < region.Start || widthBytes <= 0
                        || mem.WidthBits is not (8 or 16 or 32 or 64 or 128)
                        || abs + widthBytes > region.End)
                        return false;
                    if (mem.RequiredAlignment != 0
                        && !(mem.WidthBits == 128 && mem.RequiredAlignment == 16 && (abs + 8) % 16 == 0))
                        return false;
                }
            }
        }
        return true;
    }
}
