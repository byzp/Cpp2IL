using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// MSVC passes larger value arguments through a caller-owned byte copy. Keep
// that complete storage before scalar stack slots are separated by SSA.
internal static class NativeStackValueArguments
{
    internal const string TypesKey = "NativeStackValueArgumentTypes";
    private sealed record Region(int Start, int Size, TypeAnalysisContext Type, Register Storage)
    {
        internal long End => (long)Start + Size;
    }

    internal static void Bind(MethodAnalysisContext method)
    {
        method.RemoveExtraData(TypesKey);
        if (method.AppContext.Binary is not PE || method.AppContext.Binary.is32Bit) return;
        var graph = method.ControlFlowGraph!;
        var indirectTargets = graph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall)
            ? ResolveIndirectMethodInfoTargets(method, graph)
            : [];
        // Also resolve direct shared-generic calls (`call 0x18000CC10` with hidden MethodInfo* in rdx/r8/r9,
        // even when 0x18000CC10 is not in MethodsByAddress) so >8B value arguments like Vector3/Quaternion bind pre-SSA.
        var sharedGenericTargets = ResolveDirectSharedGenericTargets(method, graph);
        var calls = graph.Instructions
            .Where(instruction => (instruction.IsCall && (instruction.NativeArgumentRegisters == null
                    || sharedGenericTargets.ContainsKey(instruction)
                    || (instruction.Operands.Count > 0 && instruction.Operands[0] is Immediate imm
                        && (NativeOutlinedHelperRecovery.GetLtcgConstantMethodInfoClone(method.AppContext, imm.UnsignedValue) != null
                            || NativeOutlinedHelperRecovery.GetExactLtcgClone(method.AppContext, imm.UnsignedValue) != null))))
                || (instruction.OpCode == OpCode.IndirectCall && indirectTargets.ContainsKey(instruction)))
            .Select(instruction => (Call: instruction, Target: instruction.OpCode == OpCode.IndirectCall
                ? indirectTargets[instruction]
                : sharedGenericTargets.TryGetValue(instruction, out var sg) ? sg : Target(instruction, method)))
            .Where(pair => pair.Target != null && (pair.Target.Parameters.Any(parameter => parameter.ParameterType.IsValueType
                && NativeScalarValueLayout.Width(parameter.ParameterType) == null
                && TypeSizes.UnboxedSize(parameter.ParameterType, method.AppContext.Binary.PointerSizeBytes) > 8)
                || !pair.Target.IsStatic && pair.Target.Name == ".ctor" && pair.Target.DeclaringType is { IsValueType: true } receiver
                    && TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes) > 8
                    && NativeReferenceValueCopies.ContainsReferences(receiver))).ToArray();
        if (calls.Length == 0) return;
        var states = NativeStackReturnBuffers.StackAddresses(graph, true);
        Dictionary<ISIL.Instruction, Dictionary<int, HashSet<int>>>? multiStates = null;
        var regions = new List<Region>();
        var arguments = new Dictionary<(ISIL.Instruction Call, int Index), Region>();
        var receivers = new HashSet<(ISIL.Instruction Call, int Index)>();
        var views = new Dictionary<(ISIL.Instruction Call, int Index), TypeAnalysisContext>();
        var sinkMoves = new Dictionary<ISIL.Instruction, (Graphs.Block Block, Register DestReg, Region Region)>();
        var multiArgCalls = new HashSet<(ISIL.Instruction Call, int Index)>();
        foreach (var (call, target) in calls)
        {
            var isIndirect = call.OpCode == OpCode.IndirectCall;
            var first = (call.OpCode is OpCode.Call or OpCode.IndirectCall ? 2 : 1) + (target!.IsStatic ? 0 : 1);
            if (!isIndirect && !target.IsStatic && target.Name == ".ctor" && target.DeclaringType is { IsValueType: true } receiver
                && TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes) > 8
                && NativeReferenceValueCopies.ContainsReferences(receiver) && first > 0 && first - 1 < call.Operands.Count
                && NativeStackReturnBuffers.Address(call.Operands[first - 1], states[call]) is { } receiverStart)
            {
                var receiverSize = TypeSizes.UnboxedSize(receiver, method.AppContext.Binary.PointerSizeBytes);
                if (receiverSize is <= 8 or > 4096 || receiverStart >= 0 || (long)receiverStart + receiverSize > 0)
                    throw new DecompilerException("Cannot prove private native value constructor storage");
                if (receiver is GenericInstanceTypeAnalysisContext
                    || (receiver.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout
                    || HasNestedAutoOrGenericLayout(receiver))
                {
                    if (!IsManagedWholeValueLayout(receiver)) continue;
                }
                else
                {
                    RequireLayout(receiver, false, true);
                }
                var region = RegionAt(receiverStart, checked((int)receiverSize), receiver);
                arguments[(call, first - 1)] = region;
                receivers.Add((call, first - 1));
            }
            for (var parameter = 0; parameter < target.Parameters.Count; parameter++)
            {
                var logicalSlot = (target.IsStatic ? 0 : 1) + parameter;
                var argStart = call.OpCode is OpCode.Call or OpCode.IndirectCall ? 2 : 1;
                int opIndex;
                if (isIndirect)
                {
                    if (logicalSlot < 4)
                        opIndex = 2 + logicalSlot;
                    else
                    {
                        var stackSlotOff = 0x20 + (logicalSlot - 4) * 8;
                        var stkIdx = call.NativeStackArgumentOffsets?.IndexOf(stackSlotOff) ?? -1;
                        if (stkIdx < 0) continue;
                        var regCount = call.NativeArgumentRegisters?.Count ?? 8;
                        opIndex = 2 + regCount + stkIdx;
                    }
                }
                else if (call.NativeArgumentRegisters != null)
                {
                    opIndex = logicalSlot < 4 ? argStart + logicalSlot : argStart + call.NativeArgumentRegisters.Count + (logicalSlot - 4);
                }
                else
                {
                    opIndex = first + parameter;
                }
                if (opIndex >= call.Operands.Count) continue;
                var type = target.Parameters[parameter].ParameterType;
                if (!type.IsValueType || NativeScalarValueLayout.Width(type) != null) continue;
                var size = TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes);
                if (size is <= 8 or > 4096) continue;
                var singleStart = NativeStackReturnBuffers.Address(call.Operands[opIndex], states[call]);
                if (singleStart == null)
                {
                    // Multi-offset path-merged stack value argument (e.g. switch arms each initializing
                    // a distinct private stack struct and passing its address in the same register).
                    if (!isIndirect && call.Operands[opIndex] is Register multiReg)
                    {
                        multiStates ??= StackAddressSets(graph, true);
                        if (multiStates.TryGetValue(call, out var callMulti)
                            && callMulti.TryGetValue(multiReg.Number, out var offsetSet)
                            && offsetSet.Count >= 2)
                        {
                            TryBindMultiOffsetArgument(graph, call, opIndex, offsetSet, checked((int)size), type,
                                regions, arguments, sinkMoves, multiArgCalls, RegionAt);
                        }
                    }
                    continue;
                }
                var start = singleStart.Value;
                if (start >= 0 || (long)start + size > 0)
                {
                    if (isIndirect) continue;
                    throw new DecompilerException("Cannot prove a private native value argument copy");
                }
                if (type is GenericInstanceTypeAnalysisContext
                    || (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout
                    || HasNestedAutoOrGenericLayout(type))
                {
                    if (!IsManagedWholeValueLayout(type)) continue;
                }
                else
                {
                    RequireLayout(type, false, true);
                }
                var region = RegionAt(start, checked((int)size), type);
                arguments[(call, opIndex)] = region;
                // When a >8B value argument was passed via an outgoing Win64 stack slot (`mov [rsp+20h/28h], reg`),
                // nop that dead outgoing slot store once the call operand itself is rewritten to `region.Storage`
                // so the dead stack slot does not look like an escaped pointer to `region`.
                if (call.Operands[opIndex] is StackOffset { WidthBits: 64 } outSlot)
                {
                    var callBlk = graph.FindBlockByInstruction(call);
                    if (callBlk != null)
                    {
                        var ci = callBlk.Instructions.IndexOf(call);
                        for (var k = ci - 1; k >= 0; k--)
                        {
                            var prev = callBlk.Instructions[k];
                            if (prev.IsCall || prev.OpCode == OpCode.IndirectCall) break;
                            if (prev is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 64 } ws, var wSrc] }
                                && ws.Offset == outSlot.Offset
                                && NativeStackReturnBuffers.Address(wSrc, states[prev]) == start)
                            {
                                prev.OpCode = OpCode.Nop;
                                prev.SetOperands();
                                break;
                            }
                        }
                    }
                }
            }
        }
        if (regions.Count == 0) return;

        // Also allow verified ByRef<T> / value-type-this calls on the exact same region start
        // (e.g. `Transform.get_rotation_Injected(tr, out Quaternion)` populating the same stack slot
        // then passed by value to `Object.Instantiate<T>(prefab, pos, rot)`).
        foreach (var call in graph.Instructions)
        {
            if (!call.IsCall || call.NativeArgumentRegisters != null || call.Operands.Count < 2) continue;
            var callee = Target(call, method);
            if (callee == null) continue;
            var argBase = call.OpCode == OpCode.Call ? 2 : 1;
            var total = (callee.IsStatic ? 0 : 1) + callee.Parameters.Count;
            for (var slotIdx = 0; slotIdx < total && argBase + slotIdx < call.Operands.Count; slotIdx++)
            {
                var opIdx = argBase + slotIdx;
                if (arguments.ContainsKey((call, opIdx))) continue;
                var passedAddr = NativeStackReturnBuffers.Address(call.Operands[opIdx], states[call]);
                if (passedAddr == null) continue;
                var matchingRegion = regions.FirstOrDefault(r => r.Start == passedAddr.Value);
                if (matchingRegion == null) continue;
                TypeAnalysisContext? expectedByRefElem = null;
                if (!callee.IsStatic && slotIdx == 0)
                {
                    if (callee.DeclaringType is { IsValueType: true } dt) expectedByRefElem = dt;
                }
                else
                {
                    var pIdx = slotIdx - (callee.IsStatic ? 0 : 1);
                    if (pIdx >= 0 && pIdx < callee.Parameters.Count
                        && callee.Parameters[pIdx].ParameterType is ByRefTypeAnalysisContext br)
                        expectedByRefElem = br.ElementType;
                }
                if (expectedByRefElem != null && NativeMethodInfoDispatchRecovery.SameType(expectedByRefElem, matchingRegion.Type))
                {
                    arguments[(call, opIdx)] = matchingRegion;
                    receivers.Add((call, opIdx));
                }
                else if (expectedByRefElem != null && IsBoundedValueView(expectedByRefElem, matchingRegion))
                {
                    arguments[(call, opIdx)] = matchingRegion;
                    receivers.Add((call, opIdx));
                    views[(call, opIdx)] = expectedByRefElem;
                }
            }
        }

        foreach (var instruction in graph.Instructions)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            if (sinkMoves.ContainsKey(instruction)) break;
            if (multiArgCalls.Contains((instruction, index))) continue;
            var operand = instruction.Operands[index];
            if (arguments.TryGetValue((instruction, index), out var argument))
            {
                instruction.SetOperand(index, views.TryGetValue((instruction, index), out var view)
                    ? new AddressOf(new MemoryOperand(argument.Storage)
                    {
                        IsLocalStorage = true, IsWholeValue = true, ValueViewType = view,
                        WidthBits = checked((int)TypeSizes.UnboxedSize(view, method.AppContext.Binary.PointerSizeBytes) * 8),
                    })
                    : receivers.Contains((instruction, index)) ? new AddressOf(argument.Storage) : argument.Storage);
                continue;
            }
            var addressed = operand as AddressOf;
            var stack = (addressed?.Target ?? operand) as StackOffset?;
            var memory = operand as MemoryOperand?;
            if (memory is { Base: Register pointer } access && states[instruction].TryGetValue(pointer.Number, out var offset))
            {
                if (access.Index != null || access.Scale != 0)
                {
                    if (regions.Any(region => offset >= region.Start && offset < region.End))
                        throw new DecompilerException("Cannot prove indexed native value argument storage");
                    continue;
                }
                var absolute = (long)offset + access.Addend;
                if (absolute is < int.MinValue or > int.MaxValue) throw new DecompilerException("Native value argument address overflows");
                stack = new StackOffset((int)absolute) { WidthBits = access.WidthBits, RequiredAlignment = access.RequiredAlignment,
                    IsFloatingPoint = access.IsFloatingPoint, SignExtend = access.SignExtend, ClearUpper32 = access.ClearUpper32 };
            }
            if (stack is { } slot)
            {
                var region = regions.FirstOrDefault(candidate => slot.Offset >= candidate.Start && slot.Offset < candidate.End);
                if (region == null)
                {
                    if (regions.Any(candidate => slot.WidthBits > 0 && slot.Offset < candidate.End && (long)slot.Offset + slot.WidthBits / 8 > candidate.Start))
                        throw new DecompilerException("Native stack access crosses a value argument copy boundary");
                    continue;
                }
                if (addressed != null)
                {
                    if (slot.Offset != region.Start || instruction.OpCode != OpCode.Move || index != 1 || instruction.Destination is not Register)
                        throw new DecompilerException("Native value argument storage address escapes");
                    instruction.SetOperand(index, new AddressOf(region.Storage));
                }
                else
                {
                    if (slot.WidthBits is not (8 or 16 or 32 or 64 or 128) || (long)slot.Offset + slot.WidthBits / 8 > region.End)
                        throw new DecompilerException("Cannot prove a complete native value argument storage access");
                    if (slot.RequiredAlignment != 0 && !(slot.WidthBits == 128 && slot.RequiredAlignment == 16
                        && ((long)slot.Offset + 8) % 16 == 0))
                        throw new DecompilerException("Cannot prove native value copy stack alignment");
                    if (slot.WidthBits == 128 && !NativeReferenceValueCopies.ContainsReferences(region.Type))
                    {
                        if (index == 0 && instruction.OpCode == OpCode.Move)
                            RequireCompleteVectorSource(method, instruction);
                        else if (index == 1 && instruction.OpCode == OpCode.Move && instruction.Destination is Register
                            && slot.Offset == region.Start && region.Size == 16)
                        { /* Whole-region 16B load; NativeReturnBufferInitialization.Verify below proves all 16 bytes initialized */ }
                        else
                            throw new DecompilerException("Cannot prove a native vector read from value argument storage");
                    }
                    instruction.SetOperand(index, new MemoryOperand(region.Storage, addend: slot.Offset - region.Start)
                        { IsLocalStorage = true, WidthBits = slot.WidthBits, IsFloatingPoint = slot.IsFloatingPoint,
                            SignExtend = slot.SignExtend, ClearUpper32 = slot.ClearUpper32 });
                }
                continue;
            }
            if (operand is Register alias && states[instruction].TryGetValue(alias.Number, out var address)
                && regions.Any(region => address >= region.Start && address < region.End)
                // Register definitions overwrite the old address. A call's
                // result is operand 1; an indirect target at operand 0 reads it.
                && !(index == instruction.DestinationOperandIndex && instruction.Destination is Register)
                && !(instruction.OpCode == OpCode.Move && index == 1 && instruction.Destination is Register)
                && !(index == 1 && instruction is { OpCode: OpCode.IntegerInsert,
                    Operands: [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }))
                throw new DecompilerException("Native value argument copy has an observed or escaped address: " + instruction + " operand " + index);
        }
        foreach (var kv in sinkMoves)
        {
            var moveIns = kv.Key;
            var (sinkBlock, destReg, region) = kv.Value;
            moveIns.OpCode = OpCode.Nop;
            moveIns.SetOperands();
            var insertPos = sinkBlock.Instructions.Count;
            if (insertPos > 0 && !sinkBlock.Instructions[insertPos - 1].IsFallThrough) insertPos--;
            sinkBlock.Instructions.Insert(insertPos, new ISIL.Instruction(moveIns.Index, OpCode.Move, destReg, region.Storage));
        }
        var types = regions.ToDictionary(region => region.Storage.Name, region => region.Type);
        method.PutExtraData(TypesKey, types);
        var storageTypes = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
        foreach (var pair in types) storageTypes[pair.Key] = pair.Value;
        method.PutExtraData(NativeStackReturnBuffers.TypesKey, storageTypes);
        NativeReturnBufferInitialization.Verify(method, storageTypes);

        bool IsBoundedValueView(TypeAnalysisContext view, Region owner)
        {
            if (!view.IsValueType || view.IsEnumType || view is GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext
                || owner.Type is GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext
                || NativeReferenceValueCopies.ContainsReferences(view) || NativeReferenceValueCopies.ContainsReferences(owner.Type)) return false;
            var size = TypeSizes.UnboxedSize(view, method.AppContext.Binary.PointerSizeBytes);
            if (size <= 0 || size > owner.Size) return false;
            try { RequireLayout(view, false); RequireLayout(owner.Type, false); return true; }
            catch (DecompilerException) { return false; }
        }

        Region RegionAt(int start, int size, TypeAnalysisContext type)
        {
            var region = regions.FirstOrDefault(candidate => start < candidate.End && candidate.Start < (long)start + size);
            if (region != null && (region.Start != start || region.Size != size || region.Type.FullName != type.FullName))
                throw new DecompilerException("Native value argument copies have overlapping incompatible layouts");
            if (region != null) return region;
            region = new Region(start, size, type, new Register(null, "native_stack_value_" + (-(long)start).ToString("X"))
                { IsStorage = true, IsNativeValueStorage = true });
            regions.Add(region);
            return region;
        }
    }

    private static void TryBindMultiOffsetArgument(
        Graphs.ISILControlFlowGraph graph,
        ISIL.Instruction call,
        int opIndex,
        HashSet<int> offsetSet,
        int size,
        TypeAnalysisContext type,
        List<Region> regions,
        Dictionary<(ISIL.Instruction Call, int Index), Region> arguments,
        Dictionary<ISIL.Instruction, (Graphs.Block Block, Register DestReg, Region Region)> sinkMoves,
        HashSet<(ISIL.Instruction Call, int Index)> multiArgCalls,
        Func<int, int, TypeAnalysisContext, Region> regionAt)
    {
        var sorted = offsetSet.OrderBy(o => o).ToArray();
        for (var i = 0; i < sorted.Length; i++)
        {
            if (sorted[i] >= 0 || (long)sorted[i] + size > 0) return;
            if (i + 1 < sorted.Length && (long)sorted[i] + size > sorted[i + 1]) return;
            if (arguments.Values.Any(r => sorted[i] < r.End && r.Start < (long)sorted[i] + size)) return;
            var existing = regions.FirstOrDefault(r => sorted[i] < r.End && r.Start < (long)sorted[i] + size);
            if (existing != null && (existing.Start != sorted[i] || existing.Size != size || existing.Type.FullName != type.FullName))
                return;
        }
        if (type is GenericInstanceTypeAnalysisContext
            || (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout
            || HasNestedAutoOrGenericLayout(type))
        {
            if (!IsManagedWholeValueLayout(type)) return;
        }
        else
        {
            try { RequireLayout(type, false, true); }
            catch (DecompilerException) { return; }
        }

        // Verify every AddressOf(StackOffset) inside any of these offsets is a clean sinkable `Move r, &stack[off]`
        // where `r` is never read/overwritten later in the same block (so moving `Move r, region.Storage` to block end
        // after all [region.Storage + ...] stores preserves exact semantics).
        var pendingMoves = new List<(Graphs.Block Block, ISIL.Instruction MoveIns, Register DestReg, int Offset)>();
        var coveredOffsets = new HashSet<int>();
        foreach (var block in graph.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var ins = block.Instructions[i];
                for (var oi = 0; oi < ins.Operands.Count; oi++)
                {
                    if (ins.Operands[oi] is not AddressOf { Target: StackOffset addrStack }) continue;
                    var matchedOff = sorted.FirstOrDefault(o => addrStack.Offset >= o && addrStack.Offset < (long)o + size);
                    if (matchedOff == 0 && !offsetSet.Contains(0)) continue;
                    if (!offsetSet.Contains(matchedOff)) continue;
                    if (addrStack.Offset != matchedOff || ins.OpCode != OpCode.Move || oi != 1 || ins.Destination is not Register destReg)
                        return;
                    // Ensure destReg is neither read nor overwritten after `i` in `block`.
                    for (var k = i + 1; k < block.Instructions.Count; k++)
                    {
                        var later = block.Instructions[k];
                        if (later.Destination is Register ld && ld.Number == destReg.Number) return;
                        if (later.IsCall || later.OpCode == OpCode.IndirectCall) return;
                        foreach (var lop in later.Operands)
                        {
                            if (lop is Register lr && lr.Number == destReg.Number) return;
                            if (lop is MemoryOperand lm && ((lm.Base is Register mb && mb.Number == destReg.Number) || (lm.Index is Register mi && mi.Number == destReg.Number)))
                                return;
                            if (lop is AddressOf { Target: MemoryOperand am } && ((am.Base is Register ab && ab.Number == destReg.Number) || (am.Index is Register ai && ai.Number == destReg.Number)))
                                return;
                        }
                    }
                    pendingMoves.Add((block, ins, destReg, matchedOff));
                    coveredOffsets.Add(matchedOff);
                }
            }
        }
        if (coveredOffsets.Count != offsetSet.Count) return;

        var boundRegions = new Dictionary<int, Region>();
        foreach (var off in sorted)
            boundRegions[off] = regionAt(off, size, type);
        foreach (var (block, moveIns, destReg, off) in pendingMoves)
            sinkMoves[moveIns] = (block, destReg, boundRegions[off]);
        multiArgCalls.Add((call, opIndex));
    }

    private static Dictionary<ISIL.Instruction, Dictionary<int, HashSet<int>>> StackAddressSets(Graphs.ISILControlFlowGraph graph, bool windows)
    {
        const int MaxOffsets = 16;
        var savedRegisters = new HashSet<int>(graph.Instructions.SelectMany(i => i.Operands).OfType<Register>()
            .Where(r => r.Name is "rbx" or "rbp" or "r12" or "r13" or "r14" or "r15"
                || windows && r.Name is "rsi" or "rdi").Select(r => r.Number));
        var outputs = new Dictionary<Graphs.Block, Dictionary<int, HashSet<int>>>();
        var visited = new HashSet<Graphs.Block>();
        var queue = new Queue<Graphs.Block>();
        var queued = new HashSet<Graphs.Block>();
        queue.Enqueue(graph.EntryBlock);
        queued.Add(graph.EntryBlock);
        var visits = 0;

        while (queue.Count > 0 && ++visits <= 200000)
        {
            var block = queue.Dequeue(); queued.Remove(block);
            var state = EntryState(block);
            foreach (var ins in block.Instructions) Step(ins, state);
            var firstVisit = visited.Add(block);
            if (!firstVisit && SameState(outputs[block], state)) continue;
            outputs[block] = state;
            foreach (var succ in block.Successors) if (queued.Add(succ)) queue.Enqueue(succ);
        }

        var empty = new Dictionary<int, HashSet<int>>();
        var inputs = new Dictionary<ISIL.Instruction, Dictionary<int, HashSet<int>>>();
        foreach (var block in graph.Blocks)
        {
            var state = visited.Contains(block) ? EntryState(block) : new Dictionary<int, HashSet<int>>();
            foreach (var ins in block.Instructions)
            {
                inputs[ins] = state.Count == 0 ? empty : state.ToDictionary(kv => kv.Key, kv => new HashSet<int>(kv.Value));
                Step(ins, state);
            }
        }
        return inputs;

        Dictionary<int, HashSet<int>> EntryState(Graphs.Block b)
        {
            if (b == graph.EntryBlock || b.Predecessors.Count == 0) return new Dictionary<int, HashSet<int>>();
            var vPreds = b.Predecessors.Where(p => visited.Contains(p)).ToArray();
            if (vPreds.Length == 0) return new Dictionary<int, HashSet<int>>();
            var first = outputs[vPreds[0]];
            if (first.Count == 0) return new Dictionary<int, HashSet<int>>();
            var s = new Dictionary<int, HashSet<int>>();
            foreach (var kv in first)
            {
                var regNum = kv.Key;
                var union = new HashSet<int>(kv.Value);
                var ok = true;
                for (var p = 1; p < vPreds.Length; p++)
                {
                    if (!outputs[vPreds[p]].TryGetValue(regNum, out var other)) { ok = false; break; }
                    union.UnionWith(other);
                    if (union.Count > MaxOffsets) { ok = false; break; }
                }
                if (ok) s[regNum] = union;
            }
            return s;
        }

        void Step(ISIL.Instruction ins, Dictionary<int, HashSet<int>> state)
        {
            HashSet<int>? produced = null;
            if (ins is { OpCode: OpCode.Move, Operands: [_, var src] })
            {
                if (src is AddressOf { Target: StackOffset stack }) produced = [stack.Offset];
                else if (src is Register r && state.TryGetValue(r.Number, out var existing)) produced = new HashSet<int>(existing);
            }
            if (ins.Destination is Register dest)
            {
                state.Remove(dest.Number);
                if (produced != null) state[dest.Number] = produced;
            }
            if (ins.IsCall || ins.OpCode == OpCode.IndirectCall)
            {
                foreach (var k in state.Keys.ToArray())
                    if (!savedRegisters.Contains(k)) state.Remove(k);
            }
        }

        static bool SameState(Dictionary<int, HashSet<int>> a, Dictionary<int, HashSet<int>> b)
        {
            if (a.Count != b.Count) return false;
            foreach (var kv in a)
                if (!b.TryGetValue(kv.Key, out var bv) || !kv.Value.SetEquals(bv)) return false;
            return true;
        }
    }

    private static MethodAnalysisContext? Target(ISIL.Instruction call, MethodAnalysisContext method) => call.Operands[0] switch
    {
        MethodAnalysisContext target => target,
        Immediate address when method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var targets) && targets.Count == 1 => targets[0],
        Immediate address when NativeOutlinedHelperRecovery.GetLtcgConstantMethodInfoClone(method.AppContext, address.UnsignedValue) is { } clone => clone,
        Immediate address when NativeOutlinedHelperRecovery.GetExactLtcgClone(method.AppContext, address.UnsignedValue) is { } exactClone => exactClone,
        _ => null,
    };

    private static readonly HashSet<string> Win64CalleeSavedXmm =
    [
        "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
    ];

    private static void RequireCompleteVectorSource(MethodAnalysisContext method, ISIL.Instruction store)
    {
        // Scalar XMM writes do not define the other vector lanes. Type recovery
        // alone cannot prove a MOVAPS store captured every original input bit.
        if (store.Operands[1] is VectorZeroLiteral) return;
        if (store.Operands[1] is Register source)
        {
            var graph = method.ControlFlowGraph!;
            var startBlock = graph.Blocks.Single(candidate => candidate.Instructions.Contains(store));
            var startIdx = startBlock.Instructions.IndexOf(store);
            var visited = new HashSet<(Graphs.Block, int)>();
            if (ProveComplete(startBlock, startIdx - 1, source))
                return;

            bool ProveComplete(Graphs.Block block, int fromIdx, Register reg)
            {
                for (var index = fromIdx; index >= 0; index--)
                {
                    var previous = block.Instructions[index];
                    if (previous.OpCode is OpCode.Invalid or OpCode.NotImplemented) return false;
                    if (previous.IsCall || previous.OpCode == OpCode.IndirectCall)
                    {
                        if (!Win64CalleeSavedXmm.Contains(reg.Name)) return false;
                        continue;
                    }
                    if (previous.Destination is not Register written || written.Number != reg.Number) continue;
                    if (previous is { OpCode: OpCode.Move, Operands: [_, VectorZeroLiteral or MemoryOperand { WidthBits: 128 } or StackOffset { WidthBits: 128 }] })
                        return true;
                    if (previous is { OpCode: OpCode.Move, Operands: [_, Register copied] })
                    {
                        reg = copied;
                        continue;
                    }
                    return false;
                }
                if (block == graph.EntryBlock || block.Predecessors.Count == 0) return false;
                if (!visited.Add((block, reg.Number))) return true;
                foreach (var pred in block.Predecessors)
                    if (!ProveComplete(pred, pred.Instructions.Count - 1, reg))
                        return false;
                return true;
            }
        }
        throw new DecompilerException("Cannot prove a complete native vector value copy source");
    }

    private static Dictionary<ISIL.Instruction, MethodAnalysisContext> ResolveDirectSharedGenericTargets(
        MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph)
    {
        var result = new Dictionary<ISIL.Instruction, MethodAnalysisContext>();
        if (!graph.Instructions.Any(i => i.IsCall && i.NativeArgumentRegisters != null
                && i.Operands.Count > 0 && i.Operands[0] is Immediate { UnsignedValue: not 0 }))
            return result;
        if (!graph.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [Register, MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false }] }))
            return result;

        var infoStates = NativeStackByRefLocals.MethodInfoStates(method);
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        foreach (var call in graph.Instructions)
        {
            if (!call.IsCall || call.NativeArgumentRegisters is not { Count: > 0 } regNames
                || call.Operands.Count == 0 || call.Operands[0] is not Immediate { UnsignedValue: var address } || address == 0)
                continue;
            if (!infoStates.TryGetValue(call, out var state) || state.Count == 0) continue;
            var argStart = call.OpCode == OpCode.Call ? 2 : 1;
            for (var i = 1; i < regNames.Count && argStart + i < call.Operands.Count; i++)
            {
                if (regNames[i] is not ("rdx" or "r8" or "r9")) continue;
                if (call.Operands[argStart + i] is not Register reg || !state.TryGetValue(reg.Number, out var original))
                    continue;
                if (original.DeclaringType == null || original.IsPartialInstantiation || original.IsAbstract)
                    continue;
                if ((original.IsStatic ? 0 : 1) + original.Parameters.Count != i) continue;
                if (!original.Parameters.Any(p => p.ParameterType.IsValueType
                        && NativeScalarValueLayout.Width(p.ParameterType) == null
                        && TypeSizes.UnboxedSize(p.ParameterType, ptrSize) > 8))
                    continue;
                var isValInst = !original.IsStatic && original.DeclaringType.IsValueType;
                var resolved = RuntimeGenericMethodResolution.Resolve(original.BaseMethodContext,
                    original.TypeGenericParameters.ToArray(), original.MethodGenericParameters.ToArray(),
                    allowValueTypeReceiver: isValInst);
                if (resolved != null && (resolved.UnderlyingPointer == address
                    || (resolved.UnderlyingPointer != 0 && !method.AppContext.MethodsByAddress.ContainsKey(address)
                        && NativeOutlinedHelperRecovery.AreExactCfgDuplicatesCached(method.AppContext, address, resolved.UnderlyingPointer))))
                {
                    result[call] = original;
                    break;
                }
                if (method.AppContext.MethodsByAddress.TryGetValue(address, out var atAddr) && atAddr.Count > 0
                    && atAddr.All(c => c is ConcreteGenericMethodAnalysisContext cc && ReferenceEquals(cc.BaseMethodContext, original.BaseMethodContext)))
                {
                    result[call] = original;
                    break;
                }
            }
        }
        return result;
    }

    internal static Dictionary<ISIL.Instruction, MethodAnalysisContext> ResolveIndirectMethodInfoTargets(
        MethodAnalysisContext method, Graphs.ISILControlFlowGraph graph)
    {
        var result = new Dictionary<ISIL.Instruction, MethodAnalysisContext>();
        var app = method.AppContext;
        var ptrSize = app.Binary.PointerSizeBytes;
        var klassOffset = Il2CppRuntimeOffsets.MethodInfoKlass(app);
        var methodRgctxOffset = Il2CppRuntimeOffsets.MethodInfoRgctx(app);
        var rgctxOffset = Il2CppRuntimeOffsets.ClassRgctx(app);
        var vtableOffset = Il2CppRuntimeOffsets.ClassVTable(app);
        HashSet<ulong>? allocators = null;
        var damagedVirtualMetadata = false;

        // Track method/class metadata, allocated instance identities and their virtual entries.
        // Use optimistic lattice-top for unvisited blocks so loop-invariant MethodInfo*/Il2CppClass* survive back-edges.
        var outputs = new Dictionary<Graphs.Block, Dictionary<int, object>>();
        var visited = new HashSet<Graphs.Block>();
        var queue = new Queue<Graphs.Block>();
        var queued = new HashSet<Graphs.Block>();
        queue.Enqueue(graph.EntryBlock);
        queued.Add(graph.EntryBlock);
        foreach (var b in graph.Blocks)
            if (b != graph.EntryBlock && b.Predecessors.Count == 0 && queued.Add(b))
                queue.Enqueue(b);
        var visits = 0;
        while (queue.Count > 0 && ++visits <= 50000)
        {
            var block = queue.Dequeue(); queued.Remove(block);
            if (!TryEntryState(block, out var state)) continue;
            foreach (var ins in block.Instructions) Step(ins, state);
            var firstVisit = visited.Add(block);
            if (!firstVisit && outputs.TryGetValue(block, out var prev) && StatesEqual(state, prev))
                continue;
            outputs[block] = state;
            foreach (var succ in block.Successors) if (queued.Add(succ)) queue.Enqueue(succ);
        }

        if (queue.Count != 0) return result;
        foreach (var block in graph.Blocks)
        {
            if (!TryEntryState(block, out var state)) continue;
            foreach (var ins in block.Instructions)
            {
                if (ins.OpCode == OpCode.IndirectCall && ins.Operands.Count >= 2)
                {
                    // Bind the complete value argument before SSA can discard
                    // its scalar stack writes. Keep the indirect call intact:
                    // later metadata resolution still performs virtual dispatch.
                    if (!damagedVirtualMetadata && VirtualTarget(ins, state) is { } virtualTarget)
                    {
                        result[ins] = virtualTarget;
                    }
                    else if (ins.Operands[0] is Register fnReg
                        && state.TryGetValue(fnReg.Number, out var val) && val is FuncPtr fp)
                    {
                        result[ins] = fp.Method;
                    }
                    else if (ins.Operands[0] is MemoryOperand { Base: Register baseReg, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false, Addend: 0 or 8 }
                        && state.TryGetValue(baseReg.Number, out var mVal) && mVal is MethodAnalysisContext mi
                        && IsAllowedIndirectTarget(method, mi) && IsAllowedEntry(mi, ((MemoryOperand)ins.Operands[0]).Addend))
                    {
                        result[ins] = mi;
                    }
                }
                Step(ins, state);
            }
        }
        return result;

        bool TryEntryState(Graphs.Block b, out Dictionary<int, object> s)
        {
            if (b == graph.EntryBlock || b.Predecessors.Count == 0)
            {
                s = new Dictionary<int, object>();
                if (b == graph.EntryBlock && method.AppContext.InstructionSet.CallingConventionResolver is { } conv
                    && conv.ResolveForManagedAtEntry(method).LastOrDefault() is Register miReg)
                {
                    s[miReg.Number] = method;
                }
                return true;
            }
            Dictionary<int, object>? acc = null;
            foreach (var pred in b.Predecessors)
            {
                if (!visited.Contains(pred)) continue;
                var po = outputs[pred];
                if (acc == null)
                {
                    acc = new Dictionary<int, object>(po);
                }
                else
                {
                    foreach (var kv in acc.ToArray())
                        if (!po.TryGetValue(kv.Key, out var v) || !SameAbstractValue(v, kv.Value))
                            acc.Remove(kv.Key);
                }
            }
            if (acc == null) { s = []; return false; }
            s = acc;
            return true;
        }

        static bool StatesEqual(Dictionary<int, object> a, Dictionary<int, object> b)
        {
            if (a.Count != b.Count) return false;
            foreach (var kv in a)
                if (!b.TryGetValue(kv.Key, out var bv) || !SameAbstractValue(kv.Value, bv))
                    return false;
            return true;
        }

        static bool SameAbstractValue(object a, object b)
        {
            if (ReferenceEquals(a, b)) return true;
            return (a, b) switch
            {
                (FuncPtr fa, FuncPtr fb) => NativeMethodInfoDispatchRecovery.SameMethod(fa.Method, fb.Method),
                (MethodRgctxBox ma, MethodRgctxBox mb) => NativeMethodInfoDispatchRecovery.SameMethod(ma.Owner, mb.Owner),
                (RgctxBox ra, RgctxBox rb) => NativeMethodInfoDispatchRecovery.SameType(ra.Owner, rb.Owner),
                (MethodAnalysisContext ma, MethodAnalysisContext mb) => NativeMethodInfoDispatchRecovery.SameMethod(ma, mb),
                (TypeAnalysisContext ta, TypeAnalysisContext tb) => NativeMethodInfoDispatchRecovery.SameType(ta, tb),
                (AllocatedObject oa, AllocatedObject ob) => ReferenceEquals(oa.Origin, ob.Origin)
                    && NativeMethodInfoDispatchRecovery.SameType(oa.Type, ob.Type),
                (AllocatedClass ca, AllocatedClass cb) => SameAbstractValue(ca.Instance, cb.Instance),
                (VirtualEntry va, VirtualEntry vb) => SameAbstractValue(va.Instance, vb.Instance)
                    && NativeMethodInfoDispatchRecovery.SameMethod(va.Method, vb.Method),
                _ => false,
            };
        }

        MethodAnalysisContext? VirtualTarget(ISIL.Instruction call, Dictionary<int, object> state)
        {
            VirtualEntry? entry = null;
            if (call.Operands[0] is Register pointer && state.TryGetValue(pointer.Number, out var value))
                entry = value as VirtualEntry;
            else if (call.Operands[0] is MemoryOperand memory)
                entry = VirtualLoad(memory, state);
            if (entry == null || call.Operands.Count <= 2 || call.Operands[2] is not Register receiver
                || !state.TryGetValue(receiver.Number, out var instance) || instance is not AllocatedObject
                || !SameAbstractValue(instance, entry.Instance)) return null;
            var target = entry.Method;
            var convention = app.InstructionSet.CallingConventionResolver;
            if (!target.IsVirtual || target.IsStatic || target.DeclaringType is not { IsValueType: false }
                || target.GenericParameters.Count != 0 || !IsAllowedIndirectTarget(method, target)
                || convention == null || convention.ReturnsViaHiddenBufferInCaller(target, method)
                || !convention.HasRawArgumentLayout(call, app) || !convention.HasCompleteRawArguments(call, target)) return null;
            return target;
        }

        VirtualEntry? VirtualLoad(MemoryOperand memory, Dictionary<int, object> state)
        {
            if (ptrSize != 8 || app.InstructionSet is not Cpp2IL.Core.InstructionSets.X86InstructionSet
                || memory is not { Base: Register klass, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false,
                    SignExtend: false, ClearUpper32: false, IsLocalStorage: false, RequiredAlignment: 0 }
                || !state.TryGetValue(klass.Number, out var value) || value is not AllocatedClass owner) return null;
            var offset = memory.Addend - vtableOffset;
            if (offset < 0 || offset % 16 != 0 || offset / 16 > int.MaxValue
                || MetadataResolver.ResolveVTableSlot(app, owner.Instance.Type, (int)(offset / 16)) is not { } target) return null;
            return new(owner.Instance, target);
        }

        AllocatedObject? Allocation(ISIL.Instruction instruction, Dictionary<int, object> state)
        {
            if (ptrSize != 8 || app.InstructionSet is not Cpp2IL.Core.InstructionSets.X86InstructionSet) return null;
            TypeAnalysisContext? type = null;
            if (instruction is { OpCode: OpCode.Newobj, Operands: [Register, TypeAnalysisContext direct] }) type = direct;
            else if (instruction is { OpCode: OpCode.Call, IsNonReturning: false, IsVirtualCall: false, HasNativeReturnBuffer: false,
                         Operands: [Immediate address, Register { Name: "rax" }, Register argument, ..] }
                     && app.InstructionSet.CallingConventionResolver?.HasRawArgumentLayout(instruction, app) == true)
            {
                allocators ??= new HashSet<ulong>(app.GetOrCreateKeyFunctionAddresses().Pairs.Where(pair => pair.Key is "il2cpp_object_new"
                    or "il2cpp_vm_object_new" or "il2cpp_codegen_object_new").Select(pair => pair.Value).Where(value => value != 0));
                if (allocators.Contains(address.UnsignedValue) && state.TryGetValue(argument.Number, out var token)) type = token as TypeAnalysisContext;
            }
            if (type is RuntimeClassTypeAnalysisContext runtime) type = runtime.RepresentedType;
            return type != null && ObjectAllocationRecovery.CanAllocate(type, method) ? new(type, instruction) : null;
        }

        static bool IsAllowedIndirectTarget(MethodAnalysisContext caller, MethodAnalysisContext mi)
        {
            if (mi.IsAbstract || mi is OpenGenericSharedMethodAnalysisContext)
                return false;
            if (mi is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true } openCgm)
            {
                return caller is OpenGenericSharedMethodAnalysisContext
                    && openCgm.DeclaringType != null
                    && MetadataValueProof.IsValidClassTokenInMethod(openCgm.DeclaringType, caller)
                    && openCgm.MethodGenericParameters.All(p => MetadataValueProof.IsValidClassTokenInMethod(p, caller));
            }
            return true;
        }

        bool IsAllowedEntry(MethodAnalysisContext target, long offset) => offset == 0
            || offset == 8 && app.MetadataVersion is >= 29 and <= 31.1f
                && target.DeclaringType is { IsValueType: false }
                && target is not ConcreteGenericMethodAnalysisContext { NativeEntryRegistration.AdjustorThunkPtr: not 0 };

        void Step(ISIL.Instruction ins, Dictionary<int, object> state)
        {
            const int stackKeyBias = 0x40000000;
            if (ins is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 64 } dstSlot, Register srcRegForSpill] })
            {
                var sk = stackKeyBias + dstSlot.Offset;
                if (state.TryGetValue(srcRegForSpill.Number, out var sv)) state[sk] = sv;
                else state.Remove(sk);
                return;
            }
            // A native store through a known metadata pointer can change an
            // entry pointer or its context. Its aliases cannot keep a call
            // signature derived before that store.
            if (ins.Destination is MemoryOperand { Base: Register writtenBase }
                && state.ContainsKey(writtenBase.Number))
            {
                // A changed class table invalidates every virtual signature in
                // this method, including a later reload of the same type token.
                damagedVirtualMetadata |= state[writtenBase.Number] is not AllocatedObject;
                state.Clear();
                return;
            }
            object? produced = Allocation(ins, state);
            if (ins is { OpCode: OpCode.Move, Operands: [Register, var src] })
            {
                if (src is Register srcReg && state.TryGetValue(srcReg.Number, out var copied))
                    produced = copied;
                else if (src is StackOffset { WidthBits: 64 } srcSlot && state.TryGetValue(stackKeyBias + srcSlot.Offset, out var reloaded))
                    produced = reloaded;
                else if (src is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } gmem)
                {
                    var va = unchecked((ulong)gmem.Addend);
                    var mUsage = app.LibCpp2IlContext.GetMethodGlobalByAddress(va);
                    if (mUsage is { IsValid: true } && app.ResolveContextForMethod(mUsage) is { } mCtx)
                        produced = mCtx;
                    else
                    {
                        var tUsage = app.LibCpp2IlContext.GetRawTypeGlobalByAddress(va);
                        if (tUsage is { Type: LibCpp2IL.MetadataUsageType.TypeInfo, IsValid: true }
                            && app.ResolveIl2CppType(tUsage.AsType()) is { } tCtx)
                            produced = tCtx;
                    }
                }
                else if (src is MemoryOperand { Base: Register baseReg, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem
                    && state.TryGetValue(baseReg.Number, out var baseVal))
                {
                    if (baseVal is AllocatedObject allocated && mem.Addend == 0
                        && !mem.SignExtend && !mem.ClearUpper32 && !mem.IsLocalStorage && mem.RequiredAlignment == 0)
                    {
                        produced = new AllocatedClass(allocated);
                    }
                    else if (baseVal is AllocatedClass)
                    {
                        produced = VirtualLoad(mem, state);
                    }
                    else if (baseVal is MethodAnalysisContext mi && mem.Addend is 0 or 8)
                    {
                        if (IsAllowedIndirectTarget(method, mi) && IsAllowedEntry(mi, mem.Addend))
                            produced = new FuncPtr(mi);
                    }
                    else if (baseVal is MethodAnalysisContext mi2 && mem.Addend == klassOffset && mi2.DeclaringType != null)
                    {
                        var dt = mi2.DeclaringType;
                        produced = dt is not GenericInstanceTypeAnalysisContext && dt.GenericParameters.Count > 0
                            ? dt.MakeGenericInstanceType(dt.GenericParameters)
                            : dt;
                    }
                    else if (baseVal is MethodAnalysisContext mi3 && mem.Addend == methodRgctxOffset)
                    {
                        produced = new MethodRgctxBox(mi3);
                    }
                    else if (baseVal is TypeAnalysisContext ownerType && mem.Addend == rgctxOffset)
                    {
                        produced = new RgctxBox(ownerType);
                    }
                    else if (baseVal is RgctxBox rgctx && mem.Addend >= 0 && mem.Addend % ptrSize == 0)
                    {
                        var slot = (int)(mem.Addend / ptrSize);
                        if (RgctxResolver.ResolveTypeEntry(rgctx.Owner, slot) is RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } rgMethod })
                            produced = rgMethod;
                    }
                    else if (baseVal is MethodRgctxBox mrgctx && mem.Addend >= 0 && mem.Addend % ptrSize == 0)
                    {
                        var slot = (int)(mem.Addend / ptrSize);
                        if (RgctxResolver.ResolveMethodEntry(mrgctx.Owner, slot) is RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } mrgMethod })
                            produced = mrgMethod;
                    }
                }
            }
            if (ins.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
                foreach (var name in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                    state.Remove(new Register(null, name).Number);
            if (produced is AllocatedObject fresh && ins.OpCode is OpCode.Newobj or OpCode.Call)
                foreach (var pair in state.ToArray())
                    if (pair.Value is AllocatedObject old && ReferenceEquals(old.Origin, fresh.Origin)
                        || pair.Value is AllocatedClass oldClass && ReferenceEquals(oldClass.Instance.Origin, fresh.Origin)
                        || pair.Value is VirtualEntry oldEntry && ReferenceEquals(oldEntry.Instance.Origin, fresh.Origin)) state.Remove(pair.Key);
            if (ins.Destination is Register dst)
            {
                state.Remove(dst.Number);
                if (produced != null) state[dst.Number] = produced;
            }
        }
    }

    private sealed class FuncPtr(MethodAnalysisContext m) { internal readonly MethodAnalysisContext Method = m; }
    private sealed class RgctxBox(TypeAnalysisContext t) { internal readonly TypeAnalysisContext Owner = t; }
    private sealed class MethodRgctxBox(MethodAnalysisContext m) { internal readonly MethodAnalysisContext Owner = m; }
    private sealed record AllocatedObject(TypeAnalysisContext Type, ISIL.Instruction Origin);
    private sealed record AllocatedClass(AllocatedObject Instance);
    private sealed record VirtualEntry(AllocatedObject Instance, MethodAnalysisContext Method);

    internal static void RequireLayout(TypeAnalysisContext type, bool emitted)
        => RequireLayout(type, emitted, false);

    internal static void RequireLayout(TypeAnalysisContext type, bool emitted, bool allowReferences)
    {
        var size = TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes);
        if (size is <= 8 or > 4096)
            throw new DecompilerException("Cannot prove a sequential native value argument layout");
        RequireStorageLayout(type, emitted, allowReferences);
    }

    internal static void RequireStorageLayout(TypeAnalysisContext type, bool emitted, bool allowReferences)
        => RequireLayout(type, emitted, allowReferences, new HashSet<TypeAnalysisContext>());

    // Whole-value managed layout proof for closed generic and/or AutoLayout value types
    // (e.g., KeyValuePair<enum, Ref>, ValueTuple<Ref, int>, MinMaxGradient) used ONLY for whole-value
    // managed transfers (return buffer binding, value argument binding, whole-struct copy,
    // initobj) where individual padding bytes are never observed and field accesses resolve
    // via managed ldfld/stfld rather than raw byte punning.
    internal static bool HasNestedAutoOrGenericLayout(TypeAnalysisContext type)
        => HasNestedAutoOrGenericLayout(type, new HashSet<TypeAnalysisContext>());

    private static bool HasNestedAutoOrGenericLayout(TypeAnalysisContext type, HashSet<TypeAnalysisContext> visited)
    {
        if (!type.IsValueType || type.IsEnumType || !visited.Add(type)) return false;
        if (type is GenericInstanceTypeAnalysisContext) return true;
        if ((type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout) return true;
        return type.Fields.Any(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0
            && f.FieldType.IsValueType && HasNestedAutoOrGenericLayout(f.FieldType, visited));
    }

    internal static bool IsManagedWholeValueLayout(TypeAnalysisContext type)
        => IsManagedWholeValueLayout(type, new HashSet<TypeAnalysisContext>());

    private static bool IsManagedWholeValueLayout(TypeAnalysisContext type, HashSet<TypeAnalysisContext> active)
    {
        if (!type.IsValueType || type.IsEnumType) return false;
        var ptrSize = type.AppContext.Binary.PointerSizeBytes;
        var size = TypeSizes.UnboxedSize(type, ptrSize);
        if (size is <= 8 or > 4096) return false;
        if (type is GenericInstanceTypeAnalysisContext)
            return MetadataValueProof.IsClosedClassToken(type)
                && GenericInstanceFieldLayout.ComputeUnboxedLayout(type, ptrSize) is { } layout && layout.Size == size;
        if (type.GenericParameters.Count == 0
            && ((type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout || HasNestedAutoOrGenericLayout(type))
            && type.BaseType?.FullName == "System.ValueType")
        {
            if (!active.Add(type)) return false;
            try
            {
                var fields = type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToArray();
                if (fields.Length == 0) return false;
                var occupied = new bool[size];
                foreach (var f in fields)
                {
                    if (f.Offset < 0) return false;
                    int? w;
                    if (NativeScalarValueLayout.Width(f.FieldType) is { } sw) w = sw;
                    else if (NativeReferenceValueCopies.IsReference(f.FieldType)) w = ptrSize;
                    else if (f.FieldType.IsValueType && TypeSizes.UnboxedSize(f.FieldType, ptrSize) is var u && u > 0)
                    {
                        if (u > 8 && !IsManagedWholeValueLayout(f.FieldType, active)) return false;
                        w = (int)u;
                    }
                    else return false;
                    if (w is null or <= 0 || f.Offset + w.Value > size) return false;
                    for (var b = f.Offset; b < f.Offset + w.Value; b++)
                    {
                        if (occupied[b]) return false;
                        occupied[b] = true;
                    }
                }
                return true;
            }
            finally { active.Remove(type); }
        }
        try
        {
            RequireStorageLayout(type, emitted: false, allowReferences: true);
            return true;
        }
        catch (DecompilerException)
        {
            return false;
        }
    }

    private static (int Size, int Alignment) RequireLayout(TypeAnalysisContext type, bool emitted, bool allowReferences, HashSet<TypeAnalysisContext> active)
    {
        var size = TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes);
        if (!type.IsValueType || type.IsEnumType || type.GenericParameters.Count != 0 || type is GenericInstanceTypeAnalysisContext
            || (type.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout || size is <= 0 or > 4096
            || type.BaseType?.FullName != "System.ValueType")
            throw new DecompilerException("Cannot prove a sequential native value argument layout");
        if (!active.Add(type)) throw new DecompilerException("Native value argument has a recursive field layout");
        try
        {
            var fields = type.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0).ToArray();
            var packing = type.Definition is { PackingSizeIsDefault: false } definition ? definition.PackingSize : 0;
            var offset = 0; var alignment = 1;
            foreach (var field in fields)
            {
                int width, naturalAlignment;
                if (NativeScalarValueLayout.Width(field.FieldType) is { } scalarWidth)
                    width = naturalAlignment = scalarWidth;
                else if (allowReferences && NativeReferenceValueCopies.IsReference(field.FieldType))
                    width = naturalAlignment = type.AppContext.Binary.PointerSizeBytes;
                else if (field.FieldType.IsValueType && field.FieldType is not ReferencedTypeAnalysisContext)
                    (width, naturalAlignment) = RequireLayout(field.FieldType, emitted, allowReferences, active);
                else
                    throw new DecompilerException("Native value argument contains references or unknown field storage");
                var fieldAlignment = packing == 0 ? naturalAlignment : Math.Min(naturalAlignment, (int)packing);
                alignment = Math.Max(alignment, fieldAlignment);
                offset = (offset + fieldAlignment - 1) & -fieldAlignment;
                if (field.Offset != offset) throw new DecompilerException("Native value argument field offsets differ from its layout");
                offset += width;
            }
            if (fields.Length == 0 || ((offset + alignment - 1) & -alignment) != size)
                throw new DecompilerException("Native value argument size differs from its field layout");
            if (!emitted) return ((int)size, alignment);
            var managed = type.GetExtraData<TypeDefinition>("AsmResolverType");
            if (managed == null || !managed.IsSequentialLayout || managed.BaseType?.FullName != "System.ValueType"
                || (managed.ClassLayout?.PackingSize ?? 0) != packing || managed.ClassLayout is { ClassSize: > 0 } layout && layout.ClassSize != size)
                throw new DecompilerException("Cannot prove emitted native value argument storage");
            var declared = managed.Fields.Where(field => !field.IsStatic).ToArray();
            if (declared.Length != fields.Length) throw new DecompilerException("Native value argument fields differ from emitted fields");
            for (var index = 0; index < fields.Length; index++)
            {
                var field = fields[index].GetExtraData<FieldDefinition>("AsmResolverField");
                if (field == null || !ReferenceEquals(declared[index], field) || field.DeclaringType != managed
                    || !SignatureComparer.Default.Equals(field.Signature?.FieldType, fields[index].FieldType.ToTypeSignature()))
                    throw new DecompilerException("Native value argument field types or order differ from emitted fields");
            }
            return ((int)size, alignment);
        }
        finally { active.Remove(type); }
    }
}
