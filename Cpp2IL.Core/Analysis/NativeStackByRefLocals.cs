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
        internal HashSet<Graphs.Block>? AllowedBlocks { get; set; }
    }

    internal static void Bind(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }) return;
        var graph = method.ControlFlowGraph!;
        if (!graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: StackOffset })))
            return;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        var calls = new List<(Instruction Call, MethodAnalysisContext Target, bool IsRawGeneric)>();
        var boxCalls = new List<(Instruction Call, TypeAnalysisContext BoxedType)>();
        var storageSeq = 0;
        Dictionary<Instruction, Dictionary<int, ConcreteGenericMethodAnalysisContext>>? methodInfoStates = null;
        Dictionary<Instruction, Dictionary<int, TypeAnalysisContext>>? typeStates = null;
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();

        var indirectTargets = graph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall)
            ? NativeStackValueArguments.ResolveIndirectMethodInfoTargets(method, graph)
            : [];
        foreach (var kv in indirectTargets)
        {
            var indCall = kv.Key;
            var indTarget = kv.Value;
            if (method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBufferInCaller(indTarget, method) == true)
                continue;
            var hasStructByRef = (!indTarget.IsStatic && indTarget.DeclaringType is { IsValueType: true, IsEnumType: false } dt
                && NativeScalarValueLayout.Width(dt) == null)
                || indTarget.Parameters.Any(p => p.ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } et }
                    && NativeScalarValueLayout.Width(et) == null);
            if (hasStructByRef)
                calls.Add((indCall, indTarget, true));
        }

        foreach (var ins in graph.Instructions)
        {
            if (!ins.IsCall || ins.Operands.Count == 0)
                continue;

            if (ins.NativeArgumentRegisters != null && ins.Operands[0] is MethodAnalysisContext resolved
                && method.AppContext.InstructionSet.CallingConventionResolver is { } rawConvention
                && rawConvention.HasRawArgumentLayout(ins, method.AppContext))
            {
                calls.Add((ins, resolved, true));
                continue;
            }

            // Composite/non-scalar boxing (`il2cpp_value_box(TypeInfo(T), &stackSlot)`):
            // scalar types (1/2/4/8B primitives/enums) stay with NativeBoxedStackStorage.
            if (ins.OpCode == OpCode.Call && ins.Operands.Count >= 4 && !ins.IsVirtualCall && !ins.HasNativeReturnBuffer && !ins.IsNonReturning
                && (ins.Operands[0] is StringLiteral { Value: "il2cpp_value_box" or "il2cpp_vm_object_box" }
                    || ins.Operands[0] is Immediate boxAddr && boxAddr.UnsignedValue != 0
                        && (boxAddr.UnsignedValue == keys.il2cpp_value_box || boxAddr.UnsignedValue == keys.il2cpp_vm_object_box))
                && (ins.NativeArgumentRegisters == null || (ins.NativeArgumentRegisters.Count >= 2 && ins.NativeArgumentRegisters[0] == "rcx" && ins.NativeArgumentRegisters[1] == "rdx")))
            {
                typeStates ??= BoxTypeStates(method);
                var boxedType = ResolveBoxType(ins.Operands[2], typeStates.TryGetValue(ins, out var ts) ? ts : null, method);
                if (boxedType is { IsValueType: true, IsEnumType: false } && NativeScalarValueLayout.Width(boxedType) == null)
                    boxCalls.Add((ins, boxedType));
                continue;
            }

            if (ins.NativeArgumentRegisters == null)
            {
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
                    calls.Add((ins, target, false));
                continue;
            }

            if (ins.Operands[0] is Immediate exactAddr && exactAddr.UnsignedValue != 0
                && !method.AppContext.MethodsByAddress.ContainsKey(exactAddr.UnsignedValue)
                && NativeOutlinedHelperRecovery.GetExactLtcgClone(method.AppContext, exactAddr.UnsignedValue) is { } exactClone)
            {
                var hasStructByRef = (!exactClone.IsStatic && exactClone.DeclaringType is { IsValueType: true, IsEnumType: false } dt
                    && NativeScalarValueLayout.Width(dt) == null)
                    || exactClone.Parameters.Any(p => p.ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } et }
                        && NativeScalarValueLayout.Width(et) == null);
                if (hasStructByRef)
                {
                    calls.Add((ins, exactClone, true));
                    continue;
                }
            }

            // Shared generic calls with value-type receiver or ByRef<TStruct> parameters
            // (e.g. List<T>.Enumerator.MoveNext, ReadOnlySpan<T>.ToArray, AwaitUnsafeOnCompleted<TAwaiter, TStateMachine>)
            // have raw register layouts; recover their concrete target via the hidden MethodInfo* register.
            if (ins.Operands[0] is Immediate genAddr && genAddr.UnsignedValue != 0
                && method.AppContext.MethodsByAddress.TryGetValue(genAddr.UnsignedValue, out var genCands)
                && genCands.Any(c => c is ConcreteGenericMethodAnalysisContext cm
                    && ((!cm.IsStatic && cm.DeclaringType?.IsValueType == true)
                        || cm.Parameters.Any(p => p.ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } }))))
            {
                if (methodInfoStates == null)
                {
                    // Run MethodInfoStates if the method loads a RIP-relative global OR is an open-generic shared body
                    // (which reads MethodInfo* from its own incoming method/type RGCTX).
                    if (method is not OpenGenericSharedMethodAnalysisContext
                        && !graph.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [Register, MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false }] }))
                        continue;
                    methodInfoStates = MethodInfoStates(method);
                }
                if (methodInfoStates.TryGetValue(ins, out var st)
                    && ResolveSharedGenericByMethodInfo(method, ins, genAddr.UnsignedValue, st) is { } concreteTarget)
                {
                    var convention = method.AppContext.InstructionSet.CallingConventionResolver!;
                    if (convention.ReturnsViaHiddenBufferInCaller(concreteTarget, method)
                        && ins.OpCode == OpCode.Call && ins.Destination is Register result
                        && result.Name == convention.ReturnRegister(concreteTarget).Name
                        && convention.HasCompleteRawArgumentsInCaller(ins, concreteTarget, method))
                    {
                        // Resolve before SSA so the complete native output
                        // and the value-type receiver have separate storage.
                        convention.RemapRawArgumentsInCaller(ins, concreteTarget, method);
                        if (ins.NativeArgumentRegisters == null && ins.HasNativeReturnBuffer)
                            ins.SetOperand(0, concreteTarget);
                    }
                    calls.Add((ins, concreteTarget, true));
                }
            }
        }
        if (calls.Count == 0 && boxCalls.Count == 0) return;

        // A just-resolved shared call may have exposed a hidden result
        // buffer after the stack analyzer's initial buffer binding pass.
        if (calls.Any(pair => pair.IsRawGeneric && pair.Call.HasNativeReturnBuffer))
            NativeStackReturnBuffers.Bind(method);

        var states = NativeStackReturnBuffers.StackAddresses(graph, true);
        var regions = new List<Region>();
        var rawTargetMap = calls.Where(c => c.IsRawGeneric || c.Call.NativeArgumentRegisters != null).ToDictionary(c => c.Call, c => c.Target);
        var boxCallMap = boxCalls.ToDictionary(b => b.Call, b => b.BoxedType);
        var reusedArguments = calls.SelectMany(pair => ManagedArguments(method, pair.Call, pair.Target)
                .Select(argument => (Call: pair.Call, argument.Operand,
                    Type: argument.IsReceiver ? argument.Type : (argument.Type as ByRefTypeAnalysisContext)?.ElementType)))
            .Where(argument => argument.Type is { IsValueType: true, IsEnumType: false })
            .Select(argument => (argument.Call, argument.Operand, argument.Type!)).ToArray();
        NativeReusedArgumentStorage.Bind(method, reusedArguments, states);

        foreach (var (boxCall, boxedType) in boxCalls)
            TryAddCandidate(boxCall.Operands[3], boxedType, states[boxCall]);

        foreach (var (call, target, _) in calls)
        {
            foreach (var (operand, type, isReceiver) in ManagedArguments(method, call, target))
            {
                var elemType = isReceiver ? type : (type as ByRefTypeAnalysisContext)?.ElementType;
                if (elemType is not { IsValueType: true, IsEnumType: false }) continue;
                if (NativeScalarValueLayout.Width(elemType) != null)
                    continue;
                TryAddCandidate(call.Operands[operand], elemType, states[call]);
            }
        }

        if (regions.Count == 0) return;

        // Also bind any private stack source range completely copied into a 16-byte candidate region via
        // same-block 128-bit `movaps/movups/movdqa` (e.g. ValueTuple<Ref, int> built at [rsp+20h] and copied
        // Reverse-propagate stack-to-stack struct copies (>=16B, single or multi-chunk, including
        // zero-propagated chunks such as 24B List<T>.Enumerator / 40B Dictionary<K,V>.Enumerator copies).
        var reverseCopies = FindReverseStructCopies(method, graph, regions, rawTargetMap, TryAddOffsetCandidate);

        // Validate all candidate regions in a single pass over graph.Instructions (O(N * log R) / O(N) instead of O(R * N)).
        var validRegions = FilterValidRegions(method, graph, states, rawTargetMap, boxCallMap, regions);
        if (validRegions.Count == 0) return;

        // Replace verified reverse struct stack copies with whole-struct `Move destStorage, srcStorage` before rewriting accesses.
        var validSet = new HashSet<Region>(validRegions);
        foreach (var (deadLoads, speculativeClears, stores, srcRegion, dstRegion) in reverseCopies)
        {
            if (!validSet.Contains(srcRegion) || !validSet.Contains(dstRegion)) continue;
            if (srcRegion.AllowedBlocks != null || dstRegion.AllowedBlocks != null) continue;
            foreach (var (specCall, opIdx) in speculativeClears) specCall.SetOperand(opIdx, new VectorZeroLiteral());
            foreach (var load in deadLoads) { load.OpCode = OpCode.Nop; load.SetOperands(); }
            for (var s = 0; s < stores.Count - 1; s++) { stores[s].OpCode = OpCode.Nop; stores[s].SetOperands(); }
            var last = stores[^1];
            last.OpCode = OpCode.Move;
            last.SetOperands(dstRegion.Storage, srcRegion.Storage);
        }

        var storageTypes = new Dictionary<string, TypeAnalysisContext>(
            method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) ?? []);
        foreach (var region in validRegions)
            storageTypes[region.Storage.Name] = region.Type;
        method.PutExtraData(NativeStackReturnBuffers.TypesKey, storageTypes);

        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
        {
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                var addressed = operand as AddressOf;
                var slot = (addressed?.Target ?? operand) as StackOffset?;
                if (slot is { } stack)
                {
                    var region = validRegions.FirstOrDefault(r => stack.Offset >= r.Start && stack.Offset < r.End
                        && (r.AllowedBlocks == null || r.AllowedBlocks.Contains(block)));
                    if (region == null) continue;
                    if (addressed != null)
                    {
                        instruction.SetOperand(index, stack.Offset == region.Start
                            ? new AddressOf(region.Storage)
                            : new AddressOf(new MemoryOperand(region.Storage, addend: stack.Offset - region.Start)
                            {
                                WidthBits = stack.WidthBits,
                            }));
                    }
                    else
                    {
                        instruction.SetOperand(index, new MemoryOperand(region.Storage, addend: stack.Offset - region.Start)
                        {
                            WidthBits = stack.WidthBits,
                            RequiredAlignment = 0, // verified 16-byte Win64 stack alignment in ValidateRegion
                            IsLocalStorage = region.Storage.LocalStorageSizeBytes == 8 && stack.Offset == region.Start && stack.WidthBits == 64,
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
                    var region = validRegions.FirstOrDefault(r => abs >= r.Start && abs < r.End
                        && (r.AllowedBlocks == null || r.AllowedBlocks.Contains(block)));
                    if (region == null) continue;
                    mem.Base = region.Storage;
                    mem.Addend = abs - region.Start;
                    mem.RequiredAlignment = 0;
                    mem.IsLocalStorage = region.Storage.LocalStorageSizeBytes == 8 && mem.Addend == 0 && mem.WidthBits == 64;
                    instruction.SetOperand(index, mem);
                }
            }
        }

        void TryAddCandidate(IOperand op, TypeAnalysisContext elemType, Dictionary<int, int> state)
        {
            var size = TypeSizes.UnboxedSizeInCaller(elemType, ptrSize, method);
            if (size is < 8 or > 4096) return;
            var start = NativeStackReturnBuffers.Address(op, state);
            if (start == null || start.Value >= 0 || (long)start.Value + size > 0) return;
            TryAddOffsetCandidate(start.Value, elemType);
        }

        Region? TryAddOffsetCandidate(int startOff, TypeAnalysisContext elemType)
        {
            var size = TypeSizes.UnboxedSizeInCaller(elemType, ptrSize, method);
            if (size is < 8 or > 4096 || startOff >= 0 || (long)startOff + size > 0) return null;

            var layoutType = method is OpenGenericSharedMethodAnalysisContext
                && elemType is GenericInstanceTypeAnalysisContext
                && TypeSizes.UnboxedSize(elemType, ptrSize) == 0
                ? TypeSizes.SubstituteOpenParamsWithObject(elemType, method.AppContext.SystemTypes.SystemObjectType)
                : elemType;
            if (!NativeStackValueArguments.IsManagedWholeValueLayout(layoutType))
            {
                try { NativeStackValueArguments.RequireStorageLayout(layoutType, emitted: false, allowReferences: true); }
                catch (DecompilerException) { return null; }
            }

            var overlaps = regions.Where(r => r.Start < (long)startOff + size && startOff < r.End).ToList();
            if (overlaps.Count > 0)
            {
                var exactMatch = overlaps.FirstOrDefault(r => r.Start == startOff && r.Size == size && r.Type.FullName == elemType.FullName);
                if (exactMatch != null) return exactMatch;

                if (overlaps.Count == 1)
                {
                    var existing = overlaps[0];
                    // Inner nested field already contained inside an enclosing struct region (e.g. `<>t__builder` inside async state machine `d__10`).
                    if (startOff >= existing.Start && (long)startOff + size <= existing.End
                        && HasExactNestedFieldAtOffset(existing.Type, startOff - existing.Start, elemType, 0))
                        return existing;
                }
                // Enclosing struct region containing one or more inner nested-field regions (e.g. `d__10` enclosing `<>t__builder`).
                if (overlaps.All(r => r.Start >= startOff && r.End <= (long)startOff + size
                    && HasExactNestedFieldAtOffset(elemType, r.Start - startOff, r.Type, 0)))
                {
                    foreach (var inner in overlaps) regions.Remove(inner);
                }
                // Otherwise keep both overlapping candidates with distinct storage names so FilterValidRegions
                // can test CFG-component scoping or sequential kill-separated lifetime splitting (MSVC stack coloring).
            }

            var baseName = "native_stack_byref_" + (-startOff).ToString("X");
            var storageName = regions.Any(r => r.Storage.Name == baseName) ? baseName + "_" + (++storageSeq) : baseName;
            var created = new Region(startOff, checked((int)size), elemType,
                new Register(null, storageName) { IsStorage = true,
                    LocalStorageSizeBytes = size == 8 && NativeScalarValueLayout.MemoryWidth(elemType) == 64 ? 8 : 0 });
            regions.Add(created);
            return created;
        }
    }

    private static List<(List<Instruction> DeadLoads, List<(Instruction Call, int OpIdx)> SpeculativeClears, List<Instruction> Stores, Region Src, Region Dst)> FindReverseStructCopies(
        MethodAnalysisContext method, ISILControlFlowGraph graph, List<Region> regions,
        Dictionary<Instruction, MethodAnalysisContext> rawTargetMap,
        System.Func<int, TypeAnalysisContext, Region?> addAtOffset)
    {
        var copies = new List<(List<Instruction>, List<(Instruction, int)>, List<Instruction>, Region, Region)>();
        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        var initial = regions.Where(r => r.Size >= 16 && r.Size <= 256).ToArray();
        if (initial.Length == 0) return copies;
        var claimedStores = new HashSet<Instruction>();
        foreach (var block in graph.Blocks)
        {
            var insns = block.Instructions;
            for (var i = 0; i < insns.Count; i++)
            {
                if (insns[i] is not { OpCode: OpCode.Move, Operands: [StackOffset firstDst, _] })
                    continue;
                if (claimedStores.Contains(insns[i])) continue;
                var dstRegion = initial.FirstOrDefault(r => firstDst.Offset >= r.Start && firstDst.Offset < r.End);
                if (dstRegion == null) continue;

                // Gather contiguous non-overlapping stores into dstRegion inside a call-free segment starting at `i`.
                var covered = new bool[dstRegion.Size];
                var chunkStores = new List<(Instruction Store, int RelOff, int WidthBytes, IOperand SrcOp, int StoreIdx)>();
                var complete = false;
                for (var j = i; j < insns.Count; j++)
                {
                    var cur = insns[j];
                    if (cur.IsCall || cur.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                        break;
                    if (cur is { OpCode: OpCode.Move, Operands: [StackOffset sSlot, var sVal] }
                        && sSlot.Offset >= dstRegion.Start && sSlot.Offset < dstRegion.End)
                    {
                        var rel = sSlot.Offset - dstRegion.Start;
                        var wBytes = sSlot.WidthBits / 8;
                        if (sSlot.WidthBits is not (8 or 16 or 32 or 64 or 128) || rel + wBytes > dstRegion.Size) break;
                        var overlap = false;
                        for (var b = rel; b < rel + wBytes; b++) { if (covered[b]) { overlap = true; break; } covered[b] = true; }
                        if (overlap) break;
                        chunkStores.Add((cur, rel, wBytes, sVal, j));
                        if (covered.All(x => x)) { complete = true; break; }
                    }
                    else if (cur.Operands.Any(o => o is StackOffset so && so.Offset < dstRegion.End && (long)so.Offset + System.Math.Max(1, so.WidthBits / 8) > dstRegion.Start))
                    {
                        break;
                    }
                }
                if (!complete) continue;

                // Match each chunk to either a same-block load from `srcStart + relOff` or a zero-propagated chunk
                // whose corresponding slice `[srcStart + relOff .. +w)` was also proven zero in the same call-free segment.
                int? srcStart = null;
                var deadLoads = new List<Instruction>();
                var speculativeClears = new List<(Instruction, int)>();
                var zeroChunks = new List<(int RelOff, int WidthBytes, int StoreIdx)>();
                var valid = true;
                var lastStoreIdx = chunkStores[^1].StoreIdx;

                foreach (var (storeIns, relOff, wBytes, srcOp, storeIdx) in chunkStores)
                {
                    if (IsZeroConstantInSegment(insns, storeIdx, srcOp))
                    {
                        zeroChunks.Add((relOff, wBytes, storeIdx));
                        continue;
                    }
                    if (srcOp is not Register vecReg) { valid = false; break; }
                    Instruction? matchedLoad = null;
                    int matchedSrcOff = 0;
                    for (var k = storeIdx - 1; k >= 0; k--)
                    {
                        var prev = insns[k];
                        if (prev.IsCall || prev.OpCode is OpCode.IndirectCall) break;
                        if (prev.Destination is Register dr && dr.Number == vecReg.Number)
                        {
                            if (prev is { OpCode: OpCode.Move, Operands: [_, StackOffset srcSlot] }
                                && srcSlot.WidthBits == wBytes * 8)
                            {
                                matchedLoad = prev;
                                matchedSrcOff = srcSlot.Offset - relOff;
                            }
                            break;
                        }
                    }
                    if (matchedLoad == null || matchedSrcOff == dstRegion.Start) { valid = false; break; }
                    if (srcStart == null) srcStart = matchedSrcOff;
                    else if (srcStart.Value != matchedSrcOff) { valid = false; break; }

                    // Ensure `vecReg` is not read after `storeIdx` in this block before being overwritten (so load can be nopped).
                    // Ignore speculative Win64 volatile XMM arguments (`xmm0..xmm5`) on known calls whose ABI does not read `vecReg`.
                    var usedAfter = false;
                    var isVolatileXmm = vecReg.Name is "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5";
                    for (var j = storeIdx + 1; j < insns.Count; j++)
                    {
                        var aft = insns[j];
                        if (isVolatileXmm && aft.IsCall && aft.Operands.Count > 0)
                        {
                            var callee = aft.Operands[0] as MethodAnalysisContext;
                            if (callee == null && rawTargetMap.TryGetValue(aft, out var rt)) callee = rt;
                            if (callee == null && aft.Operands[0] is Immediate addr
                                && method.AppContext.MethodsByAddress.TryGetValue(addr.UnsignedValue, out var cands) && cands.Count == 1)
                                callee = cands[0];
                            if (callee != null && convention != null)
                            {
                                var expected = convention.ResolveForManagedInCaller(callee, method);
                                var takesVecReg = expected.Any(e => e is Register er && er.Name == vecReg.Name);
                                if (!takesVecReg)
                                {
                                    var argStart = aft.OpCode == OpCode.Call ? 2 : 1;
                                    for (var oi = argStart; oi < aft.Operands.Count; oi++)
                                        if (aft.Operands[oi] is Register r && r.Number == vecReg.Number)
                                            speculativeClears.Add((aft, oi));
                                    break; // Win64 call clobbers volatile xmm0..xmm5
                                }
                            }
                        }
                        if (aft.Operands.Any(o => o is Register r && r.Number == vecReg.Number && !ReferenceEquals(o, aft.Destination)))
                        { usedAfter = true; break; }
                        if (aft.Destination is Register ad && ad.Number == vecReg.Number) break;
                    }
                    if (!usedAfter) deadLoads.Add(matchedLoad);
                }

                if (!valid || srcStart == null) continue;
                var srcOff = srcStart.Value;
                if (srcOff < dstRegion.End && (long)srcOff + dstRegion.Size > dstRegion.Start) continue;

                // Verify every zero-propagated chunk was ALSO proven all-zero at `[srcOff + relOff .. +w)` before `storeIdx`.
                foreach (var (relOff, wBytes, storeIdx) in zeroChunks)
                {
                    if (!SliceIsProvenZeroAt(block, storeIdx, srcOff + relOff, wBytes, new HashSet<Block>(), 0))
                    { valid = false; break; }
                }
                if (!valid) continue;

                // Verify NO write to `src` occurs between the earliest chunk load and `lastStoreIdx`.
                var earliest = deadLoads.Count > 0 ? deadLoads.Min(l => insns.IndexOf(l)) : chunkStores[0].StoreIdx;
                for (var k = earliest; k < lastStoreIdx; k++)
                {
                    if (insns[k].Destination is StackOffset wso
                        && wso.Offset < (long)srcOff + dstRegion.Size
                        && (long)wso.Offset + System.Math.Max(1, wso.WidthBits / 8) > srcOff)
                    { valid = false; break; }
                }
                if (!valid) continue;

                if (addAtOffset(srcOff, dstRegion.Type) is { } srcRegion)
                {
                    var storesList = chunkStores.Select(c => c.Store).ToList();
                    foreach (var s in storesList) claimedStores.Add(s);
                    copies.Add((deadLoads, speculativeClears, storesList, srcRegion, dstRegion));
                    i = lastStoreIdx;
                }
            }
        }
        return copies;

        static bool IsZeroConstantInSegment(List<Instruction> insns, int beforeIdx, IOperand op)
        {
            if (op is VectorZeroLiteral or Immediate { Value: 0 }) return true;
            if (op is not Register reg) return false;
            for (var k = beforeIdx - 1; k >= 0; k--)
            {
                var prev = insns[k];
                if (prev.IsCall || prev.OpCode is OpCode.IndirectCall) return false;
                if (prev.Destination is Register dr && dr.Number == reg.Number)
                    return prev is { OpCode: OpCode.Move, Operands: [_, VectorZeroLiteral or Immediate { Value: 0 }] };
            }
            return false;
        }

        static bool SliceIsProvenZeroAt(Block curBlock, int beforeIdx, int sliceStart, int sliceLen, HashSet<Block> visited, int depth)
        {
            if (depth > 8) return false;
            var insns = curBlock.Instructions;
            var zeroed = new bool[sliceLen];
            var sliceEnd = sliceStart + sliceLen;
            for (var k = beforeIdx - 1; k >= 0; k--)
            {
                var prev = insns[k];
                if (prev.IsCall || prev.OpCode is OpCode.IndirectCall) return false;
                if (prev is { OpCode: OpCode.Move, Operands: [StackOffset slot, var val] })
                {
                    var w = slot.WidthBits / 8;
                    if (w <= 0 || slot.Offset >= sliceEnd || slot.Offset + w <= sliceStart) continue;
                    var isZero = IsZeroConstantInSegment(insns, k, val);
                    var lo = System.Math.Max(sliceStart, slot.Offset);
                    var hi = System.Math.Min(sliceEnd, slot.Offset + w);
                    for (var b = lo; b < hi; b++)
                    {
                        if (!zeroed[b - sliceStart])
                        {
                            if (!isZero) return false;
                            zeroed[b - sliceStart] = true;
                        }
                    }
                    if (zeroed.All(x => x)) return true;
                }
            }
            if (zeroed.All(x => x)) return true;
            if (curBlock.Predecessors.Count == 0 || !visited.Add(curBlock)) return false;
            try
            {
                // Verify every non-back-edge incoming predecessor proves the remaining unzeroed byte sub-ranges as zero.
                // Skip active-stack back-edges (e.g. Boehm write-barrier `lock cmpxchg; jne self` spin-loops that do not
                // write the slice), requiring at least one non-cyclic predecessor so unreachable self-loops never pass.
                var checkedNonCyclic = false;
                foreach (var pred in curBlock.Predecessors)
                {
                    if (visited.Contains(pred)) continue;
                    checkedNonCyclic = true;
                    if (pred.Instructions.Count == 0 && pred.Predecessors.Count == 0) return false;
                    // Check remaining contiguous unzeroed spans.
                    var spanStart = -1;
                    for (var idx = 0; idx <= sliceLen; idx++)
                    {
                        var need = idx < sliceLen && !zeroed[idx];
                        if (need && spanStart < 0) spanStart = idx;
                        else if (!need && spanStart >= 0)
                        {
                            if (!SliceIsProvenZeroAt(pred, pred.Instructions.Count, sliceStart + spanStart, idx - spanStart, visited, depth + 1))
                                return false;
                            spanStart = -1;
                        }
                    }
                }
                return checkedNonCyclic;
            }
            finally { visited.Remove(curBlock); }
        }
    }

    private static TypeAnalysisContext? ResolveBoxType(IOperand operand, Dictionary<int, TypeAnalysisContext>? state, MethodAnalysisContext method)
    {
        if (operand is TypeAnalysisContext t) return t;
        if (operand is Register r && state != null && state.TryGetValue(r.Number, out var rt)) return rt;
        if (operand is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem)
        {
            var usage = method.AppContext.LibCpp2IlContext.GetRawTypeGlobalByAddress(unchecked((ulong)mem.Addend));
            if (usage is { Type: LibCpp2IL.MetadataUsageType.TypeInfo, IsValid: true })
                return method.AppContext.ResolveIl2CppType(usage.AsType());
        }
        return null;
    }

    private static Dictionary<Instruction, Dictionary<int, TypeAnalysisContext>> BoxTypeStates(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var outputs = cfg.Blocks.ToDictionary(b => b, _ => new Dictionary<int, TypeAnalysisContext>());
        var queue = new Queue<Block>(cfg.Blocks);
        var queued = new HashSet<Block>(cfg.Blocks);
        var visits = 0;
        while (queue.Count != 0)
        {
            if (++visits > 50000) break;
            var block = queue.Dequeue(); queued.Remove(block);
            var state = Entry(cfg, block, outputs);
            foreach (var ins in block.Instructions) Step(method, ins, state);
            if (state.Count == outputs[block].Count && state.All(p => outputs[block].TryGetValue(p.Key, out var v) && ReferenceEquals(v, p.Value)))
                continue;
            outputs[block] = state;
            foreach (var succ in block.Successors) if (queued.Add(succ)) queue.Enqueue(succ);
        }
        var states = new Dictionary<Instruction, Dictionary<int, TypeAnalysisContext>>();
        foreach (var block in cfg.Blocks)
        {
            var state = Entry(cfg, block, outputs);
            foreach (var ins in block.Instructions)
            {
                if (ins.IsCall) states[ins] = new Dictionary<int, TypeAnalysisContext>(state);
                Step(method, ins, state);
            }
        }
        return states;

        static Dictionary<int, TypeAnalysisContext> Entry(ISILControlFlowGraph g, Block b, Dictionary<Block, Dictionary<int, TypeAnalysisContext>> outs)
        {
            if (b == g.EntryBlock || b.Predecessors.Count == 0) return new Dictionary<int, TypeAnalysisContext>();
            var first = outs[b.Predecessors[0]];
            if (first.Count == 0) return new Dictionary<int, TypeAnalysisContext>();
            var s = new Dictionary<int, TypeAnalysisContext>(first);
            for (var p = 1; p < b.Predecessors.Count && s.Count > 0; p++)
            {
                var po = outs[b.Predecessors[p]];
                foreach (var pair in s.ToArray())
                    if (!po.TryGetValue(pair.Key, out var v) || !ReferenceEquals(v, pair.Value)) s.Remove(pair.Key);
            }
            return s;
        }

        static void Step(MethodAnalysisContext m, Instruction ins, Dictionary<int, TypeAnalysisContext> state)
        {
            var type = ins is { OpCode: OpCode.Move, Operands: [Register, var src] } ? ResolveBoxType(src, state, m) : null;
            if (ins.Destination is Register dst)
            {
                state.Remove(dst.Number);
                if (type != null) state[dst.Number] = type;
            }
            if (ins.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
                foreach (var name in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                    state.Remove(new Register(null, name).Number);
        }
    }

    private static IEnumerable<(int Operand, TypeAnalysisContext Type, bool IsReceiver)> ManagedArguments(
        MethodAnalysisContext caller, Instruction call, MethodAnalysisContext target)
    {
        var first = call.OpCode is OpCode.Call or OpCode.IndirectCall ? 2 : 1;
        var count = (target.IsStatic ? 0 : 1) + target.Parameters.Count;
        var convention = caller.AppContext.InstructionSet.CallingConventionResolver;
        var raw = call.NativeArgumentRegisters != null;
        if (raw && (convention == null || !convention.HasRawArgumentLayout(call, caller.AppContext))) yield break;
        var slots = raw ? convention!.ResolveForManagedInCaller(target, caller) : null;
        for (var index = 0; index < count; index++)
        {
            var operand = first + index;
            if (raw)
            {
                if (index >= slots!.Length) continue;
                if (slots[index] is Register register)
                {
                    var nativeIndex = call.NativeArgumentRegisters!.IndexOf(register.Name);
                    if (nativeIndex < 0) continue;
                    operand = first + nativeIndex;
                }
                else if (slots[index] is StackOffset stack)
                {
                    var nativeIndex = call.NativeStackArgumentOffsets?.IndexOf(stack.Offset) ?? -1;
                    if (nativeIndex < 0) continue;
                    operand = first + call.NativeArgumentRegisters!.Count + nativeIndex;
                }
                else continue;
            }
            if (operand >= call.Operands.Count) continue;
            var receiver = !target.IsStatic && index == 0;
            var type = receiver ? target.DeclaringType! : target.Parameters[index - (target.IsStatic ? 0 : 1)].ParameterType;
            yield return (operand, type, receiver);
        }
    }

    private static MethodAnalysisContext? ResolveSharedGenericByMethodInfo(MethodAnalysisContext method, Instruction call,
        ulong address, Dictionary<int, ConcreteGenericMethodAnalysisContext> infoState)
    {
        if (call.NativeArgumentRegisters is not { Count: > 0 } regNames) return null;
        var argStart = call.OpCode == OpCode.Call ? 2 : 1;
        // Inspect integer argument registers (rdx, r8, r9) for a proven ConcreteGenericMethodAnalysisContext MethodInfo*
        // whose shared unboxed body matches `address`.
        for (var i = 1; i < regNames.Count && argStart + i < call.Operands.Count; i++)
        {
            if (regNames[i] is not ("rdx" or "r8" or "r9")) continue;
            if (call.Operands[argStart + i] is not Register reg || !infoState.TryGetValue(reg.Number, out var original))
                continue;
            if (original.DeclaringType == null || original.IsAbstract)
                continue;
            var isOpenInShared = method is OpenGenericSharedMethodAnalysisContext
                && MetadataValueProof.IsValidClassTokenInMethod(original.DeclaringType, method)
                && original.MethodGenericParameters.All(p => MetadataValueProof.IsValidClassTokenInMethod(p, method));
            if (original.IsPartialInstantiation && !isOpenInShared)
                continue;
            var isValInst = !original.IsStatic && original.DeclaringType is { IsValueType: true, IsEnumType: false };
            var hasByRefValParam = original.Parameters.Any(p => p.ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } });
            if (!isValInst && !hasByRefValParam)
                continue;
            // A hidden return buffer consumes a native argument slot before
            // the receiver. Match the actual MethodInfo register, rather
            // than treating the raw slot number as a managed parameter count.
            var convention = method.AppContext.InstructionSet.CallingConventionResolver;
            if (convention == null || !convention.HasRawArgumentLayout(call, method.AppContext)) continue;
            var managedCount = (original.IsStatic ? 0 : 1) + original.Parameters.Count;
            var slots = convention.ResolveForManagedInCaller(original, method);
            if (managedCount >= slots.Length || slots[managedCount] is not Register infoRegister
                || infoRegister.Name != regNames[i]) continue;
            var objType = method.AppContext.SystemTypes.SystemObjectType;
            var tArgs = isOpenInShared
                ? original.TypeGenericParameters.Select(t => TypeSizes.SubstituteOpenParamsWithObject(t, objType)).ToArray()
                : original.TypeGenericParameters.ToArray();
            var mArgs = isOpenInShared
                ? original.MethodGenericParameters.Select(t => TypeSizes.SubstituteOpenParamsWithObject(t, objType)).ToArray()
                : original.MethodGenericParameters.ToArray();
            var resolved = RuntimeGenericMethodResolution.Resolve(original.BaseMethodContext,
                tArgs, mArgs,
                allowValueTypeReceiver: isValInst);
            if (resolved != null && resolved.UnderlyingPointer == address)
                return original;
            if (method.AppContext.MethodsByAddress.TryGetValue(address, out var atAddr) && atAddr.Count > 0
                && atAddr.All(c => c is ConcreteGenericMethodAnalysisContext cc && ReferenceEquals(cc.BaseMethodContext, original.BaseMethodContext)))
                return original;
        }
        return null;
    }

    internal static Dictionary<Instruction, Dictionary<int, ConcreteGenericMethodAnalysisContext>> MethodInfoStates(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var outputs = cfg.Blocks.ToDictionary(b => b, _ => new Dictionary<int, object>());
        var queue = new Queue<Block>(cfg.Blocks);
        var queued = new HashSet<Block>(cfg.Blocks);
        var visits = 0;
        while (queue.Count != 0)
        {
            if (++visits > 50000) break;
            var block = queue.Dequeue(); queued.Remove(block);
            var state = EntryState(cfg, block, outputs, method);
            foreach (var ins in block.Instructions)
                Step(method, ins, state);
            if (state.Count == outputs[block].Count && state.All(p => outputs[block].TryGetValue(p.Key, out var v) && SameStateVal(v, p.Value)))
                continue;
            outputs[block] = state;
            foreach (var succ in block.Successors) if (queued.Add(succ)) queue.Enqueue(succ);
        }
        var states = new Dictionary<Instruction, Dictionary<int, ConcreteGenericMethodAnalysisContext>>();
        foreach (var block in cfg.Blocks)
        {
            var state = EntryState(cfg, block, outputs, method);
            foreach (var ins in block.Instructions)
            {
                if (ins.IsCall)
                {
                    var callMethods = new Dictionary<int, ConcreteGenericMethodAnalysisContext>();
                    foreach (var kv in state)
                        if (kv.Value is ConcreteGenericMethodAnalysisContext cgm) callMethods[kv.Key] = cgm;
                    states[ins] = callMethods;
                }
                Step(method, ins, state);
            }
        }
        return states;

        static bool SameStateVal(object a, object b) => ReferenceEquals(a, b)
            || a is MethodRgctxBox ma && b is MethodRgctxBox mb && ReferenceEquals(ma.Owner, mb.Owner);

        static Dictionary<int, object> EntryState(ISILControlFlowGraph g, Block b,
            Dictionary<Block, Dictionary<int, object>> outs, MethodAnalysisContext curMethod)
        {
            if (b == g.EntryBlock || b.Predecessors.Count == 0)
            {
                var seed = new Dictionary<int, object>();
                if (b == g.EntryBlock && curMethod is OpenGenericSharedMethodAnalysisContext
                    && curMethod.AppContext.InstructionSet.CallingConventionResolver is { } conv
                    && conv.ResolveForManagedAtEntry(curMethod).LastOrDefault() is Register miReg)
                {
                    seed[miReg.Number] = curMethod;
                }
                return seed;
            }
            var first = outs[b.Predecessors[0]];
            if (first.Count == 0) return new Dictionary<int, object>();
            var s = new Dictionary<int, object>(first);
            for (var p = 1; p < b.Predecessors.Count && s.Count > 0; p++)
            {
                var po = outs[b.Predecessors[p]];
                foreach (var pair in s.ToArray())
                    if (!po.TryGetValue(pair.Key, out var val) || !SameStateVal(val, pair.Value))
                        s.Remove(pair.Key);
            }
            return s;
        }

        static void Step(MethodAnalysisContext m, Instruction ins, Dictionary<int, object> state)
        {
            const int stackKeyBias = 0x40000000;
            if (ins is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 64 } dstSlot, Register spillSrc] })
            {
                var sk = stackKeyBias + dstSlot.Offset;
                if (state.TryGetValue(spillSrc.Number, out var sv)) state[sk] = sv;
                else state.Remove(sk);
                return;
            }
            object? resolved = null;
            if (ins is { OpCode: OpCode.Move, Operands: [Register, var src] })
            {
                if (src is Register srcReg && state.TryGetValue(srcReg.Number, out var copied))
                    resolved = copied;
                else if (src is StackOffset { WidthBits: 64 } srcSlot && state.TryGetValue(stackKeyBias + srcSlot.Offset, out var reloaded))
                    resolved = reloaded;
                else if (src is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem)
                {
                    var usage = m.AppContext.LibCpp2IlContext.GetMethodGlobalByAddress(unchecked((ulong)mem.Addend));
                    if (usage is { IsValid: true } && m.AppContext.ResolveContextForMethod(usage) is ConcreteGenericMethodAnalysisContext cgm)
                        resolved = cgm;
                }
                else if (src is MemoryOperand { Base: Register baseReg, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } regMem
                    && state.TryGetValue(baseReg.Number, out var baseVal))
                {
                    var ptrSize = m.AppContext.Binary.PointerSizeBytes;
                    var methodRgctxOffset = ptrSize == 8 ? 0x38L : 0x1CL;
                    if (baseVal is MethodAnalysisContext ownerMethod && regMem.Addend == methodRgctxOffset)
                        resolved = new MethodRgctxBox(ownerMethod);
                    else if (baseVal is MethodRgctxBox rgctxBox && regMem.Addend >= 0 && regMem.Addend % ptrSize == 0)
                    {
                        var slot = (int)(regMem.Addend / ptrSize);
                        if (RgctxResolver.ResolveMethodEntry(rgctxBox.Owner, slot) is RuntimeMethodInfoAnalysisContext { RepresentedMethod: ConcreteGenericMethodAnalysisContext entryMethod })
                            resolved = entryMethod;
                    }
                }
            }
            if (ins.Destination is Register dst)
            {
                state.Remove(dst.Number);
                if (resolved != null) state[dst.Number] = resolved;
            }
            if (ins.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
                foreach (var name in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                    state.Remove(new Register(null, name).Number);
        }
    }

    private sealed class MethodRgctxBox(MethodAnalysisContext owner)
    {
        internal readonly MethodAnalysisContext Owner = owner;
    }

    private static List<Region> FilterValidRegions(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        Dictionary<Instruction, Dictionary<int, int>> states,
        Dictionary<Instruction, MethodAnalysisContext> rawTargetMap,
        Dictionary<Instruction, TypeAnalysisContext> boxCallMap,
        List<Region> regions)
    {
        var conflictBlocks = regions.ToDictionary(r => r, _ => new HashSet<Graphs.Block>());
        var seedBlocks = regions.ToDictionary(r => r, _ => new HashSet<Graphs.Block>());
        var touchingBlocks = regions.ToDictionary(r => r, _ => new HashSet<Graphs.Block>());

        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
        {
            if (boxCallMap.TryGetValue(instruction, out var boxedType))
            {
                var passedAddr = NativeStackReturnBuffers.Address(instruction.Operands[3], states[instruction]);
                if (passedAddr != null)
                {
                    var pOff = passedAddr.Value;
                    foreach (var region in regions)
                    {
                        if (pOff < region.Start || pOff >= region.End) continue;
                        touchingBlocks[region].Add(block);
                        if (pOff != region.Start || region.Type.FullName != boxedType.FullName)
                            conflictBlocks[region].Add(block);
                        else
                            seedBlocks[region].Add(block);
                    }
                }
                continue;
            }
            if ((instruction.IsCall || instruction.OpCode == OpCode.IndirectCall) && instruction.Operands.Count > 0)
            {
                var callee = instruction.Operands[0] as MethodAnalysisContext;
                if (callee == null && rawTargetMap.TryGetValue(instruction, out var rawCallee))
                    callee = rawCallee;
                if (callee == null && instruction.Operands[0] is Immediate addr
                    && method.AppContext.MethodsByAddress.TryGetValue(addr.UnsignedValue, out var cands) && cands.Count == 1)
                    callee = cands[0];
                if (callee != null && (instruction.NativeArgumentRegisters == null || rawTargetMap.ContainsKey(instruction)))
                {
                    foreach (var (opIdx, argumentType, isReceiver) in ManagedArguments(method, instruction, callee))
                    {
                        var passedAddr = NativeStackReturnBuffers.Address(instruction.Operands[opIdx], states[instruction]);
                        if (passedAddr == null) continue;
                        var pOff = passedAddr.Value;
                        foreach (var region in regions)
                        {
                            if (pOff < region.Start || pOff >= region.End) continue;
                            touchingBlocks[region].Add(block);
                            var expected = argumentType is ByRefTypeAnalysisContext br ? br.ElementType : argumentType;
                            if (pOff != region.Start)
                            {
                                var rel = pOff - region.Start;
                                if (expected == null || !HasExactNestedFieldAtOffset(region.Type, rel, expected, 0))
                                    conflictBlocks[region].Add(block);
                                continue;
                            }
                            if (expected == null || expected.FullName != region.Type.FullName)
                                conflictBlocks[region].Add(block);
                            else
                                seedBlocks[region].Add(block);
                        }
                    }
                }
            }

            for (var opIdx = 0; opIdx < instruction.Operands.Count; opIdx++)
            {
                var operand = instruction.Operands[opIdx];
                var addressed = operand as AddressOf;
                var slot = (addressed?.Target ?? operand) as StackOffset?;
                if (slot is { } stack)
                {
                    if (addressed != null)
                    {
                        var insIdx = block.Instructions.IndexOf(instruction);
                        var isCardTable = IsCardTableOnlyAddress(block, insIdx, instruction, opIdx);
                        foreach (var region in regions)
                        {
                            if (stack.Offset >= region.Start && stack.Offset < region.End)
                            {
                                touchingBlocks[region].Add(block);
                                if (stack.Offset > region.Start && !isCardTable
                                    && FindExactFieldAtOffset(region.Type, stack.Offset - region.Start) == null)
                                    conflictBlocks[region].Add(block);
                            }
                        }
                        continue;
                    }
                    var widthBytes = stack.WidthBits / 8;
                    var endOff = (long)stack.Offset + System.Math.Max(1, widthBytes);
                    foreach (var region in regions)
                    {
                        if (stack.Offset >= region.End || endOff <= region.Start) continue;
                        touchingBlocks[region].Add(block);
                        if (stack.Offset < region.Start || widthBytes <= 0
                            || stack.WidthBits is not (8 or 16 or 32 or 64 or 128)
                            || (long)stack.Offset + widthBytes > region.End
                            || stack.RequiredAlignment != 0
                                && !(stack.WidthBits == 128 && stack.RequiredAlignment == 16 && ((long)stack.Offset + 8) % 16 == 0))
                            conflictBlocks[region].Add(block);
                    }
                }
                else if (operand is MemoryOperand { Base: Register baseReg } mem
                    && states[instruction].TryGetValue(baseReg.Number, out var baseOff))
                {
                    if (mem.Index != null || mem.Scale != 0)
                    {
                        foreach (var region in regions)
                            if (baseOff >= region.Start && baseOff < region.End)
                            {
                                touchingBlocks[region].Add(block);
                                conflictBlocks[region].Add(block);
                            }
                        continue;
                    }
                    var abs = (long)baseOff + mem.Addend;
                    var widthBytes = mem.WidthBits / 8;
                    var endOff = abs + System.Math.Max(1, widthBytes);
                    foreach (var region in regions)
                    {
                        if (abs >= region.End || endOff <= region.Start) continue;
                        touchingBlocks[region].Add(block);
                        if (abs < region.Start || widthBytes <= 0
                            || mem.WidthBits is not (8 or 16 or 32 or 64 or 128)
                            || abs + widthBytes > region.End
                            || mem.RequiredAlignment != 0
                                && !(mem.WidthBits == 128 && mem.RequiredAlignment == 16 && (abs + 8) % 16 == 0))
                            conflictBlocks[region].Add(block);
                    }
                }
            }
        }

        var result = new List<Region>();
        var unresolvedOverlaps = new HashSet<Region>();
        for (var i = 0; i < regions.Count; i++)
        for (var j = i + 1; j < regions.Count; j++)
        {
            if (regions[i].Start < regions[j].End && regions[j].Start < regions[i].End)
            {
                unresolvedOverlaps.Add(regions[i]);
                unresolvedOverlaps.Add(regions[j]);
            }
        }

        // Non-overlapping regions go through the standard validation + CFG-component scoping.
        foreach (var region in regions)
        {
            if (unresolvedOverlaps.Contains(region)) continue;
            if (conflictBlocks[region].Count == 0)
            {
                result.Add(region);
                continue;
            }
            var seeds = seedBlocks[region];
            var touching = touchingBlocks[region];
            if (seeds.Count == 0 || touching.Count > 128) continue;

            var comp = ComputeReachabilityComponent(touching, seeds);
            if (!comp.Overlaps(conflictBlocks[region]))
            {
                region.AllowedBlocks = comp;
                result.Add(region);
            }
        }

        // Overlapping candidate clusters (MSVC stack coloring of two distinct byref struct lifetimes in the same slot):
        // resolve each cluster by either mutually-unreachable CFG components or acyclic kill-separated sequential lifetimes.
        var processedClusters = new HashSet<Region>();
        foreach (var anchor in regions)
        {
            if (!unresolvedOverlaps.Contains(anchor) || !processedClusters.Add(anchor)) continue;
            var cluster = new List<Region> { anchor };
            var cq = new Queue<Region>();
            cq.Enqueue(anchor);
            while (cq.Count > 0)
            {
                var cur = cq.Dequeue();
                foreach (var other in unresolvedOverlaps)
                {
                    if (cur.Start < other.End && other.Start < cur.End && processedClusters.Add(other))
                    {
                        cluster.Add(other);
                        cq.Enqueue(other);
                    }
                }
            }
            TryResolveOverlappingCluster(cluster, graph, states, seedBlocks, touchingBlocks, conflictBlocks, result);
        }

        return result;

        static void TryResolveOverlappingCluster(
            List<Region> cluster,
            ISILControlFlowGraph cfg,
            Dictionary<Instruction, Dictionary<int, int>> addrStates,
            Dictionary<Region, HashSet<Graphs.Block>> seedsMap,
            Dictionary<Region, HashSet<Graphs.Block>> touchMap,
            Dictionary<Region, HashSet<Graphs.Block>> conflictMap,
            List<Region> output)
        {
            // Support clean 2-way (or k-way) disjoint-block partition where every lifetime starts with a proven
            // full-region overwrite (kill) before any read/byref-use, OR mutually-unreachable CFG components.
            var allTouching = new HashSet<Graphs.Block>();
            foreach (var r in cluster)
            {
                if (seedsMap[r].Count == 0 || touchMap[r].Count > 128) return;
                allTouching.UnionWith(touchMap[r]);
            }

            // First try pure CFG-component scoping (mutually unreachable lifetimes).
            var compValid = true;
            var comps = new Dictionary<Region, HashSet<Graphs.Block>>();
            foreach (var r in cluster)
            {
                var comp = ComputeReachabilityComponent(touchMap[r], seedsMap[r]);
                if (comp.Overlaps(conflictMap[r])) { compValid = false; break; }
                comps[r] = comp;
            }
            if (compValid)
            {
                var disjoint = true;
                for (var i = 0; i < cluster.Count && disjoint; i++)
                for (var j = i + 1; j < cluster.Count; j++)
                    if (comps[cluster[i]].Overlaps(comps[cluster[j]])) { disjoint = false; break; }
                if (disjoint)
                {
                    foreach (var r in cluster) { r.AllowedBlocks = comps[r]; output.Add(r); }
                    return;
                }
            }

            // Second: kill-separated sequential lifetimes (strictly for 2 overlapping regions A -> B with acyclic
            // ordering and a full-region overwrite of B on every entry into B's partition).
            if (cluster.Count != 2) return;
            var r0 = cluster[0];
            var r1 = cluster[1];
            // A block that is a seed for BOTH regions mixes lifetimes within one block — reject.
            if (seedsMap[r0].Overlaps(seedsMap[r1])) return;

            // Identify blocks that perform a full-region overwrite (kill) of a region BEFORE any read or AddressOf of it.
            var killBlocks0 = new HashSet<Graphs.Block>(allTouching.Where(b => BlockStartsWithFullKill(b, r0, addrStates)));
            var killBlocks1 = new HashSet<Graphs.Block>(allTouching.Where(b => BlockStartsWithFullKill(b, r1, addrStates)));

            // Try both orderings (first -> second): first = A, second = B where B is killed before use.
            if (TryPartitionSequential(r0, r1, killBlocks1) || TryPartitionSequential(r1, r0, killBlocks0))
                return;

            bool TryPartitionSequential(Region first, Region second, HashSet<Graphs.Block> secondKills)
            {
                if (secondKills.Count == 0) return false;
                // Walk forward from `secondKills` to find all blocks reachable from `second`'s kill(s):
                // that forms `second`'s candidate zone `zoneB`.
                var zoneB = new HashSet<Graphs.Block>();
                var q = new Queue<Graphs.Block>();
                foreach (var kb in secondKills)
                    if (zoneB.Add(kb)) q.Enqueue(kb);
                while (q.Count > 0)
                {
                    var cur = q.Dequeue();
                    foreach (var s in cur.Successors)
                        if (zoneB.Add(s)) q.Enqueue(s);
                }

                // Every seed of `second` must lie inside `zoneB`, and NO seed of `first` may lie inside `zoneB`
                // (proving `second` never reaches back to `first` — strictly acyclic A -> B!).
                if (!seedsMap[second].IsSubsetOf(zoneB)) return false;
                if (seedsMap[first].Overlaps(zoneB)) return false;

                // Every path from the CFG entry to any seed of `second` MUST pass through a block in `secondKills`
                // (proving no live byte from `first` can leak into `second` without full-region overwrite!).
                var reachableWithoutKill = new HashSet<Graphs.Block>();
                var eq = new Queue<Graphs.Block>();
                if (!secondKills.Contains(cfg.EntryBlock) && reachableWithoutKill.Add(cfg.EntryBlock))
                    eq.Enqueue(cfg.EntryBlock);
                while (eq.Count > 0)
                {
                    var cur = eq.Dequeue();
                    foreach (var s in cur.Successors)
                        if (!secondKills.Contains(s) && reachableWithoutKill.Add(s))
                            eq.Enqueue(s);
                }
                if (seedsMap[second].Overlaps(reachableWithoutKill)) return false;

                var allowedB = new HashSet<Graphs.Block>(touchMap[second].Where(b => zoneB.Contains(b)));
                var allowedA = new HashSet<Graphs.Block>(touchMap[first].Where(b => !zoneB.Contains(b)));
                if (allowedA.Count == 0 || allowedB.Count == 0) return false;
                if (allowedA.Overlaps(conflictMap[first]) || allowedB.Overlaps(conflictMap[second])) return false;

                first.AllowedBlocks = allowedA;
                second.AllowedBlocks = allowedB;
                output.Add(first);
                output.Add(second);
                return true;
            }
        }

        static bool BlockStartsWithFullKill(Graphs.Block blk, Region reg, Dictionary<Instruction, Dictionary<int, int>> addrStates)
        {
            var killed = new bool[reg.Size];
            foreach (var ins in blk.Instructions)
            {
                if (ins.OpCode == OpCode.Nop) continue;
                // Check if `ins` reads or takes the address of any byte inside [reg.Start..reg.End) BEFORE it is killed.
                for (var oi = 0; oi < ins.Operands.Count; oi++)
                {
                    if (oi == 0 && ins.OpCode == OpCode.Move && ins.Operands[0] is StackOffset or MemoryOperand)
                        continue;
                    var op = ins.Operands[oi];
                    var addr = op as AddressOf;
                    var slot = (addr?.Target ?? op) as StackOffset?;
                    if (slot is { } s)
                    {
                        var w = addr != null ? 1 : System.Math.Max(1, s.WidthBits / 8);
                        if (s.Offset < reg.End && (long)s.Offset + w > reg.Start)
                            return false;
                    }
                    else if (op is MemoryOperand { Base: Register br } m && addrStates[ins].TryGetValue(br.Number, out var bo))
                    {
                        var abs = (long)bo + m.Addend;
                        var w = System.Math.Max(1, m.WidthBits / 8);
                        if (abs < reg.End && abs + w > reg.Start)
                            return false;
                    }
                }
                if (ins.IsCall || ins.OpCode is OpCode.IndirectCall)
                    return false;
                if (ins is { OpCode: OpCode.Move, Operands: [StackOffset dst, _] })
                {
                    var w = dst.WidthBits / 8;
                    if (w > 0 && dst.Offset >= reg.Start && (long)dst.Offset + w <= reg.End)
                    {
                        for (var b = dst.Offset - reg.Start; b < dst.Offset - reg.Start + w; b++)
                            killed[b] = true;
                        if (killed.All(x => x)) return true;
                    }
                    else if (dst.Offset < reg.End && (long)dst.Offset + System.Math.Max(1, w) > reg.Start)
                    {
                        return false;
                    }
                }
            }
            return false;
        }

        static HashSet<Graphs.Block> ComputeReachabilityComponent(HashSet<Graphs.Block> touching, HashSet<Graphs.Block> seeds)
        {
            // Precompute forward reachability from every block in `touching` to other blocks in `touching`.
            var touchList = touching.ToList();
            var adj = touching.ToDictionary(b => b, _ => new HashSet<Graphs.Block>());
            foreach (var src in touchList)
            {
                var visited = new HashSet<Graphs.Block>();
                var q = new Queue<Graphs.Block>();
                foreach (var s in src.Successors)
                    if (visited.Add(s)) q.Enqueue(s);
                while (q.Count > 0)
                {
                    var cur = q.Dequeue();
                    if (touching.Contains(cur))
                    {
                        adj[src].Add(cur);
                        adj[cur].Add(src);
                    }
                    foreach (var s in cur.Successors)
                        if (visited.Add(s)) q.Enqueue(s);
                }
            }
            var comp = new HashSet<Graphs.Block>(seeds);
            var bfs = new Queue<Graphs.Block>(seeds);
            while (bfs.Count > 0)
            {
                var cur = bfs.Dequeue();
                foreach (var nb in adj[cur])
                    if (comp.Add(nb)) bfs.Enqueue(nb);
            }
            return comp;
        }

        static FieldAnalysisContext? FindExactFieldAtOffset(TypeAnalysisContext owner, long relOffset)
        {
            if (relOffset < 0) return null;
            if (owner is GenericInstanceTypeAnalysisContext git)
                return MetadataValueProof.IsClosedClassToken(git) ? GenericInstanceFieldLayout.FindFieldAtOffset(git, relOffset) : null;
            return owner.Fields.FirstOrDefault(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == relOffset);
        }

        static bool IsCardTableOnlyAddress(Block blk, int insIdx, Instruction ins, int opIdx)
        {
            if (opIdx != 1 || insIdx < 0 || ins is not { OpCode: OpCode.Move, Operands: [Register addrReg, AddressOf { Target: StackOffset }] })
                return false;
            for (var k = insIdx + 1; k < blk.Instructions.Count; k++)
            {
                var next = blk.Instructions[k];
                if (next.OpCode == OpCode.Nop) continue;
                if (next is { OpCode: OpCode.IntegerExtract, Operands: [Register extDst, Register extSrc, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }
                    && extSrc.Number == addrReg.Number)
                {
                    addrReg = extDst;
                    continue;
                }
                if (next is { OpCode: OpCode.ShiftRightUnsigned, Operands: [Register, Register shrSrc, Immediate { Value: 12 }] }
                    && shrSrc.Number == addrReg.Number)
                    return true;
                return false;
            }
            return false;
        }
    }

    private static bool HasExactNestedFieldAtOffset(TypeAnalysisContext owner, long relOffset, TypeAnalysisContext expectedType, int depth)
    {
        if (relOffset < 0 || depth > 8) return false;
        if (relOffset == 0 && NativeMethodInfoDispatchRecovery.SameType(owner, expectedType)) return true;
        var ptrSize = owner.AppContext.Binary.PointerSizeBytes;
        if (owner is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)) return false;
            var ownerSz = TypeSizes.UnboxedSize(git, ptrSize);
            if (ownerSz <= 0 || !GenericInstanceFieldLayout.TryCollectFieldsInRange(git, relOffset, relOffset + 1, out var hits))
                return false;
            foreach (var (f, fOff, fSz) in hits)
            {
                if (fOff == relOffset && NativeMethodInfoDispatchRecovery.SameType(f.FieldType, expectedType))
                    return true;
                if (f.FieldType.IsValueType && !f.FieldType.IsEnumType && fOff <= relOffset && relOffset < fOff + fSz
                    && HasExactNestedFieldAtOffset(f.FieldType, relOffset - fOff, expectedType, depth + 1))
                    return true;
            }
            return false;
        }
        foreach (var f in owner.Fields)
        {
            if (f.IsStatic || (f.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || f.Offset < 0) continue;
            if (f.Offset == relOffset && NativeMethodInfoDispatchRecovery.SameType(f.FieldType, expectedType))
                return true;
            if (f.FieldType.IsValueType && !f.FieldType.IsEnumType && f.Offset <= relOffset)
            {
                var fSz = TypeSizes.UnboxedSize(f.FieldType, ptrSize);
                if (fSz > 0 && relOffset < f.Offset + fSz
                    && HasExactNestedFieldAtOffset(f.FieldType, relOffset - f.Offset, expectedType, depth + 1))
                    return true;
            }
        }
        return false;
    }
}
