using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A native structure result is written into existing storage, rather than
// replacing an independent scalar stack slot. Bind it before SSA splits slots.
internal static class NativeStackReturnBuffers
{
    internal const string TypesKey = "NativeStackReturnBufferTypes";
    private const string ProducersKey = "NativeStackReturnBufferProducers";
    private sealed record Region(int Start, long Size, TypeAnalysisContext Type, Register Storage)
    {
        internal long End => Start + Size;
    }

    internal static void Bind(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        var indirectTargets = convention != null && method.AppContext.Binary is PE { is32Bit: false }
            && graph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall)
            ? NativeStackValueArguments.ResolveIndirectMethodInfoTargets(method, graph)
            : [];
        var indirectBufferCalls = new Dictionary<Instruction, MethodAnalysisContext>();
        if (convention != null)
        {
            foreach (var kv in indirectTargets)
            {
                if (kv.Key.Operands.Count > 2 && convention.ReturnsViaHiddenBufferInCaller(kv.Value, method))
                    indirectBufferCalls[kv.Key] = kv.Value;
            }
        }
        if (!graph.Instructions.Any(instruction => instruction.HasNativeReturnBuffer) && indirectBufferCalls.Count == 0) return;
        var indirectReturnBuffers = indirectBufferCalls.ToDictionary(pair => pair.Key, pair => pair.Key.Operands[2]);
        var states = StackAddresses(graph, method.AppContext.Binary is PE, indirectReturnBuffers);
        var possibleStackPointers = new HashSet<int>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var instruction in graph.Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [Register destination, var source] }
                    && (source is AddressOf { Target: StackOffset } || source is Register copied && possibleStackPointers.Contains(copied.Number)))
                    changed |= possibleStackPointers.Add(destination.Number);
        }
        var regions = new List<Region>();
        var producers = new Dictionary<Instruction, string>(method.GetExtraData<Dictionary<Instruction, string>>(ProducersKey) ?? []);
        foreach (var instruction in graph.Instructions)
        {
            MethodAnalysisContext? indirectTarget = null;
            var isIndirectBuf = !instruction.HasNativeReturnBuffer && indirectBufferCalls.TryGetValue(instruction, out indirectTarget);
            if (!instruction.HasNativeReturnBuffer && !isIndirectBuf) continue;
            var target = isIndirectBuf ? indirectTarget! : instruction.Operands[0] as MethodAnalysisContext;
            if (target == null && instruction.Operands[0] is Immediate address
                && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                && candidates.Count == 1) target = candidates[0];
            if (target == null) continue; // later resolution must retain the address
            var bufOperand = isIndirectBuf ? instruction.Operands[2] : instruction.NativeReturnBuffer!;
            var offset = Address(bufOperand, states[instruction]);
            if (offset == null)
            {
                if (!isIndirectBuf && bufOperand is Register pointer && possibleStackPointers.Contains(pointer.Number))
                    throw new DecompilerException("Cannot bind a path-dependent native stack return-buffer address");
                continue; // caller-owned argument/field/pointer, not private stack
            }
            var size = TypeSizes.UnboxedSizeInCaller(target.ReturnType, method.AppContext.Binary.PointerSizeBytes, method);
            if (size <= 0 || offset.Value >= 0 || (long)offset.Value + size > 0)
            {
                if (isIndirectBuf) continue;
                throw new DecompilerException("Cannot prove a private native stack return-buffer region");
            }
            var existing = regions.FirstOrDefault(region => region.Start < (long)offset.Value + size && offset.Value < region.End);
            if (existing != null && (existing.Start != offset.Value || existing.Size != size
                || !NativeMethodInfoDispatchRecovery.SameType(existing.Type, target.ReturnType)))
            {
                if (isIndirectBuf) continue;
                throw new DecompilerException("Cannot recover overlapping native stack return buffers with different layouts");
            }
            if (existing == null)
                regions.Add(new Region(offset.Value, size, target.ReturnType,
                    new Register(null, "native_stack_buffer_" + (-offset.Value).ToString("X")) { IsStorage = true }));
            producers[instruction] = (existing ?? regions.Last()).Storage.Name;
            if (isIndirectBuf)
                instruction.SetOperand(2, new AddressOf(new StackOffset(offset.Value)));
            else
                instruction.SetOperand(instruction.Operands.Count - 1, new AddressOf(new StackOffset(offset.Value)));
        }

        if (regions.Count == 0) return;
        method.PutExtraData(ProducersKey, producers);
        var storageTypes = new Dictionary<string, TypeAnalysisContext>(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(TypesKey) ?? []);
        foreach (var region in regions) storageTypes[region.Storage.Name] = region.Type;
        method.PutExtraData(TypesKey, storageTypes);

        foreach (var block in graph.Blocks)
        for (var insIdx = 0; insIdx < block.Instructions.Count; insIdx++)
        {
            var instruction = block.Instructions[insIdx];
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                var addressed = operand as AddressOf;
                var slot = (addressed?.Target ?? operand) as StackOffset?;
                if (slot is { } stack)
                {
                    var region = regions.FirstOrDefault(candidate => stack.Offset >= candidate.Start && stack.Offset < candidate.End);
                    if (region == null)
                    {
                        if (regions.Any(candidate => stack.WidthBits > 0 && stack.Offset < candidate.End
                            && (long)stack.Offset + stack.WidthBits / 8 > candidate.Start))
                            throw new DecompilerException("Native stack access crosses a return-buffer boundary");
                        continue;
                    }
                    if (addressed != null)
                    {
                        if (stack.Offset != region.Start)
                            throw new DecompilerException("Cannot recover an interior native stack return-buffer address");
                        instruction.SetOperand(index, new AddressOf(region.Storage));
                    }
                    else
                    {
                        // MSVC stack coloring frequently reuses a dead return-buffer slot after its last read for
                        // dead EH bookkeeping (e.g. `__last_unhandled_exception = 0` or saved locals only read in
                        // unreachable catch funclets). Leave provably dead post-lifetime stores unbound so they
                        // become dead stack locals instead of corrupting the return-buffer struct layout.
                        if (index == 0 && instruction.OpCode == OpCode.Move
                            && IsDeadAfterStore(block, insIdx, region, states))
                            continue;
                        if (stack.WidthBits <= 0 || (long)stack.Offset + stack.WidthBits / 8 > region.End)
                            throw new DecompilerException("Cannot prove the width of a native stack return-buffer access");
                        var clearedAlign = stack.RequiredAlignment != 0 && method.AppContext.Binary is PE { is32Bit: false }
                            && stack.WidthBits == 128 && stack.RequiredAlignment == 16 && ((long)stack.Offset + 8) % 16 == 0
                            ? 0 : stack.RequiredAlignment;
                        instruction.SetOperand(index, new MemoryOperand(region.Storage, addend: stack.Offset - region.Start)
                        {
                            WidthBits = stack.WidthBits, RequiredAlignment = clearedAlign,
                            IsFloatingPoint = stack.IsFloatingPoint, SignExtend = stack.SignExtend, ClearUpper32 = stack.ClearUpper32,
                        });
                    }
                }
                else if (operand is MemoryOperand { Base: Register baseRegister, Index: null, Scale: 0 } memory
                    && states[instruction].TryGetValue(baseRegister.Number, out var baseOffset))
                {
                    var offset = (long)baseOffset + memory.Addend;
                    var region = regions.FirstOrDefault(candidate => offset >= candidate.Start && offset < candidate.End);
                    if (region == null) continue;
                    if (memory.WidthBits <= 0 || offset + memory.WidthBits / 8 > region.End)
                        throw new DecompilerException("Cannot prove an aliased native stack return-buffer access");
                    if (memory.RequiredAlignment != 0 && method.AppContext.Binary is PE { is32Bit: false }
                        && memory.WidthBits == 128 && memory.RequiredAlignment == 16 && (offset + 8) % 16 == 0)
                        memory.RequiredAlignment = 0;
                    memory.Base = region.Storage;
                    memory.Addend = offset - region.Start;
                    instruction.SetOperand(index, memory);
                }
            }
        }
        NativeReturnBufferInitialization.Verify(method, storageTypes, indirectBufferCalls);
        BindLocalStructCopies(method, graph, storageTypes);
        BindDisjointStructSpills(method, graph, storageTypes);
    }

    internal static bool IsUnescapedPrivateBuffer(MethodAnalysisContext method, LocalVariable storage)
    {
        if (!storage.Register.IsStorage || storage.ParameterIndex != null || storage.Type is not { IsValueType: true } type
            || !storage.Register.Name.StartsWith("native_stack_buffer_", System.StringComparison.Ordinal)
            || method.GetExtraData<Dictionary<Instruction, string>>(ProducersKey) is not { } recorded)
            return false;
        var body = method.ControlFlowGraph!.Instructions;
        var producers = new HashSet<Instruction>(recorded.Where(pair => pair.Value == storage.Register.Name && body.Contains(pair.Key))
            .Select(pair => pair.Key));
        if (producers.Count == 0) return false;
        foreach (var producer in producers)
        {
            var index = producer.HasNativeReturnBuffer ? producer.Operands.Count - 1
                : producer.OpCode == OpCode.IndirectCall && producer.Operands.Count > 2 ? 2 : -1;
            if (index < 0 || producer.Operands[index] is not AddressOf { Target: LocalVariable buffer }
                || !ReferenceEquals(buffer, storage))
                return false;
            if (producer.Destination is not LocalVariable alias) return false;
            if (producer.IsCall && producer.Operands[0] is MethodAnalysisContext target
                && !NativeMethodInfoDispatchRecovery.SameType(type, target.ReturnType)) return false;
            if (body.Any(instruction => instruction != producer && DeadCodeEliminator.UsedLocals(instruction).Contains(alias))) return false;
        }
        // All surviving address uses must be the recorded output arguments.
        // A copied pointer, field address or call argument would require alias
        // liveness; never delete storage writes while one can observe them.
        foreach (var instruction in body)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (!Instruction.EnumerateOperandLocals(operand).Contains(storage)) continue;
            if (operand is AddressOf { Target: LocalVariable address } && ReferenceEquals(address, storage)
                && producers.Contains(instruction) && index == (instruction.HasNativeReturnBuffer ? instruction.Operands.Count - 1 : 2)) continue;
            if (operand is MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0, RequiredAlignment: 0,
                    WidthBits: 8 or 16 or 32 or 64 or 128 } && ReferenceEquals(receiver, storage)) continue;
            if (operand is FieldReference { Local: var owner, Field.IsStatic: false } && ReferenceEquals(owner, storage)) continue;
            if (ReferenceEquals(operand, storage) && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] }
                && destination.Type is { IsValueType: true } destinationType && source.Type is { IsValueType: true } sourceType
                && NativeMethodInfoDispatchRecovery.SameType(destinationType, type) && NativeMethodInfoDispatchRecovery.SameType(sourceType, type)) continue;
            return false;
        }
        return true;
    }

    // A bound native result has already become a complete managed value. A
    // spare ABI register can leave an in-bounds read of its private buffer
    // behind even after the register's last guessed call argument is trimmed.
    // Keep the producer and the value copy; remove only the unobserved read.
    internal static bool RemoveUnobservedReads(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not PE { is32Bit: false }
            || method.GetExtraData<Dictionary<Instruction, string>>(ProducersKey) is not { } recorded) return false;
        var body = graph.Instructions;
        var candidates = body.Where(instruction => instruction is { OpCode: OpCode.Move, Operands: [LocalVariable,
            MemoryOperand { Base: LocalVariable buffer, Index: null, Scale: 0, RequiredAlignment: 0,
                WidthBits: 8 or 16 or 32 or 64 or 128, IsFloatingPoint: false, IsLocalStorage: false,
                IsWholeValue: false, ValueViewType: null }] } && buffer.Register.IsStorage).ToArray();
        if (candidates.Length == 0) return false;
        var homes = graph.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var dominators = new DominatorInfo(graph);
        bool Before(Instruction first, Instruction second) => homes[first] == homes[second]
            ? homes[first].Instructions.IndexOf(first) < homes[second].Instructions.IndexOf(second)
            : dominators.Dominates(homes[first], homes[second]);
        var changed = false;
        foreach (var instruction in candidates)
        {
            var result = (LocalVariable)instruction.Operands[0];
            var memory = (MemoryOperand)instruction.Operands[1];
            var buffer = (LocalVariable)memory.Base!;
            if (result.ParameterIndex != null || result.Register.IsStorage || instruction.IsNonReturning
                || instruction.NativeValueProducer != null || instruction.ImplicitDefinition != null
                || body.Count(other => ReferenceEquals(other.Destination, result)) != 1
                || body.Any(other => !ReferenceEquals(other, instruction) && DeadCodeEliminator.UsedLocals(other).Contains(result))
                || !IsUnescapedPrivateBuffer(method, buffer)) continue;
            var size = TypeSizes.UnboxedSizeInCaller(buffer.Type!, method.AppContext.Binary.PointerSizeBytes, method);
            if (size is <= 0 or > 4096 || memory.Addend < 0 || memory.Addend > size - memory.WidthBits / 8) continue;
            var producers = recorded.Where(pair => pair.Value == buffer.Register.Name && body.Contains(pair.Key))
                .Select(pair => pair.Key).ToArray();
            if (producers.Length != 1 || !Before(producers[0], instruction)
                || !body.Any(copy => copy is { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] }
                    && ReferenceEquals(source, buffer) && !ReferenceEquals(destination, buffer)
                    && destination.Register.IsStorage && destination.ParameterIndex == null && destination.Type != null
                    && NativeMethodInfoDispatchRecovery.SameType(destination.Type, buffer.Type!) && Before(producers[0], copy))) continue;
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
            changed = true;
        }
        return changed;
    }

    // Returns true iff NO forward CFG path after `(startBlock, storeIdx)` ever reads, dereferences,
    // or takes the address of any byte overlapping `[region.Start..region.End)`.
    private static bool IsDeadAfterStore(Block startBlock, int storeIdx, Region region, Dictionary<Instruction, Dictionary<int, int>> states)
    {
        if (BlockReadsOrAddressesRegion(startBlock, storeIdx + 1, region, states))
            return false;
        var visited = new HashSet<Block>();
        var queue = new Queue<Block>();
        foreach (var succ in startBlock.Successors)
            if (visited.Add(succ)) queue.Enqueue(succ);
        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            if (BlockReadsOrAddressesRegion(cur, 0, region, states))
                return false;
            foreach (var succ in cur.Successors)
                if (visited.Add(succ)) queue.Enqueue(succ);
        }
        return true;

        static bool BlockReadsOrAddressesRegion(Block blk, int fromIdx, Region reg, Dictionary<Instruction, Dictionary<int, int>> st)
        {
            for (var k = fromIdx; k < blk.Instructions.Count; k++)
            {
                var ins = blk.Instructions[k];
                if (ins.OpCode == OpCode.Nop) continue;
                var state = st[ins];
                for (var oi = 0; oi < ins.Operands.Count; oi++)
                {
                    var op = ins.Operands[oi];
                    // A pure store to a StackOffset in `[reg.Start..reg.End)` is NOT a read; all other accesses are.
                    if (oi == 0 && ins.OpCode == OpCode.Move && op is StackOffset)
                        continue;
                    if (op is AddressOf { Target: StackOffset addrSlot })
                    {
                        if (addrSlot.Offset >= reg.Start && addrSlot.Offset < reg.End)
                            return true;
                        continue;
                    }
                    if (op is AddressOf { Target: Register addrReg } && addrReg == reg.Storage)
                        return true;
                    if (op is AddressOf { Target: MemoryOperand addressedMemory }) op = addressedMemory;
                    if (op is StackOffset readSlot)
                    {
                        var w = System.Math.Max(1, readSlot.WidthBits / 8);
                        if (readSlot.Offset < reg.End && (long)readSlot.Offset + w > reg.Start)
                            return true;
                        continue;
                    }
                    if (op is MemoryOperand { Base: Register br } mem)
                    {
                        if (br == reg.Storage) return true;
                        if (mem.Index != null) return true;
                        if (state.TryGetValue(br.Number, out var baseOff))
                        {
                            var abs = (long)baseOff + mem.Addend;
                            var w = System.Math.Max(1, mem.WidthBits / 8);
                            if (abs < reg.End && abs + w > reg.Start)
                                return true;
                        }
                        else if (!br.IsStorage)
                        {
                            // The must-alias state does not prove non-aliasing.
                            // A pointer can refer to this buffer on only one
                            // incoming edge and still observe the store.
                            return true;
                        }
                        continue;
                    }
                    // Passing a register that holds an alias into `[reg.Start..reg.End)` to any call/indirect-call counts as a live use.
                    if (op is Register r && (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump))
                    {
                        if (r == reg.Storage) return true;
                        if (state.TryGetValue(r.Number, out var regOff))
                        {
                            if (regOff >= reg.Start && regOff < reg.End) return true;
                        }
                        else if (!r.IsStorage) return true;
                    }
                }
            }
            return false;
        }
    }

    // Recognizes complete piecewise copies of a bound >8B return buffer into another private
    // stack slot (e.g., IFix.Core.Call::Begin returning 40B in [rsp+78h..A0h] copied via
    // movups/movups/movsd into [rsp+50h..78h], even with interleaved reads of already-copied bytes).
    private static void BindLocalStructCopies(MethodAnalysisContext method, ISILControlFlowGraph graph,
        Dictionary<string, TypeAnalysisContext> storageTypes)
    {
        if (storageTypes.Count == 0) return;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        // Gather bound storage registers that represent >8B value types.
        var storageSizes = new Dictionary<string, (TypeAnalysisContext Type, int Size)>();
        foreach (var pair in storageTypes)
        {
            var sz = TypeSizes.UnboxedSizeInCaller(pair.Value, ptrSize, method);
            if (sz is > 8 and <= 4096)
                storageSizes[pair.Key] = (pair.Value, (int)sz);
        }
        if (storageSizes.Count == 0) return;

        var copyRegions = new List<Region>();
        var copyCount = 0;

        foreach (var block in graph.Blocks)
        {
            var body = block.Instructions.ToArray();
            for (var startIdx = 0; startIdx < body.Length; startIdx++)
            {
                // Look for first chunk store: Move StackOffset(destOff, width), reg
                // where reg was loaded from MemoryOperand(srcStorage, addend: 0..size) in the same block!
                if (body[startIdx] is not { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 8 or 16 or 32 or 64 or 128 } firstDest, Register firstSrcReg] })
                    continue;
                var firstLoadIdx = FindChunkLoadInBlock(body, startIdx, firstSrcReg, storageSizes, out var srcStorageOpt, out var srcLoadOffset);
                if (firstLoadIdx < 0 || srcStorageOpt is not { } srcStorage) continue;

                var (type, size) = storageSizes[srcStorage.Name];
                var destBase = firstDest.Offset - srcLoadOffset;
                if (destBase >= 0 || (long)destBase + size > 0) continue;

                // Validate layout (allow references & closed generic/AutoLayout whole-value structs).
                var layoutType = TypeSizes.UnboxedSize(type, ptrSize) == 0 && method is OpenGenericSharedMethodAnalysisContext
                    && MetadataValueProof.IsValidClassTokenInMethod(type, method)
                    ? TypeSizes.SubstituteOpenParamsWithObject(type, method.AppContext.SystemTypes.SystemObjectType) : type;
                if (!NativeStackValueArguments.IsManagedWholeValueLayout(layoutType))
                {
                    try { NativeStackValueArguments.RequireStorageLayout(layoutType, emitted: false, allowReferences: true); }
                    catch (DecompilerException) { continue; }
                }

                // Collect chunk stores covering [destBase .. destBase + size).
                var covered = new bool[size];
                var stores = new List<Instruction>();
                var loads = new List<Instruction>();
                var interleavedReads = new List<(int Idx, StackOffset Slot)>();
                var valid = true;
                var endIdx = startIdx;

                for (var cur = startIdx; cur < body.Length; cur++)
                {
                    var ins = body[cur];
                    if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                    { valid = false; break; }

                    if (ins is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 8 or 16 or 32 or 64 or 128 } destSlot, Register srcReg] }
                        && destSlot.Offset >= destBase && (long)destSlot.Offset + destSlot.WidthBits / 8 <= (long)destBase + size)
                    {
                        var relOff = destSlot.Offset - destBase;
                        var widthBytes = destSlot.WidthBits / 8;
                        var loadIdx = FindChunkLoadInBlock(body, cur, srcReg, storageSizes, out var curSrcOpt, out var curSrcOff);
                        if (loadIdx < 0 || curSrcOpt is not { } curSrc || curSrc.Name != srcStorage.Name || curSrcOff != relOff
                            || body[loadIdx].Operands[1] is not MemoryOperand loadMem || loadMem.WidthBits != destSlot.WidthBits)
                        { valid = false; break; }

                        for (var b = relOff; b < relOff + widthBytes; b++)
                        {
                            if (covered[b]) { valid = false; break; }
                            covered[b] = true;
                        }
                        if (!valid) break;
                        stores.Add(ins);
                        loads.Add(body[loadIdx]);
                        endIdx = cur;
                        if (covered.All(x => x)) break;
                        continue;
                    }

                    // Check intervening instruction: must NOT write srcStorage or destination range,
                    // and any read of destination range must read ONLY already-covered bytes!
                    if (ins.Destination is MemoryOperand { Base: Register wb } && wb.Name == srcStorage.Name)
                    { valid = false; break; }
                    if (ins.Destination is StackOffset ws && ws.Offset < (long)destBase + size && (long)ws.Offset + System.Math.Max(1, ws.WidthBits / 8) > destBase)
                    { valid = false; break; }
                    foreach (var op in ins.Operands)
                    {
                        if (op is AddressOf { Target: StackOffset ao } && ao.Offset >= destBase && ao.Offset < (long)destBase + size)
                        { valid = false; break; }
                        if (op is StackOffset rs && rs.Offset < (long)destBase + size && (long)rs.Offset + System.Math.Max(1, rs.WidthBits / 8) > destBase)
                        {
                            if (rs.Offset < destBase || (long)rs.Offset + rs.WidthBits / 8 > (long)destBase + size)
                            { valid = false; break; }
                            for (var b = rs.Offset - destBase; b < rs.Offset - destBase + rs.WidthBits / 8; b++)
                                if (!covered[b]) { valid = false; break; }
                            if (!valid) break;
                            interleavedReads.Add((cur, rs));
                        }
                    }
                    if (!valid) break;
                }

                if (!valid || !covered.All(x => x)) continue;

                // Ensure no existing copyRegion overlaps with incompatible layout.
                var existing = copyRegions.FirstOrDefault(r => r.Start < (long)destBase + size && destBase < r.End);
                if (existing != null && (existing.Start != destBase || existing.Size != size
                    || !NativeMethodInfoDispatchRecovery.SameType(existing.Type, type)))
                    continue;

                var destStorage = existing?.Storage ?? new Register(null, "native_stack_copy_" + (-destBase).ToString("X") + "_" + ++copyCount) { IsStorage = true };
                if (existing == null)
                {
                    copyRegions.Add(new Region(destBase, size, type, destStorage));
                    storageTypes[destStorage.Name] = type;
                    storageSizes[destStorage.Name] = (type, size);
                }

                // Hoist whole-struct copy `Move destStorage, srcStorage` to startIdx (before any interleaved read),
                // Nop the piecewise stores (and loads whose temp register is provably dead across the CFG).
                var storeSet = new HashSet<Instruction>(stores);
                foreach (var load in loads.Distinct())
                {
                    if (load.Destination is Register loadReg
                        && IsRegisterDeadAfterLoad(method.AppContext, block, System.Array.IndexOf(body, load), loadReg, storeSet))
                    {
                        load.OpCode = OpCode.Nop;
                        load.SetOperands();
                    }
                }
                foreach (var st in stores) { st.OpCode = OpCode.Nop; st.SetOperands(); }
                stores[0].OpCode = OpCode.Move;
                stores[0].SetOperands(destStorage, srcStorage);

                startIdx = endIdx;
            }
        }

        if (copyRegions.Count == 0) return;

        // Rewrite all remaining StackOffset accesses inside bound copyRegions into MemoryOperand(destStorage, addend: delta).
        method.PutExtraData(TypesKey, storageTypes);
        foreach (var instruction in graph.Instructions)
        {
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                var addressed = operand as AddressOf;
                var slot = (addressed?.Target ?? operand) as StackOffset?;
                if (slot is not { } stack) continue;
                var region = copyRegions.FirstOrDefault(r => stack.Offset >= r.Start && stack.Offset < r.End);
                if (region == null) continue;
                if (addressed != null)
                {
                    if (stack.Offset == region.Start)
                        instruction.SetOperand(index, new AddressOf(region.Storage));
                }
                else if (stack.WidthBits > 0 && (long)stack.Offset + stack.WidthBits / 8 <= region.End)
                {
                    var clearedAlign = stack.RequiredAlignment != 0 && method.AppContext.Binary is PE { is32Bit: false }
                        && stack.WidthBits == 128 && stack.RequiredAlignment == 16 && ((long)stack.Offset + 8) % 16 == 0
                        ? 0 : stack.RequiredAlignment;
                    instruction.SetOperand(index, new MemoryOperand(region.Storage, addend: stack.Offset - region.Start)
                    {
                        WidthBits = stack.WidthBits, RequiredAlignment = clearedAlign,
                        IsFloatingPoint = stack.IsFloatingPoint, SignExtend = stack.SignExtend, ClearUpper32 = stack.ClearUpper32,
                    });
                }
            }
        }
    }

    // Recognizes complete scatter-spills of a bound >8B return buffer into disjoint private stack
    // slots (e.g. 40B RenderTargetIdentifier spilled to [rbp-68h] (+0,16B), [rbp-58h] (+16,16B),
    // [rsp+68h] (+32,8B)) and replaces them with one typed storage local so downstream reassembly
    // becomes a contiguous whole-struct copy.
    private static void BindDisjointStructSpills(MethodAnalysisContext method, ISILControlFlowGraph graph,
        Dictionary<string, TypeAnalysisContext> storageTypes)
    {
        if (storageTypes.Count == 0) return;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        var storageSizes = new Dictionary<string, (TypeAnalysisContext Type, int Size)>();
        foreach (var pair in storageTypes)
        {
            var sz = TypeSizes.UnboxedSizeInCaller(pair.Value, ptrSize, method);
            if (sz is > 8 and <= 4096)
                storageSizes[pair.Key] = (pair.Value, (int)sz);
        }
        if (storageSizes.Count == 0) return;

        var spillCount = 0;
        foreach (var block in graph.Blocks)
        {
            var body = block.Instructions.ToArray();
            for (var startIdx = 0; startIdx < body.Length; startIdx++)
            {
                if (body[startIdx] is not { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 8 or 16 or 32 or 64 or 128 } firstDest, Register firstSrcReg] })
                    continue;
                if (firstDest.Offset >= 0 || (long)firstDest.Offset + firstDest.WidthBits / 8 > 0) continue;
                var firstLoadIdx = FindChunkLoadInBlock(body, startIdx, firstSrcReg, storageSizes, out var srcStorageOpt, out var firstSrcOff);
                if (firstLoadIdx < 0 || srcStorageOpt is not { } srcStorage) continue;
                if (body[firstLoadIdx].Operands[1] is not MemoryOperand firstLoadMem || firstLoadMem.WidthBits != firstDest.WidthBits) continue;

                var (type, size) = storageSizes[srcStorage.Name];
                if (!NativeStackValueArguments.IsManagedWholeValueLayout(type))
                {
                    try { NativeStackValueArguments.RequireStorageLayout(type, emitted: false, allowReferences: true); }
                    catch (DecompilerException) { continue; }
                }

                var covered = new bool[size];
                var chunks = new List<(Instruction Store, Instruction Load, int SlotOff, int SrcOff, int WidthBytes)>();
                var valid = true;

                for (var cur = startIdx; cur < body.Length; cur++)
                {
                    var ins = body[cur];
                    if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                    { valid = false; break; }
                    if (ins.Destination is MemoryOperand { Base: Register wb } && wb.Name == srcStorage.Name)
                    { valid = false; break; }

                    if (ins is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 8 or 16 or 32 or 64 or 128 } destSlot, Register srcReg] }
                        && destSlot.Offset < 0 && (long)destSlot.Offset + destSlot.WidthBits / 8 <= 0)
                    {
                        var loadIdx = FindChunkLoadInBlock(body, cur, srcReg, storageSizes, out var curSrcOpt, out var curSrcOff);
                        if (loadIdx >= 0 && curSrcOpt is { } curSrc && curSrc.Name == srcStorage.Name
                            && body[loadIdx].Operands[1] is MemoryOperand loadMem && loadMem.WidthBits == destSlot.WidthBits)
                        {
                            var w = destSlot.WidthBits / 8;
                            if (curSrcOff < 0 || curSrcOff + w > size) { valid = false; break; }
                            // Ensure destination slot doesn't overlap any previously recorded chunk slot.
                            if (chunks.Any(c => destSlot.Offset < c.SlotOff + c.WidthBytes && c.SlotOff < destSlot.Offset + w))
                            { valid = false; break; }
                            for (var b = curSrcOff; b < curSrcOff + w; b++)
                            {
                                if (covered[b]) { valid = false; break; }
                                covered[b] = true;
                            }
                            if (!valid) break;
                            chunks.Add((ins, body[loadIdx], destSlot.Offset, curSrcOff, w));
                            if (covered.All(x => x)) break;
                            continue;
                        }
                    }
                }

                if (!valid || chunks.Count < 2 || !covered.All(x => x)) continue;

                // Verify across the ENTIRE CFG that:
                //  (1) NO other instruction writes any byte overlapping any chunk's stack window,
                //  (2) NO AddressOf touches any chunk's stack window,
                //  (3) EVERY read overlapping a chunk's stack window stays strictly inside one chunk window.
                var storeSet = new HashSet<Instruction>(chunks.Select(c => c.Store));
                var readsToRewrite = new List<(Instruction Ins, int OpIdx, int SrcDelta, StackOffset OrigSlot)>();
                var cfgValid = true;
                foreach (var ins in graph.Instructions)
                {
                    if (storeSet.Contains(ins)) continue;
                    for (var oi = 0; oi < ins.Operands.Count; oi++)
                    {
                        var op = ins.Operands[oi];
                        if (op is AddressOf { Target: StackOffset ao })
                        {
                            if (chunks.Any(c => ao.Offset >= c.SlotOff && ao.Offset < c.SlotOff + c.WidthBytes))
                            { cfgValid = false; break; }
                            continue;
                        }
                        if (op is not StackOffset s) continue;
                        var sw = System.Math.Max(1, s.WidthBits / 8);
                        var overlapping = chunks.Where(c => s.Offset < c.SlotOff + c.WidthBytes && c.SlotOff < s.Offset + sw).ToArray();
                        if (overlapping.Length == 0) continue;
                        // Reject any write to these stack windows outside our scatter-spill.
                        if (oi == 0 && ins.Destination is StackOffset)
                        { cfgValid = false; break; }
                        if (overlapping.Length != 1 || s.WidthBits <= 0)
                        { cfgValid = false; break; }
                        var chunk = overlapping[0];
                        if (s.Offset < chunk.SlotOff || s.Offset + sw > chunk.SlotOff + chunk.WidthBytes)
                        { cfgValid = false; break; }
                        readsToRewrite.Add((ins, oi, chunk.SrcOff + (s.Offset - chunk.SlotOff), s));
                    }
                    if (!cfgValid) break;
                }
                if (!cfgValid || readsToRewrite.Count == 0) continue;

                var spillStorage = new Register(null, "native_stack_spill_" + ++spillCount) { IsStorage = true };
                storageTypes[spillStorage.Name] = type;
                storageSizes[spillStorage.Name] = (type, size);
                method.PutExtraData(TypesKey, storageTypes);

                // NOP unused chunk loads & scatter stores, replace first store with whole-struct Move spillStorage, srcStorage.
                foreach (var load in chunks.Select(c => c.Load).Distinct())
                {
                    if (load.Destination is Register loadReg
                        && IsRegisterDeadAfterLoad(method.AppContext, block, System.Array.IndexOf(body, load), loadReg, storeSet))
                    {
                        load.OpCode = OpCode.Nop;
                        load.SetOperands();
                    }
                }
                foreach (var c in chunks) { c.Store.OpCode = OpCode.Nop; c.Store.SetOperands(); }
                chunks[0].Store.OpCode = OpCode.Move;
                chunks[0].Store.SetOperands(spillStorage, srcStorage);

                foreach (var (rIns, rOi, srcDelta, origSlot) in readsToRewrite)
                {
                    var clearedAlign = origSlot.RequiredAlignment != 0 && method.AppContext.Binary is PE { is32Bit: false }
                        && origSlot.WidthBits == 128 && origSlot.RequiredAlignment == 16 && ((long)origSlot.Offset + 8) % 16 == 0
                        ? 0 : origSlot.RequiredAlignment;
                    rIns.SetOperand(rOi, new MemoryOperand(spillStorage, addend: srcDelta)
                    {
                        WidthBits = origSlot.WidthBits, RequiredAlignment = clearedAlign,
                        IsFloatingPoint = origSlot.IsFloatingPoint, SignExtend = origSlot.SignExtend, ClearUpper32 = origSlot.ClearUpper32,
                    });
                }
            }
        }
    }

    private static bool IsRegisterDeadAfterLoad(ApplicationAnalysisContext app, Block startBlock, int loadIdx, Register loadReg, HashSet<Instruction> ignoredStores)
    {
        if (loadIdx < 0) return false;
        var isWin64 = app.Binary is PE { is32Bit: false };
        var isVolatile = isWin64 && loadReg.Name is "rax" or "rcx" or "rdx" or "r8" or "r9" or "r10" or "r11"
            or "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5";

        var status = ScanBlock(app, startBlock, loadIdx + 1, loadReg, ignoredStores, isVolatile);
        if (status == 1) return false; // genuinely read
        if (status == -1) return true; // definitely killed/exited in startBlock

        var visited = new HashSet<Block>();
        var queue = new Queue<Block>();
        foreach (var succ in startBlock.Successors)
            if (visited.Add(succ)) queue.Enqueue(succ);

        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            var s = ScanBlock(app, cur, 0, loadReg, ignoredStores, isVolatile);
            if (s == 1) return false;
            if (s == -1) continue;
            foreach (var succ in cur.Successors)
                if (visited.Add(succ)) queue.Enqueue(succ);
        }
        return true;

        static int ScanBlock(ApplicationAnalysisContext app, Block blk, int start, Register reg, HashSet<Instruction> ignored, bool volatileReg)
        {
            for (var k = start; k < blk.Instructions.Count; k++)
            {
                var cand = blk.Instructions[k];
                if (cand.OpCode == OpCode.Nop || ignored.Contains(cand)) continue;
                if (InstructionReadsRegister(app, cand, reg)) return 1;
                if (cand.Destination is Register dr && dr.Number == reg.Number) return -1;
                if (volatileReg && (cand.IsCall || cand.OpCode == OpCode.IndirectCall)) return -1;
                if (cand.OpCode == OpCode.Return) return -1;
            }
            return 0;
        }

        static bool InstructionReadsRegister(ApplicationAnalysisContext app, Instruction ins, Register reg)
        {
            var startArg = ins.OpCode == OpCode.CallVoid ? 1 : 2;
            for (var i = 0; i < ins.Operands.Count; i++)
            {
                var op = ins.Operands[i];
                if (ReferenceEquals(op, ins.Destination) && op is Register) continue;
                if (op is Register r && r.Number == reg.Number)
                {
                    if (ins.IsCall && i >= startArg && NativeReferenceValueCopies.CalleeDoesNotReadRegArg(app, ins, i))
                        continue;
                    return true;
                }
                if (OperandReadsRegister(op, reg.Number)) return true;
            }
            return false;
        }

        static bool OperandReadsRegister(IOperand op, int regNum) => op switch
        {
            Register r => r.Number == regNum,
            MemoryOperand m => (m.Base is Register rb && rb.Number == regNum) || (m.Index is Register ri && ri.Number == regNum),
            AddressOf a => OperandReadsRegister(a.Target, regNum),
            _ => false,
        };
    }

    private static int FindChunkLoadInBlock(Instruction[] body, int beforeIdx, Register reg,
        Dictionary<string, (TypeAnalysisContext Type, int Size)> storageSizes,
        out Register? srcStorage, out int srcOffset)
    {
        srcStorage = null;
        srcOffset = 0;
        for (var i = beforeIdx - 1; i >= 0; i--)
        {
            var ins = body[i];
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall) return -1;
            if (ins.Destination is Register dst && dst.Number == reg.Number)
            {
                if (ins is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: Register { IsStorage: true } sb, Index: null, Scale: 0 } mem] }
                    && storageSizes.ContainsKey(sb.Name) && mem.Addend >= 0 && mem.WidthBits is 8 or 16 or 32 or 64 or 128)
                {
                    srcStorage = sb;
                    srcOffset = (int)mem.Addend;
                    return i;
                }
                return -1;
            }
        }
        return -1;
    }

    private const int StackAddressSlotKeyBias = 0x40000000;

    internal static int? Address(IOperand operand, Dictionary<int, int> state) => operand switch
    {
        AddressOf { Target: StackOffset stack } => stack.Offset,
        Register register when state.TryGetValue(register.Number, out var offset) => offset,
        StackOffset { WidthBits: 64 } slot when state.TryGetValue(StackAddressSlotKeyBias + slot.Offset, out var slotOffset) => slotOffset,
        _ => null,
    };

    internal static Dictionary<Instruction, Dictionary<int, int>> StackAddresses(ISILControlFlowGraph graph, bool windows,
        IReadOnlyDictionary<Instruction, IOperand>? indirectReturnBuffers = null)
    {
        var savedRegisters = new HashSet<int>(graph.Instructions.SelectMany(instruction => instruction.Operands).OfType<Register>()
            .Where(register => register.Name is "rbx" or "rbp" or "r12" or "r13" or "r14" or "r15"
                || windows && register.Name is "rsi" or "rdi").Select(register => register.Number));
        var outputs = graph.Blocks.ToDictionary(block => block, _ => new Dictionary<int, int>());
        var initialized = new HashSet<Block>();
        var queue = new Queue<Block>(); queue.Enqueue(graph.EntryBlock);
        var queued = new HashSet<Block> { graph.EntryBlock };
        var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) throw new DecompilerException("Native stack address analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = EntryState(graph, block, outputs, initialized);
            foreach (var instruction in block.Instructions)
                Step(instruction, state, savedRegisters, windows, indirectReturnBuffers);
            var firstVisit = initialized.Add(block);
            if (!firstVisit && state.Count == outputs[block].Count && state.All(pair => outputs[block].TryGetValue(pair.Key, out var value) && value == pair.Value)) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        var empty = new Dictionary<int, int>();
        var inputs = new Dictionary<Instruction, Dictionary<int, int>>();
        foreach (var block in graph.Blocks)
        {
            var state = EntryState(graph, block, outputs, initialized);
            foreach (var instruction in block.Instructions)
            {
                inputs[instruction] = state.Count == 0 ? empty : new Dictionary<int, int>(state);
                Step(instruction, state, savedRegisters, windows, indirectReturnBuffers);
            }
        }
        return inputs;

        static Dictionary<int, int> EntryState(ISILControlFlowGraph g, Block b, Dictionary<Block, Dictionary<int, int>> outs, HashSet<Block> initialized)
        {
            if (b == g.EntryBlock || b.Predecessors.Count == 0) return new Dictionary<int, int>();
            // An unvisited backedge has no facts yet, rather than proving that
            // all aliases were killed. Seed from reachable predecessors and
            // intersect every edge once its transfer has been evaluated.
            var predecessors = b.Predecessors.Where(initialized.Contains).ToArray();
            if (predecessors.Length == 0) return new Dictionary<int, int>();
            var first = outs[predecessors[0]];
            if (first.Count == 0) return new Dictionary<int, int>();
            var s = new Dictionary<int, int>(first);
            for (var p = 1; p < predecessors.Length && s.Count > 0; p++)
            {
                var predOut = outs[predecessors[p]];
                foreach (var pair in s.ToArray())
                    if (!predOut.TryGetValue(pair.Key, out var value) || value != pair.Value) s.Remove(pair.Key);
            }
            return s;
        }

        static void Step(Instruction instruction, Dictionary<int, int> state, HashSet<int> saved, bool isWin,
            IReadOnlyDictionary<Instruction, IOperand>? indirectBuffers)
        {
            var returnedBuffer = instruction.HasNativeReturnBuffer ? instruction.NativeReturnBuffer
                : instruction.OpCode == OpCode.IndirectCall && indirectBuffers != null
                    && indirectBuffers.TryGetValue(instruction, out var buffer) ? buffer : null;
            // Capture the input before killing the call's destination. An
            // indirect call has a proven hidden buffer even while its target
            // remains unresolved in ISIL; its result is the same Win64 alias.
            var returnedBufferOffset = returnedBuffer == null ? null : Address(returnedBuffer, state);
            int? address = null;
            if (instruction is { OpCode: OpCode.Move, Operands: [_, var source] }) address = Address(source, state);
            if (instruction.Destination is Register destination)
            {
                state.Remove(destination.Number);
                if (address is { } offset) state[destination.Number] = offset;
            }
            else if (instruction.Destination is StackOffset dstSlot)
            {
                var key = StackAddressSlotKeyBias + dstSlot.Offset;
                state.Remove(key);
                if (dstSlot.WidthBits == 64 && address is { } slotOff)
                    state[key] = slotOff;
            }
            if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
            {
                if (state.Count > 0)
                    foreach (var pair in state.ToArray())
                        if (!saved.Contains(pair.Key)) state.Remove(pair.Key);
                // Windows x64 ABI guarantees hidden-return-buffer callees return the buffer pointer in RAX.
                if (isWin && returnedBufferOffset is { } retOff)
                {
                    if (instruction.Destination is Register callDest) state[callDest.Number] = retOff;
                    else if (instruction.ImplicitDefinition is { } impDest) state[impDest.Number] = retOff;
                }
            }
        }
    }
}
