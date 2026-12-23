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
        if (!graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: StackOffset })))
            return;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        var calls = new List<(Instruction Call, MethodAnalysisContext Target, bool IsRawGeneric)>();
        var boxCalls = new List<(Instruction Call, TypeAnalysisContext BoxedType)>();
        Dictionary<Instruction, Dictionary<int, ConcreteGenericMethodAnalysisContext>>? methodInfoStates = null;
        Dictionary<Instruction, Dictionary<int, TypeAnalysisContext>>? typeStates = null;
        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();

        foreach (var ins in graph.Instructions)
        {
            if (!ins.IsCall || ins.Operands.Count == 0)
                continue;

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

            // Shared generic value-type instance calls (e.g. List<T>.Enumerator.MoveNext, Buffer<T>..ctor/ToArray)
            // have raw register layouts; recover their concrete target via the hidden MethodInfo* register.
            if (ins.Operands[0] is Immediate genAddr && genAddr.UnsignedValue != 0
                && method.AppContext.MethodsByAddress.TryGetValue(genAddr.UnsignedValue, out var genCands)
                && genCands.Any(c => c is ConcreteGenericMethodAnalysisContext { IsStatic: false, DeclaringType.IsValueType: true }))
            {
                if (methodInfoStates == null)
                {
                    // Fast check: only run MethodInfoStates if the method actually loads a RIP-relative 64-bit global.
                    if (!graph.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [Register, MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false }] }))
                        continue;
                    methodInfoStates = MethodInfoStates(method);
                }
                if (methodInfoStates.TryGetValue(ins, out var st)
                    && ResolveSharedGenericByMethodInfo(method, ins, genAddr.UnsignedValue, st) is { } concreteTarget)
                    calls.Add((ins, concreteTarget, true));
            }
        }
        if (calls.Count == 0 && boxCalls.Count == 0) return;

        var states = NativeStackReturnBuffers.StackAddresses(graph, true);
        var regions = new List<Region>();
        var rawTargetMap = calls.Where(c => c.IsRawGeneric).ToDictionary(c => c.Call, c => c.Target);
        var boxCallMap = boxCalls.ToDictionary(b => b.Call, b => b.BoxedType);

        foreach (var (boxCall, boxedType) in boxCalls)
            TryAddCandidate(boxCall.Operands[3], boxedType, states[boxCall]);

        foreach (var (call, target, isRawGeneric) in calls)
        {
            var argStart = call.OpCode == OpCode.Call ? 2 : 1;

            if (!target.IsStatic && target.DeclaringType is { IsValueType: true, IsEnumType: false } receiverType
                && NativeScalarValueLayout.Width(receiverType) == null
                && argStart < call.Operands.Count)
            {
                TryAddCandidate(call.Operands[argStart], receiverType, states[call]);
            }

            if (isRawGeneric) continue;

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

        // Also bind any private stack source range completely copied into a 16-byte candidate region via
        // same-block 128-bit `movaps/movups/movdqa` (e.g. ValueTuple<Ref, int> built at [rsp+20h] and copied
        // into [rsp+30h] before `il2cpp_value_box(..., &[rsp+30h])`).
        var reverseCopies = FindReverse16ByteCopies(graph, regions, TryAddOffsetCandidate);

        // Validate all candidate regions in a single pass over graph.Instructions (O(N * log R) / O(N) instead of O(R * N)).
        var validRegions = FilterValidRegions(method, graph, states, rawTargetMap, boxCallMap, regions);
        if (validRegions.Count == 0) return;

        // Replace verified reverse 16-byte stack copies with whole-struct `Move destStorage, srcStorage` before rewriting accesses.
        var validSet = new HashSet<Region>(validRegions);
        foreach (var (loadIns, storeIns, srcRegion, dstRegion) in reverseCopies)
        {
            if (!validSet.Contains(srcRegion) || !validSet.Contains(dstRegion)) continue;
            loadIns.OpCode = OpCode.Nop; loadIns.SetOperands();
            storeIns.OpCode = OpCode.Move; storeIns.SetOperands(dstRegion.Storage, srcRegion.Storage);
        }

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
            TryAddOffsetCandidate(start.Value, elemType);
        }

        Region? TryAddOffsetCandidate(int startOff, TypeAnalysisContext elemType)
        {
            var size = TypeSizes.UnboxedSize(elemType, ptrSize);
            if (size is < 8 or > 4096 || startOff >= 0 || (long)startOff + size > 0) return null;

            if (!NativeStackValueArguments.IsManagedWholeValueLayout(elemType))
            {
                try { NativeStackValueArguments.RequireStorageLayout(elemType, emitted: false, allowReferences: true); }
                catch (DecompilerException) { return null; }
            }

            var existing = regions.FirstOrDefault(r => r.Start < (long)startOff + size && startOff < r.End);
            if (existing != null)
            {
                if (existing.Start != startOff || existing.Size != size || existing.Type.FullName != elemType.FullName)
                {
                    regions.Remove(existing);
                    return null;
                }
                return existing;
            }

            var created = new Region(startOff, checked((int)size), elemType,
                new Register(null, "native_stack_byref_" + (-startOff).ToString("X")) { IsStorage = true });
            regions.Add(created);
            return created;
        }
    }

    private static List<(Instruction Load, Instruction Store, Region Src, Region Dst)> FindReverse16ByteCopies(
        ISILControlFlowGraph graph, List<Region> regions, System.Func<int, TypeAnalysisContext, Region?> addAtOffset)
    {
        var copies = new List<(Instruction, Instruction, Region, Region)>();
        var initial = regions.Where(r => r.Size == 16).ToArray();
        if (initial.Length == 0) return copies;
        foreach (var block in graph.Blocks)
        {
            var insns = block.Instructions;
            for (var i = 1; i < insns.Count; i++)
            {
                if (insns[i] is not { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 128 } dstSlot, Register vecReg] })
                    continue;
                var dstRegion = initial.FirstOrDefault(r => r.Start == dstSlot.Offset && r.Size == 16);
                if (dstRegion == null) continue;
                // Find the preceding 128-bit load into vecReg in the same block with no intervening calls or writes to vecReg.
                for (var k = i - 1; k >= 0; k--)
                {
                    var prev = insns[k];
                    if (prev.IsCall || prev.OpCode is OpCode.IndirectCall) break;
                    if (prev.Destination is Register dr && dr.Number == vecReg.Number)
                    {
                        if (prev is { OpCode: OpCode.Move, Operands: [_, StackOffset { WidthBits: 128 } srcSlot] }
                            && srcSlot.Offset != dstSlot.Offset)
                        {
                            // Ensure vecReg is not read after insns[i] in this block before being overwritten.
                            var usedAfter = false;
                            for (var j = i + 1; j < insns.Count; j++)
                            {
                                var aft = insns[j];
                                if (aft.Operands.Any(o => o is Register r && r.Number == vecReg.Number && !ReferenceEquals(o, aft.Destination)))
                                { usedAfter = true; break; }
                                if (aft.Destination is Register ad && ad.Number == vecReg.Number) break;
                            }
                            if (!usedAfter && addAtOffset(srcSlot.Offset, dstRegion.Type) is { } srcRegion)
                                copies.Add((prev, insns[i], srcRegion, dstRegion));
                        }
                        break;
                    }
                }
            }
        }
        return copies;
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
            if (original.IsStatic || original.DeclaringType is not { IsValueType: true, IsEnumType: false }
                || original.IsPartialInstantiation || original.IsAbstract)
                continue;
            // Verify parameter count matches the hidden MethodInfo slot position (`this` + params == i).
            if (1 + original.Parameters.Count != i) continue;
            var resolved = RuntimeGenericMethodResolution.Resolve(original.BaseMethodContext,
                original.TypeGenericParameters.ToArray(), original.MethodGenericParameters.ToArray(),
                allowValueTypeReceiver: true);
            if (resolved != null && resolved.UnderlyingPointer == address)
                return original;
        }
        return null;
    }

    private static Dictionary<Instruction, Dictionary<int, ConcreteGenericMethodAnalysisContext>> MethodInfoStates(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var outputs = cfg.Blocks.ToDictionary(b => b, _ => new Dictionary<int, ConcreteGenericMethodAnalysisContext>());
        var queue = new Queue<Block>(cfg.Blocks);
        var queued = new HashSet<Block>(cfg.Blocks);
        var visits = 0;
        while (queue.Count != 0)
        {
            if (++visits > 50000) break;
            var block = queue.Dequeue(); queued.Remove(block);
            var state = EntryState(cfg, block, outputs);
            foreach (var ins in block.Instructions)
                Step(method, ins, state);
            if (state.Count == outputs[block].Count && state.All(p => outputs[block].TryGetValue(p.Key, out var v) && ReferenceEquals(v, p.Value)))
                continue;
            outputs[block] = state;
            foreach (var succ in block.Successors) if (queued.Add(succ)) queue.Enqueue(succ);
        }
        var states = new Dictionary<Instruction, Dictionary<int, ConcreteGenericMethodAnalysisContext>>();
        foreach (var block in cfg.Blocks)
        {
            var state = EntryState(cfg, block, outputs);
            foreach (var ins in block.Instructions)
            {
                if (ins.IsCall)
                    states[ins] = new Dictionary<int, ConcreteGenericMethodAnalysisContext>(state);
                Step(method, ins, state);
            }
        }
        return states;

        static Dictionary<int, ConcreteGenericMethodAnalysisContext> EntryState(ISILControlFlowGraph g, Block b,
            Dictionary<Block, Dictionary<int, ConcreteGenericMethodAnalysisContext>> outs)
        {
            if (b == g.EntryBlock || b.Predecessors.Count == 0)
                return new Dictionary<int, ConcreteGenericMethodAnalysisContext>();
            var first = outs[b.Predecessors[0]];
            if (first.Count == 0) return new Dictionary<int, ConcreteGenericMethodAnalysisContext>();
            var s = new Dictionary<int, ConcreteGenericMethodAnalysisContext>(first);
            for (var p = 1; p < b.Predecessors.Count && s.Count > 0; p++)
            {
                var po = outs[b.Predecessors[p]];
                foreach (var pair in s.ToArray())
                    if (!po.TryGetValue(pair.Key, out var val) || !ReferenceEquals(val, pair.Value))
                        s.Remove(pair.Key);
            }
            return s;
        }

        static void Step(MethodAnalysisContext m, Instruction ins, Dictionary<int, ConcreteGenericMethodAnalysisContext> state)
        {
            ConcreteGenericMethodAnalysisContext? resolved = null;
            if (ins is { OpCode: OpCode.Move, Operands: [Register, var src] })
            {
                if (src is Register srcReg && state.TryGetValue(srcReg.Number, out var copied))
                    resolved = copied;
                else if (src is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem)
                {
                    var usage = m.AppContext.LibCpp2IlContext.GetMethodGlobalByAddress(unchecked((ulong)mem.Addend));
                    if (usage is { IsValid: true } && m.AppContext.ResolveContextForMethod(usage) is ConcreteGenericMethodAnalysisContext cgm)
                        resolved = cgm;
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

    private static List<Region> FilterValidRegions(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        Dictionary<Instruction, Dictionary<int, int>> states,
        Dictionary<Instruction, MethodAnalysisContext> rawTargetMap,
        Dictionary<Instruction, TypeAnalysisContext> boxCallMap,
        List<Region> regions)
    {
        var invalid = new HashSet<Region>();
        foreach (var instruction in graph.Instructions)
        {
            if (invalid.Count == regions.Count) break;
            if (boxCallMap.TryGetValue(instruction, out var boxedType))
            {
                var passedAddr = NativeStackReturnBuffers.Address(instruction.Operands[3], states[instruction]);
                if (passedAddr != null)
                {
                    var pOff = passedAddr.Value;
                    foreach (var region in regions)
                        if (!invalid.Contains(region) && pOff >= region.Start && pOff < region.End
                            && (pOff != region.Start || region.Type.FullName != boxedType.FullName))
                            invalid.Add(region);
                }
                continue;
            }
            if (instruction.IsCall && instruction.Operands.Count > 0)
            {
                var callee = instruction.Operands[0] as MethodAnalysisContext;
                if (callee == null && rawTargetMap.TryGetValue(instruction, out var rawCallee))
                    callee = rawCallee;
                if (callee == null && instruction.Operands[0] is Immediate addr
                    && method.AppContext.MethodsByAddress.TryGetValue(addr.UnsignedValue, out var cands) && cands.Count == 1)
                    callee = cands[0];
                if (callee != null && (instruction.NativeArgumentRegisters == null || rawTargetMap.ContainsKey(instruction)))
                {
                    var argStart = instruction.OpCode == OpCode.Call ? 2 : 1;
                    var maxIdx = rawTargetMap.ContainsKey(instruction) ? argStart + 1 : instruction.Operands.Count;
                    for (var opIdx = argStart; opIdx < maxIdx && opIdx < instruction.Operands.Count; opIdx++)
                    {
                        var passedAddr = NativeStackReturnBuffers.Address(instruction.Operands[opIdx], states[instruction]);
                        if (passedAddr == null) continue;
                        var pOff = passedAddr.Value;
                        foreach (var region in regions)
                        {
                            if (invalid.Contains(region) || pOff < region.Start || pOff >= region.End) continue;
                            if (pOff != region.Start) { invalid.Add(region); continue; }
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
                                invalid.Add(region);
                        }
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
                        foreach (var region in regions)
                            if (!invalid.Contains(region) && stack.Offset > region.Start && stack.Offset < region.End)
                                invalid.Add(region);
                        continue;
                    }
                    var widthBytes = stack.WidthBits / 8;
                    var endOff = (long)stack.Offset + System.Math.Max(1, widthBytes);
                    foreach (var region in regions)
                    {
                        if (invalid.Contains(region) || stack.Offset >= region.End || endOff <= region.Start) continue;
                        if (stack.Offset < region.Start || widthBytes <= 0
                            || stack.WidthBits is not (8 or 16 or 32 or 64 or 128)
                            || (long)stack.Offset + widthBytes > region.End
                            || stack.RequiredAlignment != 0
                                && !(stack.WidthBits == 128 && stack.RequiredAlignment == 16 && ((long)stack.Offset + 8) % 16 == 0))
                            invalid.Add(region);
                    }
                }
                else if (operand is MemoryOperand { Base: Register baseReg } mem
                    && states[instruction].TryGetValue(baseReg.Number, out var baseOff))
                {
                    if (mem.Index != null || mem.Scale != 0)
                    {
                        foreach (var region in regions)
                            if (!invalid.Contains(region) && baseOff >= region.Start && baseOff < region.End)
                                invalid.Add(region);
                        continue;
                    }
                    var abs = (long)baseOff + mem.Addend;
                    var widthBytes = mem.WidthBits / 8;
                    var endOff = abs + System.Math.Max(1, widthBytes);
                    foreach (var region in regions)
                    {
                        if (invalid.Contains(region) || abs >= region.End || endOff <= region.Start) continue;
                        if (abs < region.Start || widthBytes <= 0
                            || mem.WidthBits is not (8 or 16 or 32 or 64 or 128)
                            || abs + widthBytes > region.End
                            || mem.RequiredAlignment != 0
                                && !(mem.WidthBits == 128 && mem.RequiredAlignment == 16 && (abs + 8) % 16 == 0))
                            invalid.Add(region);
                    }
                }
            }
        }
        return regions.Where(r => !invalid.Contains(r)).ToList();
    }
}
