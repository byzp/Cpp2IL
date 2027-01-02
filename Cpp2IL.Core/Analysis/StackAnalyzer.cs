using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public class StackAnalyzer
{
    internal const string StackSlotAccessesKey = "NativeStackSlotAccesses";
    [DebuggerDisplay("Size = {Size}")]
    private class StackState
    {
        public int Size;
        public StackState Copy() => new() { Size = this.Size };
    }

    private Dictionary<Block, StackState> _inComingState = [];
    private Dictionary<Block, StackState> _outGoingState = [];
    private Dictionary<Instruction, StackState> _instructionState = [];

    /// <summary>
    /// Max allowed count of blocks to visit (-1 for no limit).
    /// </summary>
    public static int MaxBlockVisitCount = 500000; //High enough to not be legitimately hit, but still give up if something loops infinitely.

    public static void Analyze(MethodAnalysisContext method)
    {
        var analyzer = new StackAnalyzer();

        var graph = method.ControlFlowGraph!;
        graph.RemoveUnreachableBlocks(); // Without this indirect jumps (in try catch i think) cause some weird stuff

        analyzer._inComingState = new Dictionary<Block, StackState> { { graph.EntryBlock, new StackState() } };

        analyzer.TraverseGraph(graph.EntryBlock);

        // The exit block has no outgoing state if it was never reached (e.g. every path loops or
        // throws). That's fine - just skip the end-of-method stack balance check in that case.
        if (analyzer._outGoingState.TryGetValue(graph.ExitBlock, out var outDelta) && outDelta.Size != 0)
        {
            var outText = outDelta.Size < 0 ? "-" + (-outDelta.Size).ToString("X") : outDelta.Size.ToString("X");
            method.AddWarning($"Method ends with non empty stack ({outText}), the output could be wrong!");
        }

        analyzer.ResolveFrameAliases(graph);
        if (method.AppContext != null)
        {
            NativeInternalCallRecovery.Run(method, (added, template) =>
            {
                if (analyzer._instructionState.TryGetValue(template, out var state))
                    analyzer._instructionState[added] = state;
            });
            NativePInvokeRecovery.Run(method, (added, template) =>
            {
                if (analyzer._instructionState.TryGetValue(template, out var state))
                    analyzer._instructionState[added] = state;
            });
            NativeStackCallArguments.Capture(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        }
        analyzer.CorrectOffsets(graph);
        if (method.AppContext != null)
        {
            NativePackedScalarStackCopies.Run(method);
            NativeFakeBoxRecovery.Bind(method);
            NativeZeroVectorStackWrites.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
            NativeSmallReferenceStackValues.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
            NativeSmallReferenceArguments.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
            NativeStackValueArguments.Bind(method);
            NativeStackReturnBuffers.Bind(method);
            NativeStackByRefLocals.Bind(method);
            ForwardPrivatePackedStackCopies(method);
            NativeStackWideSpills.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
            NativeScalarStackStorage.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        }
        NativeAddressedValueArguments.Capture(method,
            instruction => analyzer._instructionState.TryGetValue(instruction, out var state) ? state.Size : null);
        ReplaceStackWithRegisters(method);

        graph.RemoveNops();
        graph.RemoveEmptyBlocks();
    }

    // Pre-SSA stack-pack forwarding: when MSVC packs >=2 non-overlapping scalar writes into a private,
    // non-escaping 8-byte or 16-byte stack scratch window, reloads it as one 64/128-bit vector load,
    // and stores that vector into a single non-stack memory address (e.g., constructing a 24B struct
    // field like FilteringSettings via [rsp+20..30] -> xmm0 -> [rbp+E0]), forward each scalar write
    // through a fresh snapshot register directly into the constituent destination offsets.
    private static void ForwardPrivatePackedStackCopies(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not LibCpp2IL.PE.PE { is32Bit: false })
            return;
        var graph = method.ControlFlowGraph!;
        var snapCounter = 0;

        foreach (var block in graph.Blocks)
        {
            var insns = block.Instructions;
            for (var loadIdx = 1; loadIdx < insns.Count; loadIdx++)
            {
                if (insns[loadIdx] is not { OpCode: OpCode.Move, Operands: [Register vecReg, StackOffset { WidthBits: 64 or 128 } packSlot] })
                    continue;
                var start = packSlot.Offset;
                var widthBytes = packSlot.WidthBits / 8;
                var end = (long)start + widthBytes;
                if (start >= 0 || end > 0) continue;

                // Collect non-overlapping scalar writes covering [start .. end) before loadIdx in the same call-free segment
                // (or across dominating call-free predecessor chains / non-clobbering diamonds such as inline GC write barriers).
                // Also support a base 128-bit zero store covering remaining/padding bytes alongside >=1 scalar write
                // (e.g. inlined `Nullable<TimeSpan>(value)`), and boundary-straddling constant integer writes.
                var covered = new bool[widthBytes];
                var writes = new List<(int Idx, Instruction? Ins, int RelOff, int WidthBits, bool IsFp, IOperand Value, bool IsConstSlice)>();
                Instruction? baseZero128 = null;
                var crossBlockOrSliced = false;
                var hitBlocker = ScanBlockBackward(insns, loadIdx - 1, true, start, end, widthBytes, covered, writes, ref baseZero128, ref crossBlockOrSliced);

                if (!hitBlocker && baseZero128 == null && !covered.All(x => x))
                {
                    var curBlk = block;
                    var visitedPreds = new HashSet<Block> { block };
                    for (var step = 0; step < 12 && !covered.All(x => x); step++)
                    {
                        var nextBlk = FindUniqueDominatingPredecessor(curBlk, start, end);
                        if (nextBlk == null || !visitedPreds.Add(nextBlk)) break;
                        crossBlockOrSliced = true;
                        var blocked = ScanBlockBackward(nextBlk.Instructions, nextBlk.Instructions.Count - 1, false,
                            start, end, widthBytes, covered, writes, ref baseZero128, ref crossBlockOrSliced);
                        if (blocked) break;
                        curBlk = nextBlk;
                    }
                }
                var isSingleFpMoveOfInt64 = baseZero128 == null && widthBytes == 8 && packSlot.IsFloatingPoint
                    && writes.Count == 1 && writes[0].WidthBits == 64 && !writes[0].IsFp;
                if ((baseZero128 == null ? (writes.Count < 2 && !isSingleFpMoveOfInt64) : writes.Count < 1) || !covered.All(x => x)) continue;
                if (crossBlockOrSliced && baseZero128 != null) continue;

                // Find the unique consuming store `Move [dstBase + dstOff](W*8), vecReg` OR `Move stack[dstOff](W*8), vecReg` after loadIdx.
                var storeIdx = -1;
                MemoryOperand dstMem = default;
                StackOffset? dstStackSlot = null;
                var consumerOk = false;
                for (var j = loadIdx + 1; j < insns.Count; j++)
                {
                    var cur = insns[j];
                    if (cur.IsCall || cur.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                        break;
                    if (storeIdx < 0)
                    {
                        if (cur is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: Register, Index: null, Scale: 0 } dm, Register sr] }
                            && sr.Number == vecReg.Number && dm.WidthBits == packSlot.WidthBits && dm.RequiredAlignment == 0)
                        {
                            storeIdx = j;
                            dstMem = dm;
                            continue;
                        }
                        if (baseZero128 == null && cur is { OpCode: OpCode.Move, Operands: [StackOffset ds, Register sr2] }
                            && sr2.Number == vecReg.Number && ds.WidthBits == packSlot.WidthBits && ds.Offset != start)
                        {
                            storeIdx = j;
                            dstStackSlot = ds;
                            continue;
                        }
                        if (cur.Operands.Any(o => o is Register r && r.Number == vecReg.Number))
                            break;
                    }
                    else
                    {
                        if (cur.Operands.Any(o => o is Register r && r.Number == vecReg.Number && !ReferenceEquals(o, cur.Destination)))
                            break;
                        if (cur.Destination is Register dr && dr.Number == vecReg.Number)
                        {
                            consumerOk = true;
                            break;
                        }
                    }
                }
                if (storeIdx < 0) continue;
                if (!consumerOk)
                {
                    // Check if vecReg is dead after storeIdx across the CFG (never read before being overwritten or clobbered by a call/return).
                    var isVolatileXmm = vecReg.Name is "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5";
                    consumerOk = RegisterDeadAfterBlock(block, vecReg.Number, isVolatileXmm);
                    if (!consumerOk) continue;
                }

                // Verify [start .. end) never escapes via AddressOf anywhere in the CFG (exempting
                // inline Boehm GC write-barrier card-table shift `lea reg, [stack]; shr reg, 12` which
                // never dereferences the stack slot).
                var hasAddressEscape = false;
                foreach (var b in graph.Blocks)
                {
                    for (var bi = 0; bi < b.Instructions.Count; bi++)
                    {
                        var ins = b.Instructions[bi];
                        foreach (var op in ins.Operands)
                        {
                            if (op is AddressOf { Target: StackOffset ao } && ao.Offset < end && (long)ao.Offset + 1 > start)
                            {
                                if (ins is { OpCode: OpCode.Move, Operands: [Register addrReg, AddressOf] }
                                    && IsWriteBarrierCardAddressOnly(b.Instructions, bi, addrReg))
                                    continue;
                                hasAddressEscape = true; break;
                            }
                        }
                        if (hasAddressEscape) break;
                    }
                    if (hasAddressEscape) break;
                }
                if (hasAddressEscape) continue;

                // For the same-block write-forwarding rewrite (which mutates w.Ins), verify [start..end) is dead after loadIdx.
                // For cross-block / const-sliced unpacking (which keeps all original writes intact and only unpacks
                // loadIdx + storeIdx into constituent scalar loads/stores), [start..end) remains untouched!
                if (!crossBlockOrSliced && !StackWindowDeadAfter(block, loadIdx + 1, start, end)) continue;

                writes.Sort((a, b) => a.RelOff.CompareTo(b.RelOff));
                var storeIns = insns[storeIdx];
                if (crossBlockOrSliced)
                {
                    // Unpack wide load at loadIdx into constituent scalar loads (or sliced constants) into fresh snaps,
                    // and unpack wide store at storeIdx into constituent scalar stores from those snaps.
                    var loadUnpacked = new List<Instruction>(writes.Count);
                    var storeUnpacked = new List<Instruction>(writes.Count);
                    foreach (var w in writes)
                    {
                        var snap = new Register(null, "packed_snap_" + (++snapCounter));
                        IOperand subSrc = w.IsConstSlice
                            ? w.Value
                            : new StackOffset(start + w.RelOff) { WidthBits = w.WidthBits, IsFloatingPoint = w.IsFp };
                        loadUnpacked.Add(new Instruction(insns[loadIdx].Index, OpCode.Move, snap, subSrc));
                        IOperand subDst = dstStackSlot is { } ds
                            ? new StackOffset(ds.Offset + w.RelOff) { WidthBits = w.WidthBits, IsFloatingPoint = w.IsFp }
                            : new MemoryOperand(dstMem.Base, addend: dstMem.Addend + w.RelOff)
                            { IsLocalStorage = dstMem.IsLocalStorage, WidthBits = w.WidthBits, IsFloatingPoint = w.IsFp };
                        storeUnpacked.Add(new Instruction(storeIns.Index, OpCode.Move, subDst, snap));
                    }
                    insns[loadIdx].OpCode = OpCode.Nop;
                    insns[loadIdx].SetOperands();
                    storeIns.OpCode = OpCode.Nop;
                    storeIns.SetOperands();
                    insns.InsertRange(loadIdx + 1, loadUnpacked);
                    storeIdx += loadUnpacked.Count;
                    insns.InsertRange(storeIdx + 1, storeUnpacked);
                    loadIdx += loadUnpacked.Count;
                }
                else
                {
                    // Rewrite: snapshot each scalar write at its original point, nop the wide load (and baseZero128),
                    // and unpack the wide destination store into optional 128-bit zero-init + exact constituent scalar stores!
                    var unpacked = new List<Instruction>(writes.Count + (baseZero128 != null ? 1 : 0));
                    if (baseZero128 != null)
                    {
                        baseZero128.OpCode = OpCode.Nop;
                        baseZero128.SetOperands();
                        var zeroDst = new MemoryOperand(dstMem.Base, addend: dstMem.Addend) { WidthBits = 128 };
                        unpacked.Add(new Instruction(storeIns.Index, OpCode.Move, zeroDst, new VectorZeroLiteral()));
                    }
                    foreach (var w in writes)
                    {
                        var snap = new Register(null, "packed_snap_" + (++snapCounter));
                        w.Ins!.SetOperand(0, snap);
                        IOperand subDst = dstStackSlot is { } ds
                            ? new StackOffset(ds.Offset + w.RelOff) { WidthBits = w.WidthBits, IsFloatingPoint = w.IsFp }
                            : new MemoryOperand(dstMem.Base, addend: dstMem.Addend + w.RelOff)
                            { IsLocalStorage = dstMem.IsLocalStorage, WidthBits = w.WidthBits, IsFloatingPoint = w.IsFp };
                        unpacked.Add(new Instruction(storeIns.Index, OpCode.Move, subDst, snap));
                    }
                    insns[loadIdx].OpCode = OpCode.Nop;
                    insns[loadIdx].SetOperands();
                    storeIns.OpCode = OpCode.Nop;
                    storeIns.SetOperands();
                    insns.InsertRange(storeIdx + 1, unpacked);
                }
            }
        }

        static bool ScanBlockBackward(
            List<Instruction> scanInsns,
            int fromIdx,
            bool allowBaseZero128,
            int start,
            long end,
            int widthBytes,
            bool[] covered,
            List<(int Idx, Instruction? Ins, int RelOff, int WidthBits, bool IsFp, IOperand Value, bool IsConstSlice)> writes,
            ref Instruction? baseZero128,
            ref bool crossBlockOrSliced)
        {
            for (var k = fromIdx; k >= 0; k--)
            {
                var prev = scanInsns[k];
                if (prev.IsCall || prev.OpCode is OpCode.IndirectCall)
                    return true;
                if (prev.OpCode is OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                {
                    if (allowBaseZero128) return true;
                    continue; // trailing terminator of a predecessor block
                }
                if (prev is { OpCode: OpCode.Move, Operands: [StackOffset ws, var wval] }
                    && ws.Offset < end && (long)ws.Offset + System.Math.Max(1, ws.WidthBits / 8) > start)
                {
                    if (allowBaseZero128 && ws.Offset == start && ws.WidthBits == widthBytes * 8 && widthBytes == 16
                        && (wval is VectorZeroLiteral || IsZeroVectorRegInBlock(scanInsns, k, wval)))
                    {
                        baseZero128 = prev;
                        for (var b = 0; b < widthBytes; b++) covered[b] = true;
                        return false;
                    }
                    if (ws.WidthBits is not (8 or 16 or 32 or 64)) return true;
                    var wb = ws.WidthBits / 8;
                    if (ws.Offset >= start && (long)ws.Offset + wb <= end)
                    {
                        var rel = ws.Offset - start;
                        var alreadyCovered = false;
                        for (var b = rel; b < rel + wb; b++) if (covered[b]) { alreadyCovered = true; break; }
                        if (alreadyCovered) continue;
                        for (var b = rel; b < rel + wb; b++) covered[b] = true;
                        writes.Add((k, prev, rel, ws.WidthBits, ws.IsFloatingPoint, wval, false));
                        if (covered.All(x => x)) return false;
                    }
                    else if (wval is Immediate imm)
                    {
                        // Boundary-straddling constant integer write (e.g. `mov qword ptr [rsp+5Ch], -1`):
                        // slice the overlapping bytes inside [start..end) if aligned to 1/2/4 bytes.
                        var ovStart = System.Math.Max(start, ws.Offset);
                        var ovEnd = System.Math.Min(end, (long)ws.Offset + wb);
                        var ovLen = (int)(ovEnd - ovStart);
                        if (ovLen is not (1 or 2 or 4)) return true;
                        var rel = ovStart - start;
                        var alreadyCovered = false;
                        for (var b = rel; b < rel + ovLen; b++) if (covered[b]) { alreadyCovered = true; break; }
                        if (alreadyCovered) continue;
                        var shiftBits = (ovStart - ws.Offset) * 8;
                        var mask = ovLen == 4 ? 0xFFFFFFFFUL : (1UL << (ovLen * 8)) - 1UL;
                        var slicedBits = (unchecked((ulong)imm.Value) >> shiftBits) & mask;
                        var slicedVal = ovLen == 4 ? unchecked((long)(int)(uint)slicedBits) : unchecked((long)slicedBits);
                        for (var b = rel; b < rel + ovLen; b++) covered[b] = true;
                        crossBlockOrSliced = true;
                        writes.Add((k, null, rel, ovLen * 8, false, new Immediate(slicedVal), true));
                        if (covered.All(x => x)) return false;
                    }
                    else
                    {
                        return true;
                    }
                }
                else if (prev.Operands.Any(o => o is StackOffset so && so.Offset < end && (long)so.Offset + System.Math.Max(1, so.WidthBits / 8) > start))
                {
                    return true;
                }
            }
            return false;
        }

        static Block? FindUniqueDominatingPredecessor(Block block, int start, long end)
        {
            if (block.Predecessors.Count == 1)
                return block.Predecessors[0];
            if (block.Predecessors.Count != 2)
                return null;
            // Handle call-free non-clobbering diamonds (e.g. inline Boehm GC write-barrier branch + CAS loop):
            // check if one predecessor `dom` is the sole external entry of all paths into the other predecessor.
            for (var pick = 0; pick < 2; pick++)
            {
                var dom = block.Predecessors[pick];
                var other = block.Predecessors[1 - pick];
                var region = new HashSet<Block>();
                var q = new Queue<Block>();
                q.Enqueue(other);
                var ok = true;
                while (q.Count > 0 && ok)
                {
                    var cur = q.Dequeue();
                    if (cur == dom) continue;
                    if (!region.Add(cur)) continue;
                    if (region.Count > 8 || cur.Predecessors.Count == 0) { ok = false; break; }
                    foreach (var ins in cur.Instructions)
                    {
                        if (ins.IsCall || ins.OpCode is OpCode.IndirectCall) { ok = false; break; }
                        if (ins.Destination is StackOffset ws && ws.Offset < end && (long)ws.Offset + System.Math.Max(1, ws.WidthBits / 8) > start)
                        { ok = false; break; }
                    }
                    if (!ok) break;
                    foreach (var p in cur.Predecessors) q.Enqueue(p);
                }
                if (ok && region.Count > 0)
                    return dom;
            }
            return null;
        }

        static bool IsWriteBarrierCardAddressOnly(List<Instruction> blockInsns, int addrIdx, Register addrReg)
        {
            // Inline Boehm GC write barrier computes `lea r8, [stack]; shr r8, 0Ch` in the same block,
            // lifted by X86InstructionSet.AddIntegerShift as:
            //   IntegerExtract     TEMP_SHIFT_INPUT, r8, 64, 0, 0
            //   ShiftRightUnsigned TEMP_SHIFT_RESULT, TEMP_SHIFT_INPUT, 12
            //   IntegerInsert      r8, r8, TEMP_SHIFT_RESULT, 64, 0
            // never dereferencing or storing the raw stack address.
            Register? shiftInput = null;
            Register? shiftResult = null;
            for (var i = addrIdx + 1; i < blockInsns.Count; i++)
            {
                var ins = blockInsns[i];
                if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                    return false;
                if (ins is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, Operands: [Register dst, Register src, Immediate { Value: 12 }] }
                    && dst.Number == addrReg.Number && src.Number == addrReg.Number)
                    return true;
                if (shiftInput == null && ins is { OpCode: OpCode.IntegerExtract, Operands: [Register extDst, Register extSrc, Immediate { Value: 64 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }
                    && extSrc.Number == addrReg.Number)
                {
                    shiftInput = extDst;
                    continue;
                }
                if (shiftInput != null && shiftResult == null
                    && ins is { OpCode: OpCode.ShiftRightUnsigned, Operands: [Register shDst, Register shSrc, Immediate { Value: 12 }] }
                    && shSrc.Number == shiftInput.Value.Number)
                {
                    shiftResult = shDst;
                    continue;
                }
                if (shiftResult != null
                    && ins is { OpCode: OpCode.IntegerInsert, Operands: [Register insDst, Register insPrev, Register insVal, Immediate { Value: 64 }, Immediate { Value: 0 }] }
                    && insDst.Number == addrReg.Number && insPrev.Number == addrReg.Number && insVal.Number == shiftResult.Value.Number)
                    return true;
                // Any other read or write of addrReg or shiftInput disqualifies it.
                if (ins.Destination is Register d && d.Number == addrReg.Number) return false;
                foreach (var op in ins.Operands)
                {
                    if (op is Register r && (r.Number == addrReg.Number || (shiftInput != null && r.Number == shiftInput.Value.Number)))
                        return false;
                    if (op is MemoryOperand m && ((m.Base is Register mb && mb.Number == addrReg.Number) || (m.Index is Register mi && mi.Number == addrReg.Number)))
                        return false;
                    if (op is AddressOf { Target: MemoryOperand am } && ((am.Base is Register ab && ab.Number == addrReg.Number) || (am.Index is Register ai && ai.Number == addrReg.Number)))
                        return false;
                }
            }
            return false;
        }

        static bool IsZeroVectorRegInBlock(List<Instruction> insns, int beforeIdx, IOperand op)
        {
            if (op is not Register reg) return false;
            for (var k = beforeIdx - 1; k >= 0; k--)
            {
                var p = insns[k];
                if (p.IsCall || p.OpCode is OpCode.IndirectCall) return false;
                if (p.Destination is Register dr && dr.Number == reg.Number)
                    return p is { OpCode: OpCode.Move, Operands: [_, VectorZeroLiteral] };
            }
            return false;
        }

        static bool RegisterDeadAfterBlock(Block startBlock, int regNum, bool isVolatileXmm)
        {
            var visited = new HashSet<Block>();
            var stack = new Stack<Block>();
            foreach (var s in startBlock.Successors) stack.Push(s);
            while (stack.Count > 0)
            {
                var b = stack.Pop();
                if (!visited.Add(b)) continue;
                var killed = false;
                foreach (var ins in b.Instructions)
                {
                    if (ins.IsCall || ins.OpCode == OpCode.IndirectCall)
                    {
                        if (isVolatileXmm) { killed = true; break; }
                        return false;
                    }
                    if (ins.OpCode == OpCode.Return) { killed = true; break; }
                    if (ins.Operands.Any(o => o is Register r && r.Number == regNum && !ReferenceEquals(o, ins.Destination)))
                        return false;
                    if (ins.Destination is Register dr && dr.Number == regNum) { killed = true; break; }
                }
                if (!killed)
                    foreach (var s in b.Successors) stack.Push(s);
            }
            return true;
        }

        static bool StackWindowDeadAfter(Block startBlock, int fromIdx, int start, long end)
        {
            for (var i = fromIdx; i < startBlock.Instructions.Count; i++)
            {
                var st = CheckInstruction(startBlock.Instructions[i], start, end);
                if (st == -1) return false;
                if (st == 1) return true;
            }
            var visited = new HashSet<Block>();
            var stack = new Stack<Block>();
            foreach (var s in startBlock.Successors) stack.Push(s);
            while (stack.Count > 0)
            {
                var b = stack.Pop();
                if (!visited.Add(b)) continue;
                var killed = false;
                foreach (var ins in b.Instructions)
                {
                    var st = CheckInstruction(ins, start, end);
                    if (st == -1) return false;
                    if (st == 1) { killed = true; break; }
                }
                if (!killed)
                    foreach (var s in b.Successors) stack.Push(s);
            }
            return true;

            // -1 = reads overlapping bytes, 1 = fully overwrites [start..end) or returns, 0 = neither
            static int CheckInstruction(Instruction ins, int s, long e)
            {
                if (ins.OpCode == OpCode.Return) return 1;
                for (var oi = 0; oi < ins.Operands.Count; oi++)
                {
                    var op = ins.Operands[oi];
                    if (op is StackOffset slot)
                    {
                        var sw = System.Math.Max(1, slot.WidthBits / 8);
                        if (slot.Offset < e && (long)slot.Offset + sw > s)
                        {
                            if (oi == 0 && ins.OpCode == OpCode.Move)
                            {
                                if (slot.Offset <= s && (long)slot.Offset + sw >= e) return 1;
                                continue;
                            }
                            return -1;
                        }
                    }
                }
                return 0;
            }
        }
    }

    // Flow-sensitive frame-pointer alias resolution: tracks `mov reg, rsp` and
    // entry-prologue `lea rbp, [rsp + disp]` (e.g. `lea rbp, [rsp - 1F8h]`), preserves
    // Win64 callee-saved frame pointers across calls, kills on reassignment (e.g. epilogue
    // `pop rbp`), and rewrites frame-relative memory accesses and address computations into StackOffsets.
    private void ResolveFrameAliases(ISILControlFlowGraph graph)
    {
        // Fast skip: only methods that establish a frame pointer (`mov reg, rsp` or prologue `lea rbp, [rsp + disp]`).
        var entrySuccessors = graph.EntryBlock.Successors;
        var hasFrameSetup = entrySuccessors.Any(b => b.Instructions.Any(i =>
            i is { OpCode: OpCode.Move, Operands: [Register, Register { Name: "rsp" }] }
            || i is { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" }, AddressOf { Target: StackOffset }] }))
            || graph.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [Register, Register { Name: "rsp" }] });
        if (!hasFrameSetup)
            return;

        var entrySet = new HashSet<Block>(entrySuccessors);
        // Standard Kildall forward must-dataflow: unvisited blocks are TOP (absent from `outputs`),
        // not BOTTOM (`{}`), so loop-invariant frame pointers (`lea rbp, [rsp-disp]`) survive loop headers.
        var outputs = new Dictionary<Block, Dictionary<string, int>>
        {
            [graph.EntryBlock] = new Dictionary<string, int>(),
        };
        var queue = new Queue<Block>();
        var queued = new HashSet<Block>();
        foreach (var succ in entrySuccessors)
            if (queued.Add(succ)) queue.Enqueue(succ);
        var visits = 0;

        while (queue.Count > 0)
        {
            if (++visits > 50000) return;
            var block = queue.Dequeue();
            queued.Remove(block);

            var state = ComputeBlockEntryState(graph, block, outputs);
            var isEntry = entrySet.Contains(block);

            foreach (var instruction in block.Instructions)
                StepFrameState(instruction, state, isEntry);

            if (outputs.TryGetValue(block, out var prev)
                && state.Count == prev.Count && state.All(p => prev.TryGetValue(p.Key, out var v) && v == p.Value))
                continue;
            outputs[block] = state;
            foreach (var succ in block.Successors)
                if (queued.Add(succ)) queue.Enqueue(succ);
        }

        // Single linear pass to rewrite frame-relative accesses using converged block entry states.
        foreach (var block in graph.Blocks)
        {
            var state = ComputeBlockEntryState(graph, block, outputs);
            var isEntry = entrySet.Contains(block);

            foreach (var instruction in block.Instructions)
            {
                if (state.Count > 0 && _instructionState.TryGetValue(instruction, out var stackState))
                {
                    if (instruction is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [Register addrDst, Register frameSrc, Immediate disp] }
                        && state.TryGetValue(frameSrc.Name, out var addBase)
                        && addrDst.Name != "rsp")
                    {
                        var delta = instruction.OpCode == OpCode.Add ? disp.Value : -disp.Value;
                        var relOff = addBase + delta - stackState.Size;
                        if (relOff is >= int.MinValue and <= int.MaxValue)
                        {
                            instruction.OpCode = OpCode.Move;
                            instruction.SetOperands(addrDst, new AddressOf(new StackOffset((int)relOff)));
                            StepFrameState(instruction, state, isEntry);
                            continue;
                        }
                    }

                    if (instruction is { OpCode: OpCode.Move, Operands: [Register copyDst, Register copySrc] }
                        && copyDst.Name is "rax" or "rcx" or "rdx" or "r8" or "r9" or "r10" or "r11"
                        && state.TryGetValue(copySrc.Name, out var copyBase))
                    {
                        var relOff = (long)copyBase - stackState.Size;
                        if (relOff is >= int.MinValue and <= int.MaxValue)
                        {
                            instruction.SetOperand(1, new AddressOf(new StackOffset((int)relOff)));
                            StepFrameState(instruction, state, isEntry);
                            continue;
                        }
                    }

                    for (var i = 0; i < instruction.Operands.Count; i++)
                    {
                        if (instruction.Operands[i] is not MemoryOperand { Index: null, Scale: 0, Base: Register frameBase } memory)
                            continue;

                        if (!state.TryGetValue(frameBase.Name, out var frameOffset))
                            continue;

                        instruction.SetOperand(i, new StackOffset((int)(frameOffset + memory.Addend - stackState.Size))
                        {
                            WidthBits = memory.WidthBits, RequiredAlignment = memory.RequiredAlignment,
                            IsFloatingPoint = memory.IsFloatingPoint, SignExtend = memory.SignExtend, ClearUpper32 = memory.ClearUpper32,
                        });
                    }
                }

                StepFrameState(instruction, state, isEntry);
            }
        }

        // Remove dead prologue frame-pointer setup instructions (`lea rbp, [rsp-disp]` -> `Move rbp, &stack[...]`
        // and `mov rax, rsp` -> `Move rax, rsp`) whose register has zero remaining reachable reads after all
        // frame-relative accesses were rewritten, preventing false escape checks in NativeStackCallArguments/ValueArguments.
        foreach (var entryBlock in entrySuccessors)
        {
            for (var idx = 0; idx < entryBlock.Instructions.Count; idx++)
            {
                var setup = entryBlock.Instructions[idx];
                Register? setupReg = setup switch
                {
                    { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" } rbpReg, AddressOf { Target: StackOffset }] } => rbpReg,
                    { OpCode: OpCode.Move, Operands: [Register { Name: "rax" } fpReg, Register { Name: "rsp" }] } => fpReg,
                    _ => null,
                };
                if (setupReg == null)
                    continue;
                if (!HasReachableRegisterRead(entryBlock, idx + 1, setupReg.Value.Number, setupReg.Value.Name))
                {
                    setup.OpCode = OpCode.Nop;
                    setup.SetOperands();
                }
            }
        }

        static bool HasReachableRegisterRead(Block startBlock, int fromIdx, int regNum, string regName)
        {
            for (var i = fromIdx; i < startBlock.Instructions.Count; i++)
            {
                var status = CheckRegUsage(startBlock.Instructions[i], regNum, regName);
                if (status == 1) return true;
                if (status == -1) return false;
            }
            var seen = new HashSet<Block>();
            var stack = new Stack<Block>();
            foreach (var s in startBlock.Successors) stack.Push(s);
            while (stack.Count > 0)
            {
                var b = stack.Pop();
                if (!seen.Add(b)) continue;
                var killed = false;
                foreach (var ins in b.Instructions)
                {
                    var status = CheckRegUsage(ins, regNum, regName);
                    if (status == 1) return true;
                    if (status == -1) { killed = true; break; }
                }
                if (!killed)
                    foreach (var s in b.Successors) stack.Push(s);
            }
            return false;

            // 1 = reads reg (or unknown/NotImplemented mentioning reg), -1 = overwrites reg or returns, 0 = neither
            static int CheckRegUsage(Instruction ins, int reg, string name)
            {
                if (ins.OpCode == OpCode.Nop) return 0;
                if (ins.OpCode == OpCode.Invalid) return 1;
                if (ins.OpCode == OpCode.NotImplemented)
                    return NotImplementedMayReadRegister(ins, name) ? 1 : 0;
                if (ins.OpCode == OpCode.Return) return -1;
                for (var oi = 0; oi < ins.Operands.Count; oi++)
                {
                    var op = ins.Operands[oi];
                    if (oi == 0 && ReferenceEquals(op, ins.Destination)) continue;
                    if (MentionsReg(op, reg)) return 1;
                }
                if (ins.Destination is Register dst && dst.Number == reg) return -1;
                return 0;
            }

            static bool NotImplementedMayReadRegister(Instruction ins, string name)
            {
                if (ins.Operands.Count == 0 || ins.Operands[0] is not StringLiteral { Value: { } text })
                    return true;
                string[] aliases = name switch
                {
                    "rbp" => ["rbp", "ebp", "bpl", "bp", "leave", "enter"],
                    "rax" => ["rax", "eax", "ax", "al", "ah"],
                    "rbx" => ["rbx", "ebx", "bx", "bl", "bh"],
                    "rcx" => ["rcx", "ecx", "cx", "cl", "ch"],
                    "rdx" => ["rdx", "edx", "dx", "dl", "dh"],
                    "rsi" => ["rsi", "esi", "si", "sil"],
                    "rdi" => ["rdi", "edi", "di", "dil"],
                    "r8" or "r9" or "r10" or "r11" or "r12" or "r13" or "r14" or "r15" => [name],
                    _ => [],
                };
                if (aliases.Length == 0) return true;
                foreach (var alias in aliases)
                {
                    var pos = 0;
                    while ((pos = text.IndexOf(alias, pos, System.StringComparison.OrdinalIgnoreCase)) >= 0)
                    {
                        var beforeOk = pos == 0 || !char.IsLetterOrDigit(text[pos - 1]);
                        var afterIdx = pos + alias.Length;
                        var afterOk = afterIdx >= text.Length || (!char.IsLetterOrDigit(text[afterIdx]) && !(name.Length >= 2 && name[0] == 'r' && char.IsDigit(name[1]) && text[afterIdx] is 'd' or 'w' or 'b'));
                        if (name is "r8" or "r9" or "r10" or "r11" or "r12" or "r13" or "r14" or "r15")
                            afterOk = afterIdx >= text.Length || !char.IsDigit(text[afterIdx]);
                        if (beforeOk && afterOk) return true;
                        pos++;
                    }
                }
                return false;
            }

            static bool MentionsReg(IOperand op, int reg) => op switch
            {
                Register r => r.Number == reg,
                AddressOf a => MentionsReg(a.Target, reg),
                MemoryOperand m => (m.Base != null && MentionsReg(m.Base, reg)) || (m.Index != null && MentionsReg(m.Index, reg)),
                _ => false,
            };
        }

        static Dictionary<string, int> ComputeBlockEntryState(ISILControlFlowGraph g, Block blk, Dictionary<Block, Dictionary<string, int>> outs)
        {
            if (blk == g.EntryBlock || blk.Predecessors.Count == 0)
                return new Dictionary<string, int>();
            Dictionary<string, int>? s = null;
            for (var p = 0; p < blk.Predecessors.Count; p++)
            {
                if (!outs.TryGetValue(blk.Predecessors[p], out var predOut))
                    continue;
                if (s == null)
                {
                    if (predOut.Count == 0) return new Dictionary<string, int>();
                    s = new Dictionary<string, int>(predOut);
                }
                else
                {
                    foreach (var pair in s.ToArray())
                        if (!predOut.TryGetValue(pair.Key, out var val) || val != pair.Value)
                            s.Remove(pair.Key);
                    if (s.Count == 0) return s;
                }
            }
            return s ?? new Dictionary<string, int>();
        }

        void StepFrameState(Instruction instruction, Dictionary<string, int> state, bool isEntry)
        {
            int? newFrameOffset = null;
            if (instruction is { OpCode: OpCode.Move, Operands: [Register, Register { Name: "rsp" }] }
                && _instructionState.TryGetValue(instruction, out var atCopy))
            {
                newFrameOffset = atCopy.Size;
            }
            else if (isEntry && instruction is { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" }, AddressOf { Target: StackOffset leaSlot }] }
                && _instructionState.TryGetValue(instruction, out var atLea))
            {
                newFrameOffset = atLea.Size + leaSlot.Offset;
            }
            else if (instruction is { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" }, Register srcReg] }
                && state.TryGetValue(srcReg.Name, out var copiedOff))
            {
                newFrameOffset = copiedOff;
            }

            if (instruction.Destination is Register written)
            {
                state.Remove(written.Name);
                if (newFrameOffset is { } off)
                    state[written.Name] = off;
            }

            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
            {
                foreach (var vol in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                    state.Remove(vol);
            }
        }
    }

    private static bool TryGetFrameSetup(Instruction instruction, int currentStackSize, out string aliasName, out int frameOffset)
    {
        aliasName = "";
        frameOffset = 0;

        switch (instruction)
        {
            case { OpCode: OpCode.Move, Operands: [Register destination, Register { Name: "rsp" or "esp" or "SP" }] }:
                aliasName = destination.Name;
                frameOffset = currentStackSize;
                return true;
            case { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" or "ebp" or "X29" or "FP" } destination, AddressOf { Target: StackOffset slot }] }:
                aliasName = destination.Name;
                frameOffset = currentStackSize + slot.Offset;
                return true;
            case { OpCode: OpCode.Add, Operands: [Register { Name: "rbp" or "ebp" or "X29" or "FP" } destination, Register { Name: "rsp" or "esp" or "SP" }, Immediate delta] }:
                aliasName = destination.Name;
                frameOffset = currentStackSize + (int)delta.Value;
                return true;
            case { OpCode: OpCode.Subtract, Operands: [Register { Name: "rbp" or "ebp" or "X29" or "FP" } destination, Register { Name: "rsp" or "esp" or "SP" }, Immediate delta] }:
                aliasName = destination.Name;
                frameOffset = currentStackSize - (int)delta.Value;
                return true;
            default:
                return false;
        }
    }

    private void CorrectOffsets(ISILControlFlowGraph graph)
    {
        foreach (var block in graph.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction is { OpCode: OpCode.ShiftStack })
                {
                    // Nop the shift stack instruction
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    continue;
                }

                int? state = null;

                // Correct offset for stack operands.
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    var op = instruction.Operands[i];

                    var slot = op switch
                    {
                        StackOffset direct => direct,
                        AddressOf { Target: StackOffset addressed } => addressed,
                        _ => (StackOffset?)null
                    };

                    if (slot is { } offset)
                    {
                        // This can only be done before modifying any of the instruction operands,
                        // as doing so will make the dictionary lookup impossible.
                        state ??= _instructionState[instruction].Size;

                        var actual = offset;
                        actual.Offset += state.Value;
                        instruction.SetOperand(i, op is AddressOf ? new AddressOf(actual) : actual);
                    }
                }
            }
        }
    }

    private void TraverseGraph(Block initialBlock)
    {
        var worklist = new Stack<Block>();
        worklist.Push(initialBlock);
        var totalVisits = 0;

        while (worklist.Count > 0)
        {
            var block = worklist.Pop();

            var incomingState = _inComingState[block];
            var currentState = incomingState.Copy();

            foreach (var instruction in block.Instructions)
            {
                _instructionState[instruction] = currentState;

                if (instruction.OpCode == OpCode.ShiftStack)
                {
                    var offset = (int)((Immediate)instruction.Operands[0]).Value;
                    currentState = currentState.Copy();
                    currentState.Size += offset;
                }
                else if (block.Instructions[^1] == instruction && block.BlockType == BlockType.TailCall)
                {
                    currentState = currentState.Copy();
                    currentState.Size = 0;
                }
            }

            if (block.BlockType == BlockType.TailCall)
                currentState.Size = 0;

            _outGoingState[block] = currentState;

            if (MaxBlockVisitCount != -1 && ++totalVisits > MaxBlockVisitCount)
                throw new DecompilerException($"Stack state not settling! ({totalVisits} blocks already visited)");

            foreach (var successor in block.Successors)
            {
                if (_inComingState.TryGetValue(successor, out var existingState))
                {
                    if (existingState.Size != currentState.Size)
                    {
                        _inComingState[successor] = currentState.Copy();
                        worklist.Push(successor);
                    }
                }
                else
                {
                    _inComingState[successor] = currentState.Copy();
                    worklist.Push(successor);
                }
            }
        }
    }

    private static void ReplaceStackWithRegisters(MethodAnalysisContext method)
    {
        // Keep the physical widths before stack operands become untyped locals.
        // A later managed-reference storage proof must reject partial or
        // overlapping accesses, even when a zero initializer inferred Int32.
        var stackAccesses = new Dictionary<string, List<StackOffset>>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        foreach (var slot in instruction.Operands.OfType<StackOffset>())
        {
            var name = NameForSlot(slot);
            if (!stackAccesses.TryGetValue(name, out var accesses)) stackAccesses[name] = accesses = [];
            accesses.Add(slot);
        }
        method.PutExtraData(StackSlotAccessesKey, stackAccesses);

        // A local holds a scalar value, while a native stack load consumes only
        // its access-width bits. In particular MOVZX and dword loads must not
        // inherit the sign or high bits of the value saved in the slot.
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [Register destination,
                StackOffset { WidthBits: 8 or 16 or 32, IsFloatingPoint: false } loaded] }) continue;
            instruction.OpCode = OpCode.IntegerExtract;
            instruction.SetOperands(destination, new Register(null, NameForSlot(loaded)),
                new Immediate(loaded.WidthBits), new Immediate(0), new Immediate(loaded.SignExtend ? 1 : 0));
            if (loaded.SignExtend && loaded.ClearUpper32)
                block.Instructions.Insert(block.Instructions.IndexOf(instruction) + 1,
                    new Instruction(instruction.Index, OpCode.IntegerInsert, destination, destination, destination,
                        new Immediate(32), new Immediate(0)));
        }

        // Replace stack offset operands
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is StackOffset offset)
                    instruction.SetOperand(i, new Register(null, NameForSlot(offset)));

                if (operand is AddressOf { Target: StackOffset addressed })
                    instruction.SetOperand(i, new AddressOf(new Register(null, NameForSlot(addressed))));
            }
        }

        // Replace params
        for (var i = 0; i < method.ParameterOperands.Count; i++)
        {
            var parameter = method.ParameterOperands[i];

            if (parameter is StackOffset offset)
                method.ParameterOperands[i] = new Register(null, NameForSlot(offset));
        }
    }

    private static string NameForSlot(StackOffset offset) => offset.Offset < 0 ? $"stack_-{-offset.Offset:X}" : $"stack_{offset.Offset:X}";
}
