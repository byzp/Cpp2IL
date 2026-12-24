using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public class StackAnalyzer
{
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
        analyzer.CorrectOffsets(graph);
        NativeFakeBoxRecovery.Bind(method);
        NativeZeroVectorStackWrites.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        NativeSmallReferenceStackValues.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        NativeStackValueArguments.Bind(method);
        NativeStackReturnBuffers.Bind(method);
        NativeStackByRefLocals.Bind(method);
        ForwardPrivatePackedStackCopies(method);
        NativeScalarStackStorage.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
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

                // Collect non-overlapping scalar writes covering [start .. end) before loadIdx in the same call-free segment.
                // Also support a base 128-bit zero store covering remaining/padding bytes alongside >=1 scalar write
                // (e.g. inlined `Nullable<TimeSpan>(value)`: `movups [rsp+20h], zero128; mov [rsp+28h], rbx; mov byte [rsp+20h], 1`).
                var covered = new bool[widthBytes];
                var writes = new List<(int Idx, Instruction Ins, int RelOff, int WidthBits, bool IsFp, IOperand Value)>();
                Instruction? baseZero128 = null;
                for (var k = loadIdx - 1; k >= 0; k--)
                {
                    var prev = insns[k];
                    if (prev.IsCall || prev.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                        break;
                    if (prev is { OpCode: OpCode.Move, Operands: [StackOffset ws, var wval] }
                        && ws.Offset >= start && ws.Offset < end)
                    {
                        if (ws.Offset == start && ws.WidthBits == packSlot.WidthBits && widthBytes == 16
                            && (wval is VectorZeroLiteral || IsZeroVectorRegInBlock(insns, k, wval)))
                        {
                            baseZero128 = prev;
                            for (var b = 0; b < widthBytes; b++) covered[b] = true;
                            break;
                        }
                        if (ws.WidthBits is not (8 or 16 or 32 or 64)) break;
                        var rel = ws.Offset - start;
                        var wb = ws.WidthBits / 8;
                        if (rel + wb > widthBytes) break;
                        var alreadyCovered = false;
                        for (var b = rel; b < rel + wb; b++) if (covered[b]) { alreadyCovered = true; break; }
                        if (alreadyCovered) continue;
                        for (var b = rel; b < rel + wb; b++) covered[b] = true;
                        writes.Add((k, prev, rel, ws.WidthBits, ws.IsFloatingPoint, wval));
                        if (covered.All(x => x)) break;
                    }
                    else if (prev.Operands.Any(o => o is StackOffset so && so.Offset < end && (long)so.Offset + System.Math.Max(1, so.WidthBits / 8) > start))
                    {
                        break;
                    }
                }
                if ((baseZero128 == null ? writes.Count < 2 : writes.Count < 1) || !covered.All(x => x)) continue;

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
                        if (cur is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: Register, Index: null, Scale: 0, IsLocalStorage: false } dm, Register sr] }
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

                // Verify [start .. end) never escapes via AddressOf anywhere in the CFG, is never read after
                // loadIdx in this block before being overwritten, and is never read before being overwritten in any successor.
                var hasAddressEscape = false;
                foreach (var ins in graph.Instructions)
                {
                    foreach (var op in ins.Operands)
                    {
                        if (op is AddressOf { Target: StackOffset ao } && ao.Offset < end && (long)ao.Offset + 1 > start)
                        { hasAddressEscape = true; break; }
                    }
                    if (hasAddressEscape) break;
                }
                if (hasAddressEscape) continue;

                // Ensure no instruction in `block` between writes[min] and loadIdx reads [start..end) outside writes/loadIdx,
                // and no instruction after loadIdx reads [start..end) before a full overwrite.
                if (!StackWindowDeadAfter(block, loadIdx + 1, start, end)) continue;

                // Rewrite: snapshot each scalar write at its original point, nop the wide load (and baseZero128),
                // and unpack the wide destination store into optional 128-bit zero-init + exact constituent scalar stores!
                writes.Sort((a, b) => a.RelOff.CompareTo(b.RelOff));
                var storeIns = insns[storeIdx];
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
                    w.Ins.SetOperand(0, snap);
                    IOperand subDst = dstStackSlot is { } ds
                        ? new StackOffset(ds.Offset + w.RelOff) { WidthBits = w.WidthBits, IsFloatingPoint = w.IsFp }
                        : new MemoryOperand(dstMem.Base, addend: dstMem.Addend + w.RelOff) { WidthBits = w.WidthBits, IsFloatingPoint = w.IsFp };
                    unpacked.Add(new Instruction(storeIns.Index, OpCode.Move, subDst, snap));
                }
                insns[loadIdx].OpCode = OpCode.Nop;
                insns[loadIdx].SetOperands();
                storeIns.OpCode = OpCode.Nop;
                storeIns.SetOperands();
                insns.InsertRange(storeIdx + 1, unpacked);
                loadIdx = storeIdx + unpacked.Count;
            }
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

        // Remove dead prologue frame-pointer setup instructions (`lea rbp, [rsp-disp]` -> `Move rbp, &stack[...]`)
        // whose `rbp` value has zero remaining reachable reads after all frame-relative accesses were rewritten,
        // preventing mid-frame bias offsets from triggering false escape checks inside struct value-argument regions.
        foreach (var entryBlock in entrySuccessors)
        {
            for (var idx = 0; idx < entryBlock.Instructions.Count; idx++)
            {
                var setup = entryBlock.Instructions[idx];
                if (setup is not { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" } rbpReg, AddressOf { Target: StackOffset }] })
                    continue;
                if (!HasReachableRegisterRead(entryBlock, idx + 1, rbpReg.Number))
                {
                    setup.OpCode = OpCode.Nop;
                    setup.SetOperands();
                }
            }
        }

        static bool HasReachableRegisterRead(Block startBlock, int fromIdx, int regNum)
        {
            for (var i = fromIdx; i < startBlock.Instructions.Count; i++)
            {
                var status = CheckRegUsage(startBlock.Instructions[i], regNum);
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
                    var status = CheckRegUsage(ins, regNum);
                    if (status == 1) return true;
                    if (status == -1) { killed = true; break; }
                }
                if (!killed)
                    foreach (var s in b.Successors) stack.Push(s);
            }
            return false;

            // 1 = reads reg (or unknown/NotImplemented), -1 = overwrites reg or returns, 0 = neither
            static int CheckRegUsage(Instruction ins, int reg)
            {
                if (ins.OpCode == OpCode.Nop) return 0;
                if (ins.OpCode is OpCode.Invalid or OpCode.NotImplemented) return 1;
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

    // Traverse the graph and calculate the stack state for each block and instruction
    private void TraverseGraph(Block initialBlock, int initialVisitedBlockCount = 0)
    {
        var blockLevelState = new Stack<(Block, int)>();
        blockLevelState.Push((initialBlock, initialVisitedBlockCount));

        while (blockLevelState.Count > 0)
        {
            var (block, visitedBlockCount) = blockLevelState.Pop();

            // Copy current state
            var incomingState = _inComingState[block];
            var currentState = incomingState.Copy();

            // Process instructions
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
                    // Tail calls clear stack
                    currentState = currentState.Copy();
                    currentState.Size = 0;
                }
            }

            // Tail calls clear stack
            if (block.BlockType == BlockType.TailCall)
                currentState.Size = 0;

            _outGoingState[block] = currentState;

            visitedBlockCount++;

            if (MaxBlockVisitCount != -1 && visitedBlockCount > MaxBlockVisitCount)
                throw new DecompilerException($"Stack state not settling! ({visitedBlockCount} blocks already visited)");

            // Visit successors
            foreach (var successor in block.Successors)
            {
                // Already visited
                if (_inComingState.TryGetValue(successor, out var existingState))
                {
                    if (existingState.Size != currentState.Size)
                    {
                        _inComingState[successor] = currentState.Copy();
                        blockLevelState.Push((successor, visitedBlockCount + 1));
                    }
                }
                else
                {
                    // Set incoming delta and add to queue
                    _inComingState[successor] = currentState.Copy();
                    blockLevelState.Push((successor, visitedBlockCount + 1));
                }
            }
        }
    }

    private static void ReplaceStackWithRegisters(MethodAnalysisContext method)
    {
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
        var instructions = method.ControlFlowGraph!.Instructions;

        // Replace stack offset operands
        foreach (var instruction in instructions)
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
