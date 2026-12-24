using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Recovers MSVC's straight-line 4-float `shufps` + `movss` struct-packing sequences
// (e.g. UnityEngine.Rect, UnityEngine.Color, Vector4, Quaternion) into exact 32-bit
// scalar float captures and stores, without reading dead/uninitialized source lanes
// and without requiring every unrelated XMM instruction in the method to be scalar.
internal static class X86LocalFloat4Pack
{
    private enum LaneKind { Dead, Zero, InitScalar, Mem32, CapturedReg }

    private readonly record struct Lane(LaneKind Kind, int SourceIndex, int LaneOffset, ISIL.Register? SnapReg);

    internal static Dictionary<int, List<ISIL.Instruction>> Find(
        IReadOnlyList<Instruction> body,
        MethodAnalysisContext context,
        Func<Instruction, int, ISIL.IOperand> convertOperand,
        Func<Instruction, int, ISIL.IOperand> convertScalarFloatOperand,
        out HashSet<int> lane0OnlyStarts,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches = null,
        ISet<int>? nonReturningCalls = null)
    {
        var result = new Dictionary<int, List<ISIL.Instruction>>();
        lane0OnlyStarts = [];
        if (body.Count == 0 || body.Count > 32768
            || !body.Any(ins => ins.Mnemonic is Mnemonic.Shufps or Mnemonic.Mulps or Mnemonic.Addps or Mnemonic.Subps or Mnemonic.Divps))
            return result;

        var byIp = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++) byIp[body[i].IP] = i;
        var branchTargets = new HashSet<int>();
        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && ins.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                && byIp.TryGetValue(ins.NearBranchTarget, out var t))
                branchTargets.Add(t);
        }
        if (dispatches != null)
            foreach (var d in dispatches.Values)
                foreach (var tip in d.Targets.Append(d.DefaultTarget))
                    if (byIp.TryGetValue(tip, out var t)) branchTargets.Add(t);

        var isWin64 = context.AppContext.Binary is PE { is32Bit: false };
        var regInputs = isWin64 ? X86RegisterInputs.ForApplication(context.AppContext) : null;
        var info = new InstructionInfoFactory();
        var claimed = new HashSet<int>();
        var snapCount = 0;

        for (var start = 0; start < body.Count; start++)
        {
            if (claimed.Contains(start)) continue;
            var first = body[start];
            if (first.IsInvalid || first.SegmentPrefix is Register.FS or Register.GS) continue;

            Register packReg;
            Lane[] lanes;
            var isMemLoadStart = false;
            var isScalarShuffleStart = false;
            var shufCount = 0;

            if (first.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                && first.Op0Kind == OpKind.Register && first.Op0Register.GetSize() == 16
                && first.Op1Kind == OpKind.Memory && first.MemorySize.GetSize() == 16
                && first.MemoryIndex == Register.None && first.MemoryBase != Register.None)
            {
                packReg = first.Op0Register.GetFullRegister();
                lanes =
                [
                    new Lane(LaneKind.Mem32, start, 0, null),
                    new Lane(LaneKind.Mem32, start, 4, null),
                    new Lane(LaneKind.Mem32, start, 8, null),
                    new Lane(LaneKind.Mem32, start, 12, null),
                ];
                isMemLoadStart = true;
            }
            else if (first.Mnemonic is Mnemonic.Movsd or Mnemonic.Movq
                && first.Op0Kind == OpKind.Register && first.Op0Register.GetSize() == 16
                && first.Op1Kind == OpKind.Memory && first.MemorySize.GetSize() == 8
                && first.MemoryIndex == Register.None && first.MemoryBase != Register.None)
            {
                // `movsd/movq xmm, m64` loads 2 single lanes and zero-extends lanes 2..3.
                packReg = first.Op0Register.GetFullRegister();
                var zeroLane = new Lane(LaneKind.Zero, start, 0, null);
                lanes =
                [
                    new Lane(LaneKind.Mem32, start, 0, null),
                    new Lane(LaneKind.Mem32, start, 4, null),
                    zeroLane,
                    zeroLane,
                ];
                isMemLoadStart = true;
            }
            else if (first.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && first.Op0Kind == OpKind.Register && first.Op1Kind == OpKind.Register
                && first.Op0Register == first.Op1Register && first.Op0Register.GetSize() == 16)
            {
                packReg = first.Op0Register.GetFullRegister();
                var zeroLane = new Lane(LaneKind.Zero, start, 0, null);
                lanes = [zeroLane, zeroLane, zeroLane, zeroLane];
            }
            else if (first.Mnemonic == Mnemonic.Shufps
                && first.Op0Kind == OpKind.Register && first.Op1Kind == OpKind.Register
                && first.Op0Register == first.Op1Register && first.Op0Register.GetSize() == 16)
            {
                // Starts with an existing scalar float in lane 0 of packReg (e.g. `shufps xmm6, xmm6, 0E1h`).
                packReg = first.Op0Register.GetFullRegister();
                var initSnap = new ISIL.Register(null, "TEMP_FLOAT4_INIT_" + ++snapCount);
                var initLane = new Lane(LaneKind.InitScalar, start, 0, initSnap);
                var dead = new Lane(LaneKind.Dead, -1, 0, null);
                var pre = new[] { initLane, dead, dead, dead };
                var imm = first.Immediate8;
                lanes = [pre[imm & 3], pre[(imm >> 2) & 3], pre[(imm >> 4) & 3], pre[(imm >> 6) & 3]];
                isScalarShuffleStart = true;
                shufCount = 1;
            }
            else
            {
                continue;
            }

            var chainSteps = new List<(int Index, Lane? CaptureLane)>();
            if (isScalarShuffleStart) chainSteps.Add((start, null));
            var stores = new List<(int Index, int LaneCount)>();
            var endIdx = start;
            var valid = true;

            for (var cur = start + 1; cur < body.Count; cur++)
            {
                if (branchTargets.Contains(cur) || claimed.Contains(cur)) { valid = stores.Count > 0; break; }
                var ins = body[cur];
                if (ins.IsInvalid || ins.SegmentPrefix is Register.FS or Register.GS) { valid = false; break; }

                // Check if `ins` touches `packReg`.
                var usedRegs = info.GetInfo(ins).GetUsedRegisters().Where(u => u.Register.GetFullRegister() == packReg).ToArray();
                if (usedRegs.Length == 0)
                {
                    if (ins.FlowControl != FlowControl.Next) { valid = stores.Count > 0; break; }
                    // For memory-load start, ensure base register isn't modified and no store aliases `[memBase + disp]` before we capture.
                    if (isMemLoadStart && (ins.MemoryBase == first.MemoryBase || ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == first.MemoryBase.GetFullRegister()))
                    {
                        if (ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == first.MemoryBase.GetFullRegister())
                        { valid = stores.Count > 0; break; }
                    }
                    continue;
                }

                // Store of packed 128-bit vector (4 lanes) or 64-bit float pair (2 lanes) to memory.
                var storeLaneCount = ins.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                    && ins.Op0Kind == OpKind.Memory && ins.MemorySize.GetSize() == 16
                    && ins.MemoryIndex == Register.None && ins.MemoryBase != Register.None
                    && ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == packReg
                    ? 4
                    : ins.Mnemonic is Mnemonic.Movsd or Mnemonic.Movq
                        && ins.Op0Kind == OpKind.Memory && ins.MemorySize.GetSize() == 8
                        && ins.MemoryIndex == Register.None && ins.MemoryBase != Register.None
                        && ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == packReg
                        ? 2
                        : 0;
                if (storeLaneCount > 0)
                {
                    if (shufCount == 0 || lanes.Take(storeLaneCount).Any(l => l.Kind == LaneKind.Dead)) { valid = false; break; }
                    stores.Add((cur, storeLaneCount));
                    endIdx = cur;
                    continue;
                }

                // If we already emitted store(s) and `packReg` is now completely overwritten or dead, stop!
                if (stores.Count > 0)
                {
                    var onlyWritesFull = usedRegs.All(u => u.Access == OpAccess.Write && u.Register.GetSize() >= 16)
                        || (ins.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                            && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register);
                    if (onlyWritesFull) { endIdx = cur - 1; break; }
                    valid = false;
                    break;
                }

                // Self-shuffle: `shufps packReg, packReg, imm8`
                if (ins.Mnemonic == Mnemonic.Shufps
                    && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                    && ins.Op0Register.GetFullRegister() == packReg && ins.Op1Register.GetFullRegister() == packReg)
                {
                    var imm = ins.Immediate8;
                    lanes = [lanes[imm & 3], lanes[(imm >> 2) & 3], lanes[(imm >> 4) & 3], lanes[(imm >> 6) & 3]];
                    shufCount++;
                    chainSteps.Add((cur, null));
                    continue;
                }

                // Scalar lane-0 insert: `movss packReg, srcReg` (preserves lanes 1..3) or `movss packReg, m32` (zeroes lanes 1..3).
                if (ins.Mnemonic == Mnemonic.Movss
                    && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == packReg
                    && (ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() != packReg
                        || ins.Op1Kind == OpKind.Memory && ins.MemorySize.GetSize() == 4))
                {
                    var snap = new ISIL.Register(null, "TEMP_FLOAT4_LANE_" + ++snapCount);
                    var captured = new Lane(LaneKind.CapturedReg, cur, 0, snap);
                    if (ins.Op1Kind == OpKind.Memory)
                    {
                        var zeroL = new Lane(LaneKind.Zero, cur, 0, null);
                        lanes = [captured, zeroL, zeroL, zeroL];
                    }
                    else
                    {
                        lanes = [captured, lanes[1], lanes[2], lanes[3]];
                    }
                    chainSteps.Add((cur, captured));
                    continue;
                }

                valid = false;
                break;
            }

            if (!valid || shufCount == 0 || stores.Count == 0)
                continue;
            var maxStoreLanes = stores.Max(s => s.LaneCount);
            if (lanes.Take(maxStoreLanes).Any(l => l.Kind == LaneKind.Dead))
                continue;

            // Verify `packReg` is completely dead after the last store across the CFG!
            if (!IsRegisterDeadAfter(body, endIdx, packReg, context, dispatches, nonReturningCalls, byIp, isWin64, regInputs, info))
                continue;

            // Verify no step/store was already claimed.
            var allIndices = new HashSet<int> { start };
            foreach (var s in chainSteps) allIndices.Add(s.Index);
            foreach (var st in stores) allIndices.Add(st.Index);
            if (allIndices.Any(claimed.Contains)) continue;

            // Emit replacements!
            var startRows = new List<ISIL.Instruction>();
            var memLaneSnaps = new Dictionary<int, ISIL.Register>();
            if (isMemLoadStart)
            {
                // Capture ONLY the 32-bit memory lanes that actually survived into the stored lanes!
                foreach (var lane in lanes.Take(maxStoreLanes).Where(l => l.Kind == LaneKind.Mem32).Select(l => l.LaneOffset).Distinct().OrderBy(o => o))
                {
                    var snap = new ISIL.Register(null, "TEMP_FLOAT4_MEM_" + ++snapCount);
                    memLaneSnaps[lane] = snap;
                    var disp = unchecked((long)first.MemoryDisplacement64 + lane);
                    startRows.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move, snap, MakeFloat32Mem(first.MemoryBase, disp)));
                }
            }
            else if (isScalarShuffleStart)
            {
                var initLane = lanes.Take(maxStoreLanes).FirstOrDefault(l => l.Kind == LaneKind.InitScalar);
                if (initLane.SnapReg != null)
                {
                    startRows.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move, initLane.SnapReg,
                        new ISIL.Register(null, X86Utils.GetRegisterName(first.Op0Register))));
                    lane0OnlyStarts.Add(start);
                }
            }
            result[start] = startRows.Count > 0 ? startRows : [new ISIL.Instruction(-1, ISIL.OpCode.Nop)];

            foreach (var (stepIdx, captureLane) in chainSteps)
            {
                if (stepIdx == start) continue;
                if (captureLane is { SnapReg: { } snap })
                {
                    var srcOp = convertScalarFloatOperand(body[stepIdx], 1);
                    result[stepIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.Move, snap, srcOp)];
                }
                else
                {
                    result[stepIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.Nop)];
                }
            }

            // Emit scalar 32-bit float stores at each store site (skipping redundant identical back-to-back stores to same address).
            (Register Base, ulong Disp, int Count)? prevStoreTarget = null;
            foreach (var (stIdx, laneCount) in stores)
            {
                var stIns = body[stIdx];
                if (prevStoreTarget is { } prev && prev.Base == stIns.MemoryBase && prev.Disp == stIns.MemoryDisplacement64 && prev.Count == laneCount)
                {
                    result[stIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.Nop)];
                    continue;
                }
                prevStoreTarget = (stIns.MemoryBase, stIns.MemoryDisplacement64, laneCount);
                var stRows = new List<ISIL.Instruction>(laneCount);
                for (var li = 0; li < laneCount; li++)
                {
                    var lane = lanes[li];
                    ISIL.IOperand laneVal = lane.Kind switch
                    {
                        LaneKind.Zero => new ISIL.FloatLiteral(0f),
                        LaneKind.Mem32 => memLaneSnaps[lane.LaneOffset],
                        _ => lane.SnapReg!,
                    };
                    var dstMem = MakeFloat32Mem(stIns.MemoryBase, unchecked((long)stIns.MemoryDisplacement64 + li * 4));
                    stRows.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move, dstMem, laneVal));
                }
                result[stIdx] = stRows;
            }

            claimed.UnionWith(allIndices);
        }

        // Second pass: recover 4-float packed SIMD arithmetic chains (e.g. `Color * float * float`:
        // `movups xmm1, [base+off]; movss tmp, [src]; shufps tmp, tmp, 0; mulps xmm1, tmp; ...; movups/movdqa [dst], xmm1`),
        // allowing intervening unrelated conditional null-check branches whose taken target never reads `packReg`
        // and dead copies of `packReg` whose destination is dead after the copy.
        RecoverPackedFloat4Arithmetic(body, context, convertScalarFloatOperand, dispatches, nonReturningCalls,
            byIp, branchTargets, isWin64, regInputs, info, claimed, result, ref snapCount);

        return result;
    }

    private static void RecoverPackedFloat4Arithmetic(
        IReadOnlyList<Instruction> body,
        MethodAnalysisContext context,
        Func<Instruction, int, ISIL.IOperand> convertScalarFloatOperand,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches,
        ISet<int>? nonReturningCalls,
        Dictionary<ulong, int> byIp,
        HashSet<int> branchTargets,
        bool isWin64,
        X86RegisterInputs? regInputs,
        InstructionInfoFactory info,
        HashSet<int> claimed,
        Dictionary<int, List<ISIL.Instruction>> result,
        ref int snapCount)
    {
        if (!body.Any(ins => ins.Mnemonic is Mnemonic.Mulps or Mnemonic.Addps or Mnemonic.Subps or Mnemonic.Divps))
            return;

        for (var start = 0; start < body.Count; start++)
        {
            if (claimed.Contains(start)) continue;
            var first = body[start];
            if (first.IsInvalid || first.SegmentPrefix is Register.FS or Register.GS) continue;

            Register packReg;
            bool isZeroStart;
            if (first.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                && first.Op0Kind == OpKind.Register && first.Op0Register.GetSize() == 16
                && first.Op1Kind == OpKind.Memory && first.MemorySize.GetSize() == 16
                && first.MemoryIndex == Register.None && first.MemoryBase != Register.None)
            {
                packReg = first.Op0Register.GetFullRegister();
                isZeroStart = false;
            }
            else if (first.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && first.Op0Kind == OpKind.Register && first.Op1Kind == OpKind.Register
                && first.Op0Register == first.Op1Register && first.Op0Register.GetSize() == 16)
            {
                packReg = first.Op0Register.GetFullRegister();
                isZeroStart = true;
            }
            else
            {
                continue;
            }

            // Track broadcast scalar temps: reg -> (movssIdx, shufIdx, scalarReg, usedByPackedOp)
            var broadcasts = new Dictionary<Register, (int MovssIdx, int ShufIdx, ISIL.Register ScalarSnap, bool Consumed)>();
            var pendingMovss = new Dictionary<Register, int>();
            var arithOps = new List<(int OpIdx, ISIL.OpCode Op, ISIL.Register? BroadcastSnap, Instruction? MemIns)>();
            var deadCopies = new List<(int CopyIdx, Register DeadReg)>();
            var stores = new List<int>();
            var consumedBroadcasts = new List<(int MovssIdx, int ShufIdx, Register Reg, ISIL.Register Snap)>();
            var endIdx = start;
            var valid = true;

            for (var cur = start + 1; cur < body.Count; cur++)
            {
                if (branchTargets.Contains(cur) || claimed.Contains(cur)) { valid = stores.Count > 0; break; }
                var ins = body[cur];
                if (ins.IsInvalid || ins.SegmentPrefix is Register.FS or Register.GS) { valid = false; break; }

                // Allow conditional branch inside the chain ONLY when `packReg` and all live broadcasts are dead on the taken target.
                if (ins.FlowControl == FlowControl.ConditionalBranch)
                {
                    if (ins.Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64)
                        || !byIp.TryGetValue(ins.NearBranchTarget, out var takenIdx)
                        || !IsRegisterDeadAt(body, takenIdx, packReg, context, dispatches, nonReturningCalls, byIp, isWin64, regInputs, info))
                    {
                        valid = stores.Count > 0;
                        break;
                    }
                    // Clear unconsumed broadcast tracking across branches to stay conservative.
                    pendingMovss.Clear();
                    broadcasts.Clear();
                    continue;
                }

                if (ins.FlowControl != FlowControl.Next) { valid = stores.Count > 0; break; }

                var usedAll = info.GetInfo(ins).GetUsedRegisters();
                var touchesPack = usedAll.Any(u => u.Register.GetFullRegister() == packReg);

                // Track `movss tmp, src` (scalar load/copy into tmp != packReg) and `shufps tmp, tmp, 0` (4-lane broadcast).
                if (!touchesPack)
                {
                    if (ins.Mnemonic == Mnemonic.Movss
                        && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 16
                        && (ins.Op1Kind == OpKind.Memory && ins.MemorySize.GetSize() == 4
                            || ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() != packReg))
                    {
                        var tmp = ins.Op0Register.GetFullRegister();
                        broadcasts.Remove(tmp);
                        pendingMovss[tmp] = cur;
                        continue;
                    }
                    if (ins.Mnemonic == Mnemonic.Shufps
                        && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                        && ins.Op0Register == ins.Op1Register && ins.Immediate8 == 0
                        && pendingMovss.TryGetValue(ins.Op0Register.GetFullRegister(), out var movssIdx))
                    {
                        var tmp = ins.Op0Register.GetFullRegister();
                        pendingMovss.Remove(tmp);
                        var snap = new ISIL.Register(null, "TEMP_FLOAT4_BCAST_" + ++snapCount);
                        broadcasts[tmp] = (movssIdx, cur, snap, false);
                        continue;
                    }
                    // Any other write to a tracked broadcast/movss register invalidates that tracking entry.
                    foreach (var u in usedAll)
                    {
                        if (u.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        {
                            var full = u.Register.GetFullRegister();
                            pendingMovss.Remove(full);
                            broadcasts.Remove(full);
                        }
                    }
                    continue;
                }

                // Store of 128-bit `packReg` to memory.
                if (ins.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                    && ins.Op0Kind == OpKind.Memory && ins.MemorySize.GetSize() == 16
                    && ins.MemoryIndex == Register.None && ins.MemoryBase != Register.None
                    && ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == packReg)
                {
                    if (arithOps.Count == 0) { valid = false; break; }
                    stores.Add(cur);
                    endIdx = cur;
                    continue;
                }

                // Dead copy `movups/movaps deadReg, packReg` (e.g. speculative copy before a call that doesn't read deadReg).
                if (ins.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                    && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 16
                    && ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == packReg
                    && ins.Op0Register.GetFullRegister() != packReg)
                {
                    var copyDst = ins.Op0Register.GetFullRegister();
                    if (IsRegisterDeadAfter(body, cur, copyDst, context, dispatches, nonReturningCalls, byIp, isWin64, regInputs, info))
                    {
                        deadCopies.Add((cur, copyDst));
                        endIdx = cur;
                        continue;
                    }
                }

                // If we already emitted store(s) and `packReg` is completely overwritten, stop cleanly.
                if (stores.Count > 0)
                {
                    var packUses = usedAll.Where(u => u.Register.GetFullRegister() == packReg).ToArray();
                    var onlyWritesFull = packUses.All(u => u.Access == OpAccess.Write && u.Register.GetSize() >= 16)
                        || (ins.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                            && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register);
                    if (onlyWritesFull) { endIdx = cur - 1; break; }
                    valid = false;
                    break;
                }

                // Packed 4-lane IEEE 754 float arithmetic: `mulps/addps/subps/divps packReg, bcastReg|m128`
                var isilOp = ins.Mnemonic switch
                {
                    Mnemonic.Addps => ISIL.OpCode.Add,
                    Mnemonic.Subps => ISIL.OpCode.Subtract,
                    Mnemonic.Mulps => ISIL.OpCode.Multiply,
                    Mnemonic.Divps => ISIL.OpCode.Divide,
                    _ => ISIL.OpCode.Invalid,
                };
                if (isilOp != ISIL.OpCode.Invalid
                    && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == packReg)
                {
                    if (ins.Op1Kind == OpKind.Register && broadcasts.TryGetValue(ins.Op1Register.GetFullRegister(), out var bc))
                    {
                        var bcReg = ins.Op1Register.GetFullRegister();
                        if (!bc.Consumed)
                        {
                            broadcasts[bcReg] = (bc.MovssIdx, bc.ShufIdx, bc.ScalarSnap, true);
                            consumedBroadcasts.Add((bc.MovssIdx, bc.ShufIdx, bcReg, bc.ScalarSnap));
                        }
                        arithOps.Add((cur, isilOp, bc.ScalarSnap, null));
                        continue;
                    }
                    if (ins.Op1Kind == OpKind.Memory && ins.MemorySize.GetSize() == 16
                        && ins.MemoryIndex == Register.None && ins.MemoryBase != Register.None)
                    {
                        arithOps.Add((cur, isilOp, null, ins));
                        continue;
                    }
                }

                valid = false;
                break;
            }

            if (!valid || arithOps.Count == 0 || stores.Count == 0)
                continue;

            // Verify `packReg` is completely dead after `endIdx` AND every consumed broadcast register is dead after its last use.
            if (!IsRegisterDeadAfter(body, endIdx, packReg, context, dispatches, nonReturningCalls, byIp, isWin64, regInputs, info))
                continue;

            var broadcastsSafe = true;
            foreach (var (_, shufIdx, bcReg, _) in consumedBroadcasts)
            {
                // Find the last arithOp that uses `bcReg`
                var lastUse = shufIdx;
                foreach (var a in arithOps)
                    if (body[a.OpIdx].Op1Kind == OpKind.Register && body[a.OpIdx].Op1Register.GetFullRegister() == bcReg)
                        lastUse = a.OpIdx;
                if (!IsRegisterDeadAfter(body, lastUse, bcReg, context, dispatches, nonReturningCalls, byIp, isWin64, regInputs, info))
                {
                    broadcastsSafe = false;
                    break;
                }
            }
            if (!broadcastsSafe) continue;

            var allIndices = new HashSet<int> { start };
            foreach (var (movssIdx, shufIdx, _, _) in consumedBroadcasts) { allIndices.Add(movssIdx); allIndices.Add(shufIdx); }
            foreach (var a in arithOps) allIndices.Add(a.OpIdx);
            foreach (var (copyIdx, _) in deadCopies) allIndices.Add(copyIdx);
            foreach (var stIdx in stores) allIndices.Add(stIdx);
            if (allIndices.Any(claimed.Contains)) continue;

            // Emit 4 scalar float accumulator registers L0..L3 at `start`.
            var accRegs = new ISIL.Register[4];
            var startRows = new List<ISIL.Instruction>(4);
            for (var li = 0; li < 4; li++)
            {
                accRegs[li] = new ISIL.Register(null, "TEMP_FLOAT4_ACC_" + ++snapCount);
                if (isZeroStart)
                    startRows.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move, accRegs[li], new ISIL.FloatLiteral(0f)));
                else
                    startRows.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move, accRegs[li],
                        MakeFloat32Mem(first.MemoryBase, unchecked((long)first.MemoryDisplacement64 + li * 4))));
            }
            result[start] = startRows;

            foreach (var (movssIdx, shufIdx, _, snap) in consumedBroadcasts)
            {
                var srcOp = convertScalarFloatOperand(body[movssIdx], 1);
                result[movssIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.Move, snap, srcOp)];
                result[shufIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.Nop)];
            }

            foreach (var (opIdx, isilOp, bcastSnap, memIns) in arithOps)
            {
                var rows = new List<ISIL.Instruction>(8);
                for (var li = 0; li < 4; li++)
                {
                    ISIL.IOperand rhs;
                    if (bcastSnap != null)
                    {
                        rhs = bcastSnap;
                    }
                    else
                    {
                        var rhsTmp = new ISIL.Register(null, "TEMP_FLOAT4_RHS_" + ++snapCount);
                        rows.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move, rhsTmp,
                            MakeFloat32Mem(memIns!.Value.MemoryBase, unchecked((long)memIns.Value.MemoryDisplacement64 + li * 4))));
                        rhs = rhsTmp;
                    }
                    rows.Add(new ISIL.Instruction(-1, isilOp, accRegs[li], accRegs[li], rhs));
                }
                result[opIdx] = rows;
            }

            foreach (var (copyIdx, _) in deadCopies)
                result[copyIdx] = [new ISIL.Instruction(-1, ISIL.OpCode.Nop)];

            foreach (var stIdx in stores)
            {
                var stIns = body[stIdx];
                var stRows = new List<ISIL.Instruction>(4);
                for (var li = 0; li < 4; li++)
                    stRows.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move,
                        MakeFloat32Mem(stIns.MemoryBase, unchecked((long)stIns.MemoryDisplacement64 + li * 4)),
                        accRegs[li]));
                result[stIdx] = stRows;
            }

            claimed.UnionWith(allIndices);
        }
    }

    private static bool IsRegisterDeadAt(
        IReadOnlyList<Instruction> body,
        int startIndex,
        Register targetReg,
        MethodAnalysisContext context,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches,
        ISet<int>? nonReturningCalls,
        Dictionary<ulong, int> byIp,
        bool isWin64,
        X86RegisterInputs? regInputs,
        InstructionInfoFactory info)
        => startIndex >= 0 && startIndex < body.Count
            && IsRegisterDeadAfter(body, startIndex - 1, targetReg, context, dispatches, nonReturningCalls, byIp, isWin64, regInputs, info);

    private static ISIL.IOperand MakeFloat32Mem(Register memBase, long disp) =>
        memBase == Register.RSP
            ? new ISIL.StackOffset(checked((int)disp)) { WidthBits = 32, IsFloatingPoint = true }
            : new ISIL.MemoryOperand(new ISIL.Register(null, X86Utils.GetRegisterName(memBase)), addend: disp)
            {
                WidthBits = 32,
                IsFloatingPoint = true,
            };

    private static bool IsRegisterDeadAfter(
        IReadOnlyList<Instruction> body,
        int afterIndex,
        Register targetReg,
        MethodAnalysisContext context,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches,
        ISet<int>? nonReturningCalls,
        Dictionary<ulong, int> byIp,
        bool isWin64,
        X86RegisterInputs? regInputs,
        InstructionInfoFactory info)
    {
        var visited = new HashSet<int>();
        var pending = new Queue<int>();
        if (afterIndex + 1 >= body.Count) return false;
        pending.Enqueue(afterIndex + 1);
        var visits = 0;

        while (pending.Count > 0)
        {
            if (++visits > 4096) return false;
            var cur = pending.Dequeue();
            if (!visited.Add(cur)) continue;
            if (cur < 0 || cur >= body.Count) return false;
            var ins = body[cur];
            if (ins.IsInvalid || ins.SegmentPrefix is Register.FS or Register.GS) return false;

            if (ins.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register && ins.Op0Register.GetFullRegister() == targetReg)
                continue;

            if (ins.FlowControl == FlowControl.Return)
            {
                if (targetReg == Register.XMM0.GetFullRegister()
                    && (context.ReturnType.FullName is "System.Single" or "System.Double"
                        || (context.ReturnType.IsValueType && TypeSizes.UnboxedSize(context.ReturnType, context.AppContext.Binary.PointerSizeBytes) == 16)))
                    return false;
                continue;
            }

            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (!isWin64) return false;
                var vol = X86ScalarLaneShuffle.ToVolatileXmm(targetReg);
                if (vol != Register.None)
                {
                    if (ins.FlowControl == FlowControl.Call && ins.Op0Kind == OpKind.NearBranch64
                        && (vol is Register.XMM4 or Register.XMM5 || regInputs?.DoesNotRead(ins.NearBranchTarget, vol) == true))
                        continue; // killed cleanly by volatile call!
                    return false;
                }
                // Callee-saved XMM6..XMM15 survive untouched across calls.
                if (nonReturningCalls?.Contains(cur) == true) continue;
                pending.Enqueue(cur + 1);
                continue;
            }

            var used = info.GetInfo(ins).GetUsedRegisters().Where(u => u.Register.GetFullRegister() == targetReg).ToArray();
            if (used.Any(u => u.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite))
                return false;
            if (used.Any(u => u.Access == OpAccess.Write && u.Register.GetSize() >= 16)
                && !(ins.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd && ins.Op1Kind == OpKind.Register))
                continue;

            if (ins.FlowControl == FlowControl.Next)
            {
                pending.Enqueue(cur + 1);
            }
            else if (ins.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (ins.Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64)) return false;
                if (!byIp.TryGetValue(ins.NearBranchTarget, out var t))
                {
                    // External tail call: valid if volatile and unread.
                    var vol = X86ScalarLaneShuffle.ToVolatileXmm(targetReg);
                    if (isWin64 && vol != Register.None
                        && (vol is Register.XMM4 or Register.XMM5 || regInputs?.DoesNotRead(ins.NearBranchTarget, vol) == true))
                        continue;
                    return false;
                }
                pending.Enqueue(t);
            }
            else if (ins.FlowControl == FlowControl.ConditionalBranch)
            {
                if (ins.Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64)
                    || !byIp.TryGetValue(ins.NearBranchTarget, out var t))
                    return false;
                pending.Enqueue(t);
                pending.Enqueue(cur + 1);
            }
            else if (ins.FlowControl == FlowControl.IndirectBranch && dispatches != null)
            {
                X86JumpTableRecovery.Dispatch? matched = null;
                foreach (var d in dispatches.Values)
                    if (d.Lookup + 2 == cur) { matched = d; break; }
                if (matched == null) return false;
                foreach (var tip in matched.Targets.Append(matched.DefaultTarget))
                {
                    if (!byIp.TryGetValue(tip, out var t)) return false;
                    pending.Enqueue(t);
                }
            }
            else
            {
                return false;
            }
        }
        return true;
    }
}
