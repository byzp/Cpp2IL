using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Recovers IL2CPP's stack-allocated Il2CppFakeBox<T> passed as `this` to boxed
// System.Object / System.ValueType / System.Enum instance methods (e.g., Enum.ToString,
// Enum.HasFlag, ValueType.Equals, ValueType.GetHashCode, Object.GetType):
//   [base + 0]  = TypeInfo(T)         (Il2CppClass* for closed scalar/enum value type T)
//   [base + 8]  = -1                  (Il2CppFakeBoxBase::monitor = (MonitorData*)-1)
//   [base + 16] = value               (exact scalar width of T)
//   call M(&[base], ...)
// Rewrites the fake-box header + payload into a managed `OpCode.Box` on a private
// stack payload slot BEFORE ReplaceStackWithRegisters / DeadCodeEliminator can split
// or drop the payload store.
internal static class NativeFakeBoxRecovery
{
    private static readonly HashSet<string> FakeBoxOwnerTypes =
    [
        "System.Object",
        "System.ValueType",
        "System.Enum",
    ];

    internal static void Bind(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet)
            return;

        var graph = method.ControlFlowGraph;
        if (graph == null) return;

        var states = NativeStackReturnBuffers.StackAddresses(graph, true);
        var (blockInTypes, blockInConsts) = ComputeBlockEntryValues(method.AppContext, graph);
        var boxCounter = 0;

        foreach (var block in graph.Blocks)
        {
            var regTypes = new Dictionary<string, TypeAnalysisContext>(blockInTypes.TryGetValue(block, out var bt) ? bt : []);
            var regConsts = new Dictionary<string, long>(blockInConsts.TryGetValue(block, out var bc) ? bc : []);

            // Track fake-box stores per baseOff within the current call-free segment of `block`.
            var segmentStart = 0;
            for (var callIdx = 0; callIdx < block.Instructions.Count; callIdx++)
            {
                var ins = block.Instructions[callIdx];
                if (!ins.IsCall || ins.NativeArgumentRegisters != null || ins.Operands.Count == 0)
                {
                    StepRegValues(method.AppContext, ins, regTypes, regConsts);
                    if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                        segmentStart = callIdx + 1;
                    continue;
                }

                var call = ins;
                var target = call.Operands[0] as MethodAnalysisContext;
                if (target == null && call.Operands[0] is Immediate addr
                    && method.AppContext.MethodsByAddress.TryGetValue(addr.UnsignedValue, out var candidates)
                    && candidates.Count == 1)
                    target = candidates[0];
                if (target == null || target.IsStatic || target.DeclaringType == null
                    || !FakeBoxOwnerTypes.Contains(target.DeclaringType.FullName))
                {
                    StepRegValues(method.AppContext, call, regTypes, regConsts);
                    segmentStart = callIdx + 1;
                    continue;
                }

                var thisIdx = call.OpCode == OpCode.Call ? 2 : 1;
                if (thisIdx >= call.Operands.Count)
                {
                    StepRegValues(method.AppContext, call, regTypes, regConsts);
                    segmentStart = callIdx + 1;
                    continue;
                }

                var baseOffsetOpt = NativeStackReturnBuffers.Address(call.Operands[thisIdx], states[call]);
                if (baseOffsetOpt is not { } baseOff || baseOff >= 0)
                {
                    StepRegValues(method.AppContext, call, regTypes, regConsts);
                    segmentStart = callIdx + 1;
                    continue;
                }

                // Re-step from block entry (seeded with inter-block entry state) to segmentStart..callIdx
                // so register types/constants from dominating blocks (e.g. hoisted `mov rdi, [TypeInfo]`) are live!
                Instruction? klassStore = null;
                Instruction? monitorStore = null;
                Instruction? payloadStore = null;
                TypeAnalysisContext? boxedType = null;
                int payloadWidth = 0;

                var segTypes = new Dictionary<string, TypeAnalysisContext>(blockInTypes.TryGetValue(block, out var bt2) ? bt2 : []);
                var segConsts = new Dictionary<string, long>(blockInConsts.TryGetValue(block, out var bc2) ? bc2 : []);
                for (var k = 0; k < segmentStart; k++)
                    StepRegValues(method.AppContext, block.Instructions[k], segTypes, segConsts);

                for (var k = segmentStart; k < callIdx; k++)
                {
                    var cur = block.Instructions[k];
                    if (cur is { OpCode: OpCode.Move, Operands: [StackOffset slot, var val] })
                    {
                        if (slot.Offset == baseOff && slot.WidthBits == 64 && !slot.IsFloatingPoint)
                        {
                            var t = ResolveTypeInfo(method.AppContext, val, segTypes);
                            if (t != null && t.IsValueType && MetadataValueProof.IsClosedClassToken(t)
                                && NativeScalarValueLayout.Width(t) is { } w)
                            {
                                klassStore = cur;
                                boxedType = t;
                                payloadWidth = w;
                            }
                            else
                            {
                                klassStore = null;
                                boxedType = null;
                            }
                        }
                        else if (slot.Offset == baseOff + 8 && slot.WidthBits == 64 && !slot.IsFloatingPoint)
                        {
                            var isMinusOne = val is Immediate { Value: -1 }
                                || val is Register mr && segConsts.TryGetValue(mr.Name, out var mv) && mv == -1;
                            monitorStore = isMinusOne ? cur : null;
                        }
                        else if (slot.Offset == baseOff + 16 && slot.WidthBits is 8 or 16 or 32 or 64)
                        {
                            payloadStore = cur;
                        }
                        continue;
                    }
                    StepRegValues(method.AppContext, cur, segTypes, segConsts);
                }

                if (klassStore == null || monitorStore == null || payloadStore == null || boxedType == null
                    || ((StackOffset)payloadStore.Operands[0]).WidthBits != payloadWidth * 8)
                {
                    StepRegValues(method.AppContext, call, regTypes, regConsts);
                    segmentStart = callIdx + 1;
                    continue;
                }

                var endOff = (long)baseOff + 16 + payloadWidth;
                if (endOff > 0)
                {
                    StepRegValues(method.AppContext, call, regTypes, regConsts);
                    segmentStart = callIdx + 1;
                    continue;
                }

                // Ensure no instruction outside {klassStore, monitorStore, payloadStore, call, and the address-load feeding call}
                // reads or writes any byte in [baseOff .. endOff) or escapes an address into it.
                var allowed = new HashSet<Instruction> { klassStore, monitorStore, payloadStore, call };
                Instruction? addrMove = null;
                if (call.Operands[thisIdx] is Register thisReg)
                {
                    for (var k = callIdx - 1; k >= segmentStart; k--)
                    {
                        var cur = block.Instructions[k];
                        if (cur is { OpCode: OpCode.Move, Operands: [Register dst, AddressOf { Target: StackOffset ao }] }
                            && dst.Number == thisReg.Number && ao.Offset == baseOff)
                        {
                            addrMove = cur;
                            allowed.Add(cur);
                            break;
                        }
                        if (cur.Destination is Register dr && dr.Number == thisReg.Number) break;
                    }
                }

                if (!RegionIsPrivate(graph, states, baseOff, endOff, allowed))
                {
                    StepRegValues(method.AppContext, call, regTypes, regConsts);
                    segmentStart = callIdx + 1;
                    continue;
                }

                // Rewrite:
                //   - Nop klassStore, monitorStore, and (if dead) addrMove
                //   - Redirect payloadStore to a fresh scalar payload register `payloadReg`
                //   - Insert `OpCode.Box boxedReg, boxedType, &payloadReg` right before `call`
                //   - Pass `boxedReg` as `call.Operands[thisIdx]`
                klassStore.OpCode = OpCode.Nop;
                klassStore.SetOperands();
                monitorStore.OpCode = OpCode.Nop;
                monitorStore.SetOperands();

                var suffix = (++boxCounter).ToString();
                var payloadReg = new Register(null, "fakebox_payload_" + (-baseOff).ToString("X") + "_" + suffix);
                var boxedReg = new Register(null, "fakebox_obj_" + (-baseOff).ToString("X") + "_" + suffix);
                payloadStore.SetOperand(0, payloadReg);

                var boxIns = new Instruction(call.Index, OpCode.Box, boxedReg, boxedType, new AddressOf(payloadReg));
                block.Instructions.Insert(callIdx, boxIns);
                callIdx++;

                call.SetOperand(thisIdx, boxedReg);
                if (addrMove != null)
                {
                    addrMove.OpCode = OpCode.Nop;
                    addrMove.SetOperands();
                }

                StepRegValues(method.AppContext, call, regTypes, regConsts);
                segmentStart = callIdx + 1;
            }
        }
    }

    private static readonly HashSet<string> Win64CalleeSavedGprs =
    [
        "rbx", "rbp", "rdi", "rsi", "r12", "r13", "r14", "r15",
    ];

    private static void StepRegValues(ApplicationAnalysisContext app, Instruction ins,
        Dictionary<string, TypeAnalysisContext> regTypes, Dictionary<string, long> regConsts)
    {
        if (ins.IsCall || ins.OpCode is OpCode.IndirectCall)
        {
            // Kill all Win64 volatile GPRs across calls, keeping callee-saved GPRs intact.
            var dropT = regTypes.Keys.Where(k => !Win64CalleeSavedGprs.Contains(k)).ToArray();
            foreach (var k in dropT) regTypes.Remove(k);
            var dropC = regConsts.Keys.Where(k => !Win64CalleeSavedGprs.Contains(k)).ToArray();
            foreach (var k in dropC) regConsts.Remove(k);
            return;
        }
        if (ins is { OpCode: OpCode.Move, Operands: [Register dst, var src] })
        {
            regTypes.Remove(dst.Name);
            regConsts.Remove(dst.Name);
            if (ResolveTypeInfo(app, src, regTypes) is { } rt)
                regTypes[dst.Name] = rt;
            else if (src is Immediate imm)
                regConsts[dst.Name] = imm.Value;
            else if (src is Register srcReg && regConsts.TryGetValue(srcReg.Name, out var rc))
                regConsts[dst.Name] = rc;
            return;
        }
        if (ins.Destination is Register writtenReg)
        {
            regTypes.Remove(writtenReg.Name);
            regConsts.Remove(writtenReg.Name);
        }
    }

    private static (Dictionary<Block, Dictionary<string, TypeAnalysisContext>> InTypes,
        Dictionary<Block, Dictionary<string, long>> InConsts)
        ComputeBlockEntryValues(ApplicationAnalysisContext app, ISILControlFlowGraph graph)
    {
        var inTypes = new Dictionary<Block, Dictionary<string, TypeAnalysisContext>>();
        var outTypes = new Dictionary<Block, Dictionary<string, TypeAnalysisContext>>();
        var inConsts = new Dictionary<Block, Dictionary<string, long>>();
        var outConsts = new Dictionary<Block, Dictionary<string, long>>();

        var queue = new Queue<Block>();
        var inQueue = new HashSet<Block>();
        queue.Enqueue(graph.EntryBlock);
        inQueue.Add(graph.EntryBlock);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();
            inQueue.Remove(block);

            Dictionary<string, TypeAnalysisContext> curT;
            Dictionary<string, long> curC;
            if (block == graph.EntryBlock || block.Predecessors.Count == 0)
            {
                curT = [];
                curC = [];
            }
            else
            {
                var predsWithOut = block.Predecessors.Where(p => outTypes.ContainsKey(p)).ToArray();
                if (predsWithOut.Length == 0) continue;
                curT = new Dictionary<string, TypeAnalysisContext>(outTypes[predsWithOut[0]]);
                curC = new Dictionary<string, long>(outConsts[predsWithOut[0]]);
                for (var i = 1; i < predsWithOut.Length; i++)
                {
                    var pt = outTypes[predsWithOut[i]];
                    foreach (var k in curT.Keys.ToArray())
                        if (!pt.TryGetValue(k, out var pv) || !ReferenceEquals(pv, curT[k]))
                            curT.Remove(k);
                    var pc = outConsts[predsWithOut[i]];
                    foreach (var k in curC.Keys.ToArray())
                        if (!pc.TryGetValue(k, out var pv) || pv != curC[k])
                            curC.Remove(k);
                }
            }

            inTypes[block] = new Dictionary<string, TypeAnalysisContext>(curT);
            inConsts[block] = new Dictionary<string, long>(curC);

            foreach (var ins in block.Instructions)
                StepRegValues(app, ins, curT, curC);

            var changed = !outTypes.TryGetValue(block, out var prevT) || !DictEqualRef(prevT, curT)
                || !outConsts.TryGetValue(block, out var prevC) || !DictEqualVal(prevC, curC);
            if (changed)
            {
                outTypes[block] = curT;
                outConsts[block] = curC;
                foreach (var succ in block.Successors)
                    if (inQueue.Add(succ)) queue.Enqueue(succ);
            }
        }
        return (inTypes, inConsts);

        static bool DictEqualRef(Dictionary<string, TypeAnalysisContext> a, Dictionary<string, TypeAnalysisContext> b)
            => a.Count == b.Count && a.All(kv => b.TryGetValue(kv.Key, out var v) && ReferenceEquals(v, kv.Value));
        static bool DictEqualVal(Dictionary<string, long> a, Dictionary<string, long> b)
            => a.Count == b.Count && a.All(kv => b.TryGetValue(kv.Key, out var v) && v == kv.Value);
    }

    private static TypeAnalysisContext? ResolveTypeInfo(ApplicationAnalysisContext app, IOperand operand, Dictionary<string, TypeAnalysisContext> regTypes)
    {
        if (operand is TypeAnalysisContext t) return t;
        if (operand is Register r) return regTypes.TryGetValue(r.Name, out var rt) ? rt : null;
        if (operand is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem)
        {
            var usage = app.LibCpp2IlContext.GetRawTypeGlobalByAddress(unchecked((ulong)mem.Addend));
            if (usage is { Type: MetadataUsageType.TypeInfo, IsValid: true })
                return app.ResolveIl2CppType(usage.AsType());
        }
        return null;
    }

    private static bool RegionIsPrivate(ISILControlFlowGraph graph, Dictionary<Instruction, Dictionary<int, int>> states,
        int start, long end, HashSet<Instruction> allowed)
    {
        foreach (var ins in graph.Instructions)
        {
            if (allowed.Contains(ins)) continue;
            foreach (var op in ins.Operands)
            {
                var addressed = op as AddressOf;
                var slot = (addressed?.Target ?? op) as StackOffset?;
                if (slot is { } s)
                {
                    var w = addressed != null ? 1 : System.Math.Max(1, s.WidthBits / 8);
                    if (s.Offset < end && (long)s.Offset + w > start)
                        return false;
                }
                else if (op is MemoryOperand { Base: Register baseReg } mem
                    && states.TryGetValue(ins, out var st) && st.TryGetValue(baseReg.Number, out var baseOff))
                {
                    if (mem.Index != null || mem.Scale != 0)
                    {
                        if (baseOff >= start && baseOff < end) return false;
                        continue;
                    }
                    var abs = (long)baseOff + mem.Addend;
                    var w = System.Math.Max(1, mem.WidthBits / 8);
                    if (abs < end && abs + w > start) return false;
                }
            }
        }
        return true;
    }
}
