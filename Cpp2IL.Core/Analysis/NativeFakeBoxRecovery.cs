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
        var boxCounter = 0;

        foreach (var block in graph.Blocks)
        {
            for (var callIdx = 0; callIdx < block.Instructions.Count; callIdx++)
            {
                var call = block.Instructions[callIdx];
                if (!call.IsCall || call.NativeArgumentRegisters != null || call.Operands.Count == 0)
                    continue;

                var target = call.Operands[0] as MethodAnalysisContext;
                if (target == null && call.Operands[0] is Immediate addr
                    && method.AppContext.MethodsByAddress.TryGetValue(addr.UnsignedValue, out var candidates)
                    && candidates.Count == 1)
                    target = candidates[0];
                if (target == null || target.IsStatic || target.DeclaringType == null
                    || !FakeBoxOwnerTypes.Contains(target.DeclaringType.FullName))
                    continue;

                var thisIdx = call.OpCode == OpCode.Call ? 2 : 1;
                if (thisIdx >= call.Operands.Count) continue;

                var baseOffsetOpt = NativeStackReturnBuffers.Address(call.Operands[thisIdx], states[call]);
                if (baseOffsetOpt is not { } baseOff || baseOff >= 0) continue;

                // Scan backwards in the same block (before any intervening call/branch) for:
                //   klassStore:   Move StackOffset(baseOff + 0, 64), TypeInfo(T)
                //   monitorStore: Move StackOffset(baseOff + 8, 64), -1
                //   payloadStore: Move StackOffset(baseOff + 16, width), val
                Instruction? klassStore = null;
                Instruction? monitorStore = null;
                Instruction? payloadStore = null;
                TypeAnalysisContext? boxedType = null;
                int payloadWidth = 0;

                // Track simple register definitions backwards? Easier: forward-scan from the last call/start of block up to callIdx!
                var scanStart = 0;
                for (var k = callIdx - 1; k >= 0; k--)
                {
                    var prev = block.Instructions[k];
                    if (prev.IsCall || prev.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                    {
                        scanStart = k + 1;
                        break;
                    }
                }

                var regTypes = new Dictionary<int, TypeAnalysisContext>();
                var regConsts = new Dictionary<int, long>();
                for (var k = scanStart; k < callIdx; k++)
                {
                    var ins = block.Instructions[k];
                    if (ins is { OpCode: OpCode.Move, Operands: [Register dst, var src] })
                    {
                        regTypes.Remove(dst.Number);
                        regConsts.Remove(dst.Number);
                        if (ResolveTypeInfo(method.AppContext, src, regTypes) is { } rt)
                            regTypes[dst.Number] = rt;
                        else if (src is Immediate imm)
                            regConsts[dst.Number] = imm.Value;
                        else if (src is Register srcReg && regConsts.TryGetValue(srcReg.Number, out var rc))
                            regConsts[dst.Number] = rc;
                        continue;
                    }
                    if (ins is { OpCode: OpCode.Move, Operands: [StackOffset slot, var val] })
                    {
                        if (slot.Offset == baseOff && slot.WidthBits == 64 && !slot.IsFloatingPoint)
                        {
                            var t = ResolveTypeInfo(method.AppContext, val, regTypes);
                            if (t != null && t.IsValueType && MetadataValueProof.IsClosedClassToken(t)
                                && NativeScalarValueLayout.Width(t) is { } w)
                            {
                                klassStore = ins;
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
                                || val is Register mr && regConsts.TryGetValue(mr.Number, out var mv) && mv == -1;
                            monitorStore = isMinusOne ? ins : null;
                        }
                        else if (slot.Offset == baseOff + 16 && slot.WidthBits is 8 or 16 or 32 or 64)
                        {
                            payloadStore = ins;
                        }
                        continue;
                    }
                    if (ins.Destination is Register writtenReg)
                    {
                        regTypes.Remove(writtenReg.Number);
                        regConsts.Remove(writtenReg.Number);
                    }
                }

                if (klassStore == null || monitorStore == null || payloadStore == null || boxedType == null)
                    continue;
                if (((StackOffset)payloadStore.Operands[0]).WidthBits != payloadWidth * 8)
                    continue;

                var endOff = (long)baseOff + 16 + payloadWidth;
                if (endOff > 0) continue;

                // Ensure no instruction outside {klassStore, monitorStore, payloadStore, call, and the address-load feeding call}
                // reads or writes any byte in [baseOff .. endOff) or escapes an address into it.
                var allowed = new HashSet<Instruction> { klassStore, monitorStore, payloadStore, call };
                // Also allow pure `Move reg, &StackOffset(baseOff)` feeding `call.Operands[thisIdx]`.
                Instruction? addrMove = null;
                if (call.Operands[thisIdx] is Register thisReg)
                {
                    for (var k = callIdx - 1; k >= scanStart; k--)
                    {
                        var ins = block.Instructions[k];
                        if (ins is { OpCode: OpCode.Move, Operands: [Register dst, AddressOf { Target: StackOffset ao }] }
                            && dst.Number == thisReg.Number && ao.Offset == baseOff)
                        {
                            addrMove = ins;
                            allowed.Add(ins);
                            break;
                        }
                        if (ins.Destination is Register dr && dr.Number == thisReg.Number) break;
                    }
                }

                if (!RegionIsPrivate(graph, states, baseOff, endOff, allowed))
                    continue;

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
            }
        }
    }

    private static TypeAnalysisContext? ResolveTypeInfo(ApplicationAnalysisContext app, IOperand operand, Dictionary<int, TypeAnalysisContext> regTypes)
    {
        if (operand is TypeAnalysisContext t) return t;
        if (operand is Register r) return regTypes.TryGetValue(r.Number, out var rt) ? rt : null;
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
