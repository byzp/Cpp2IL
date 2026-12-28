using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86ScalarFloatingBitwiseControlFlow
{
    internal static Dictionary<int, int> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context, ISet<int>? nonReturningCalls = null,
        ISet<int>? scalarLaneShuffles = null, IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches = null)
    {
        var result = new Dictionary<int, int>();
        if (body.Count == 0 || body.Count > 32768 || context.AppContext.Binary.is32Bit) return result;
        var pe = context.AppContext.Binary as PE;
        if (context.UnderlyingPointer != 0 && (pe == null || !pe.IsExceptionHandlerFree(context.UnderlyingPointer))) return result;
        if (!TryBuildGraph(body, context, pe, nonReturningCalls, dispatches, out var successors, out var predecessors, out var reachable)) return result;
        var info = new InstructionInfoFactory();
        var inputs = new Dictionary<Register, int>?[body.Count]; var outputs = new Dictionary<Register, int>?[body.Count];
        var entry = X86ScalarFloatingBitwise.InitialScalars(context);
        var queue = new Queue<int>(); var queued = new HashSet<int>(); queue.Enqueue(0); queued.Add(0); var visits = 0;
        while (queue.Count != 0)
        {
            if (++visits > body.Count * 64 + 16384) return result;
            var index = queue.Dequeue(); queued.Remove(index);
            Dictionary<Register, int>? state = index == 0 ? new Dictionary<Register, int>(entry) : null;
            foreach (var predecessor in predecessors[index])
            {
                if (outputs[predecessor] is not { } predecessorState) continue;
                if (state == null) state = new Dictionary<Register, int>(predecessorState);
                else Intersect(state, predecessorState);
            }
            if (state == null) continue;
            inputs[index] = new Dictionary<Register, int>(state);
            var instruction = body[index];
            var width = scalarLaneShuffles?.Contains(index) == true
                ? 32
                : X86ScalarFloatingBitwise.DefinedPrecision(instruction, state, pe, out _);
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // Win64 ABI preserves callee-saved XMM6..XMM15 across calls; clear only volatile XMM0..XMM5.
                state.Remove(Register.XMM0.GetFullRegister());
                state.Remove(Register.XMM1.GetFullRegister());
                state.Remove(Register.XMM2.GetFullRegister());
                state.Remove(Register.XMM3.GetFullRegister());
                state.Remove(Register.XMM4.GetFullRegister());
                state.Remove(Register.XMM5.GetFullRegister());
                if (instruction.FlowControl == FlowControl.Call && instruction.Op0Kind == OpKind.NearBranch64
                    && ResolveCallees(context.AppContext, instruction.NearBranchTarget) is { Count: > 0 } callees)
                {
                    if (callees.All(c => c.ReturnType.FullName == "System.Single")) state[Register.XMM0.GetFullRegister()] = 32;
                    else if (callees.All(c => c.ReturnType.FullName == "System.Double")) state[Register.XMM0.GetFullRegister()] = 64;
                }
            }
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    state.Remove(used.Register.GetFullRegister());
            if (width >= 0) state[instruction.Op0Register.GetFullRegister()] = width;
            if (outputs[index] is { } previous && Equal(previous, state)) continue;
            outputs[index] = state;
            foreach (var successor in successors[index]) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        // Unvisited predecessors are top while the worklist runs. Admit inputs
        // only after every reachable definition has contributed to the meet.
        if (reachable.Any(index => inputs[index] == null || outputs[index] == null)) return result;
        var candidates = new Dictionary<int, int>(); var scalarUses = new Dictionary<int, int>();
        foreach (var index in reachable)
        {
            if (scalarLaneShuffles?.Contains(index) == true)
            {
                scalarUses[index] = 32;
                continue;
            }
            var width = X86ScalarFloatingBitwise.DefinedPrecision(body[index], inputs[index]!, pe, out var candidate);
            if (candidate) candidates[index] = width;
            else if (width > 0) scalarUses[index] = width;
        }
        var pairs = X86PackedSinglePairs.Find(body, context);
        foreach (var candidate in candidates)
            if (HighLanesUnobserved(body, successors, candidate.Key, candidate.Value, context, candidates, scalarUses, pairs, info))
                result[candidate.Key] = candidate.Value;
        return result;
    }

    private static bool TryBuildGraph(IReadOnlyList<Instruction> body, MethodAnalysisContext context, PE? pe, ISet<int>? nonReturningCalls,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches,
        out List<int>[] successors, out List<int>[] predecessors, out HashSet<int> reachable)
    {
        successors = Enumerable.Range(0, body.Count).Select(_ => new List<int>()).ToArray();
        predecessors = Enumerable.Range(0, body.Count).Select(_ => new List<int>()).ToArray();
        reachable = new HashSet<int>(); var addresses = new Dictionary<ulong, int>();
        for (var index = 0; index < body.Count; index++)
        {
            if (addresses.ContainsKey(body[index].IP)) return false;
            addresses.Add(body[index].IP, index);
        }
        var queue = new Queue<int>(); queue.Enqueue(0); var returns = 0;
        while (queue.Count != 0)
        {
            var index = queue.Dequeue(); if (!reachable.Add(index)) continue;
            var instruction = body[index];
            if (instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS
                || X86ScalarFloatingBitwise.TouchesFloatingState(instruction.Mnemonic)
                || context.UnderlyingPointer != 0 && (pe == null || !pe.IsExceptionHandlerFree(instruction.IP)
                    || !pe.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _))) return false;
            // Reuse the lifter's complete native no-return proof. The call
            // remains a reachable effect; only its impossible fallthrough is
            // absent. INT3 padding alone never establishes this contract.
            if (nonReturningCalls?.Contains(index) == true && instruction.FlowControl == FlowControl.Call
                && instruction.Op0Kind == OpKind.NearBranch64) continue;
            switch (instruction.FlowControl)
            {
                case FlowControl.Return: returns++; break;
                case FlowControl.Next:
                case FlowControl.Call:
                case FlowControl.IndirectCall:
                    if (index + 1 == body.Count) return false;
                    successors[index].Add(index + 1); break;
                case FlowControl.ConditionalBranch:
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64))
                        return false;
                    if (!addresses.TryGetValue(instruction.NearBranchTarget, out var target))
                    {
                        // External tail-call jump to a known managed method exits like Return.
                        if (instruction.FlowControl == FlowControl.UnconditionalBranch
                            && context.AppContext.MethodsByAddress.ContainsKey(instruction.NearBranchTarget))
                        { returns++; break; }
                        return false;
                    }
                    successors[index].Add(target);
                    if (instruction.FlowControl == FlowControl.ConditionalBranch)
                    {
                        if (index + 1 == body.Count) return false;
                        if (target != index + 1) successors[index].Add(index + 1);
                    }
                    break;
                case FlowControl.IndirectBranch when dispatches != null:
                    {
                        X86JumpTableRecovery.Dispatch? matched = null;
                        foreach (var d in dispatches.Values)
                            if (d.Lookup + 2 == index) { matched = d; break; }
                        if (matched == null) return false;
                        foreach (var targetIp in matched.Targets.Append(matched.DefaultTarget))
                        {
                            if (!addresses.TryGetValue(targetIp, out var t)) return false;
                            if (!successors[index].Contains(t)) successors[index].Add(t);
                        }
                        break;
                    }
                default: return false;
            }
            foreach (var successor in successors[index])
            { predecessors[successor].Add(index); queue.Enqueue(successor); }
        }
        return returns != 0;
    }

    private static bool HighLanesUnobserved(IReadOnlyList<Instruction> body, List<int>[] successors, int producer, int width,
        MethodAnalysisContext context, Dictionary<int, int> candidates, Dictionary<int, int> scalarUses, HashSet<int> pairs, InstructionInfoFactory info)
    {
        var states = new Dictionary<int, HashSet<Register>>(); var queue = new Queue<int>(); var queued = new HashSet<int>();
        var root = new HashSet<Register> { body[producer].Op0Register.GetFullRegister() }; var visits = 0;
        var isWin64 = context.AppContext.Binary is PE { is32Bit: false };
        var regInputs = isWin64 ? X86RegisterInputs.ForApplication(context.AppContext) : null;
        foreach (var successor in successors[producer]) Push(successor, root);
        while (queue.Count != 0)
        {
            if (++visits > body.Count * 64 + 16384) return false;
            var index = queue.Dequeue(); queued.Remove(index); var aliases = new HashSet<Register>(states[index]);
            if (aliases.Count == 0) continue;
            var instruction = body[index];
            if (instruction.FlowControl == FlowControl.Return)
            {
                if (aliases.Contains(Register.XMM0.GetFullRegister()) && (context.ReturnType.FullName == "System.Single" && width != 32
                    || context.ReturnType.FullName == "System.Double" && width != 64)) return false;
                continue;
            }
            // A callee can inspect argument lanes or saved vector state. An
            // unobserved value must be replaced before crossing such a call,
            // unless Win64 ABI proves the volatile register is unread and clobbered.
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (!isWin64 || instruction.FlowControl != FlowControl.Call || instruction.Op0Kind != OpKind.NearBranch64)
                    return false;
                var toRemove = new List<Register>();
                foreach (var alias in aliases)
                {
                    var xmm = X86ScalarLaneShuffle.ToVolatileXmm(alias);
                    if (xmm == Register.None) continue; // Callee-saved XMM6..XMM15 survive untouched
                    if (xmm is Register.XMM4 or Register.XMM5 || regInputs?.DoesNotRead(instruction.NearBranchTarget, xmm) == true)
                    {
                        toRemove.Add(alias);
                    }
                    else if (ResolveCallees(context.AppContext, instruction.NearBranchTarget) is { Count: > 0 } callees
                        && AllCalleesExpectScalarWidth(callees, xmm, width))
                    {
                        // Callee consumes ONLY the low scalar lane of `xmm` (exact matching precision).
                        // On Win64, if the callee always overwrites `xmm` (or no caller-visible upper bits
                        // survive), remove `alias` from `aliases`; otherwise keep tracking post-call.
                        if (regInputs != null && regInputs.DoesNotReadBodyInput(instruction.NearBranchTarget, xmm, out var overwritesAll) && overwritesAll
                            || AllCalleesOverwriteXmm(context.AppContext, instruction.NearBranchTarget, xmm))
                            toRemove.Add(alias);
                    }
                    else
                    {
                        return false;
                    }
                }
                foreach (var r in toRemove) aliases.Remove(r);
                foreach (var successor in successors[index]) Push(successor, aliases);
                continue;
            }
            var destination = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetFullRegister() : Register.None;
            if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
                aliases.Remove(destination);
            else
            {
                var reads = false; var replaces = false;
                foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                {
                    if (!aliases.Contains(used.Register.GetFullRegister())) continue;
                    reads |= used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
                    replaces |= used.Access == OpAccess.Write && used.Register.GetSize() >= 16 && used.Register.GetFullRegister() == destination;
                }
                if (reads)
                {
                    if (width == 32 && pairs.Contains(index))
                    { aliases.Remove(destination); foreach (var successor in successors[index]) Push(successor, aliases); continue; }
                    var knownUse = scalarUses.TryGetValue(index, out var scalarPrecision) && scalarPrecision == width;
                    var copy = knownUse && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                        && instruction.Op0Register.GetSize() == 16 && instruction.Op1Register.GetSize() == 16
                        && instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu;
                    var move = instruction.Mnemonic == (width == 32 ? Mnemonic.Movss : Mnemonic.Movsd)
                        && (instruction.Op0Kind == OpKind.Memory && instruction.MemorySize.GetSize() * 8 == width
                            || knownUse && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register);
                    var arithmetic = knownUse && X86ScalarFloatingBitwise.ScalarPrecision(instruction.Mnemonic) == width;
                    var comparison = width == 32 ? instruction.Mnemonic is Mnemonic.Comiss or Mnemonic.Ucomiss or Mnemonic.Cvttss2si
                        : instruction.Mnemonic is Mnemonic.Comisd or Mnemonic.Ucomisd or Mnemonic.Cvttsd2si;
                    var bitwise = candidates.TryGetValue(index, out var precision) && precision == width;
                    if (!copy && !move && !arithmetic && !comparison && !bitwise) return false;
                    if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16
                        && (copy || move || arithmetic || bitwise)) aliases.Add(destination);
                }
                else if (replaces) aliases.Remove(destination);
            }
            foreach (var successor in successors[index]) Push(successor, aliases);
        }
        return true;

        void Push(int index, HashSet<Register> aliases)
        {
            if (!states.TryGetValue(index, out var existing)) states[index] = new HashSet<Register>(aliases);
            else
            {
                if (aliases.IsSubsetOf(existing)) return;
                existing.UnionWith(aliases);
            }
            if (queued.Add(index)) queue.Enqueue(index);
        }
    }

    private static List<MethodAnalysisContext>? ResolveCallees(ApplicationAnalysisContext app, ulong address) =>
        app.MethodsByAddress.TryGetValue(address, out var mapped) ? mapped
            : Analysis.NativeOutlinedHelperRecovery.GetMathHelper(app, address) is { } helper ? [helper] : null;

    private static bool AllCalleesExpectScalarWidth(List<MethodAnalysisContext> callees, Register xmm, int width)
    {
        var regName = X86Utils.GetRegisterName(xmm);
        var expectedTypeName = width == 32 ? "System.Single" : "System.Double";
        var resolver = new X64CallingConventionResolver();
        foreach (var callee in callees)
        {
            var args = resolver.ResolveForManaged(callee);
            var start = callee.IsStatic ? 0 : 1;
            var matched = false;
            for (var p = 0; p < callee.Parameters.Count; p++)
            {
                var slot = start + p;
                if (slot < args.Length && args[slot] is ISIL.Register r && r.Name == regName)
                {
                    if (callee.Parameters[p].ParameterType.FullName != expectedTypeName) return false;
                    matched = true;
                    break;
                }
            }
            if (!matched && args.Any(a => a is ISIL.Register r && r.Name == regName))
                return false;
        }
        return true;
    }

    private static bool AllCalleesOverwriteXmm(ApplicationAnalysisContext app, ulong targetVa, Register xmm)
    {
        // Prove straight-line/entry-block full 128-bit overwrite of volatile `xmm` (or return without preserving)
        // in bounded callee body so post-call tracking does not falsely fail at a later indirect call.
        if (app.Binary is not PE { is32Bit: false } pe || !pe.TryMapVirtualAddressToRaw(targetVa, out var rawOff))
            return false;
        var raw = pe.GetRawBinaryContent();
        if (rawOff < 0 || rawOff >= raw.Length) return false;
        var len = System.Math.Min(512, raw.Length - (int)rawOff);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(raw.Slice((int)rawOff, len).ToArray()));
        decoder.IP = targetVa;
        var endIp = targetVa + (ulong)len;
        var targetFull = xmm.GetFullRegister();
        var info = new InstructionInfoFactory();
        for (var i = 0; i < 64 && decoder.IP < endIp; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) return false;
            if (ins.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register && ins.Op0Register.GetFullRegister() == targetFull)
                return true;
            if (ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == targetFull)
            {
                var used = info.GetInfo(ins).GetUsedRegisters();
                var preservesUpper = ins.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd && ins.Op1Kind == OpKind.Register;
                if (!preservesUpper && used.Any(u => u.Register.GetFullRegister() == targetFull && u.Access == OpAccess.Write && u.Register.GetSize() >= 16))
                    return true;
            }
            if (ins.FlowControl != FlowControl.Next) return false;
        }
        return false;
    }

    private static void Intersect(Dictionary<Register, int> state, Dictionary<Register, int> other)
    {
        foreach (var pair in state.ToArray())
        {
            if (!other.TryGetValue(pair.Key, out var width)) state.Remove(pair.Key);
            else if (pair.Value == 0) state[pair.Key] = width;
            else if (width != 0 && width != pair.Value) state.Remove(pair.Key);
        }
    }
    private static bool Equal(Dictionary<Register, int> first, Dictionary<Register, int> second) => first.Count == second.Count
        && first.All(pair => second.TryGetValue(pair.Key, out var value) && value == pair.Value);
}
