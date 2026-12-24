using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86PackedSinglePairsControlFlow
{
    internal static HashSet<int> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context,
        IReadOnlyDictionary<int, MethodAnalysisContext>? icallSites = null)
    {
        var candidates = new HashSet<int>();
        if (body.Count == 0 || body.Count > 32768 || context.AppContext.Binary.is32Bit
            || !body.Any(instruction => instruction.Mnemonic == Mnemonic.Unpcklps
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register.GetSize() == 16 && instruction.Op1Register.GetSize() == 16)) return candidates;
        var pe = context.AppContext.Binary as PE;
        if (context.UnderlyingPointer != 0 && pe == null) return candidates;
        var successors = Enumerable.Range(0, body.Count).Select(_ => new List<int>()).ToArray();
        var predecessors = Enumerable.Range(0, body.Count).Select(_ => new List<int>()).ToArray();
        var addresses = new Dictionary<ulong, int>();
        for (var index = 0; index < body.Count; index++)
        {
            if (addresses.ContainsKey(body[index].IP)) return candidates;
            addresses.Add(body[index].IP, index);
        }
        var tails = new Dictionary<int, MethodAnalysisContext>();
        var nonReturning = X86NonReturningCalls.Find(context, body);
        var reachable = new HashSet<int>(); var queue = new Queue<int>(); queue.Enqueue(0);
        while (queue.Count != 0)
        {
            var index = queue.Dequeue(); if (!reachable.Add(index)) continue;
            var instruction = body[index];
            if (instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS
                || X86ScalarFloatingBitwise.TouchesFloatingState(instruction.Mnemonic)
                || context.UnderlyingPointer != 0 && (pe == null
                    || !pe.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _))) return [];
            if (nonReturning.Contains(index) && instruction.FlowControl == FlowControl.Call) continue;
            switch (instruction.FlowControl)
            {
                case FlowControl.Return: break;
                case FlowControl.Next:
                case FlowControl.Call:
                case FlowControl.IndirectCall:
                    if (index + 1 == body.Count) return [];
                    successors[index].Add(index + 1); break;
                case FlowControl.ConditionalBranch:
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)) return [];
                    if (addresses.TryGetValue(instruction.NearBranchTarget, out var target)) successors[index].Add(target);
                    else if (instruction.FlowControl == FlowControl.UnconditionalBranch
                        && context.AppContext.MethodsByAddress.TryGetValue(instruction.NearBranchTarget, out var methods)
                        && methods.Count == 1) tails[index] = methods[0];
                    else return [];
                    if (instruction.FlowControl == FlowControl.ConditionalBranch)
                    {
                        if (index + 1 == body.Count) return [];
                        if (!successors[index].Contains(index + 1)) successors[index].Add(index + 1);
                    }
                    break;
                default: return [];
            }
            foreach (var successor in successors[index])
            { predecessors[successor].Add(index); queue.Enqueue(successor); }
            if (instruction.Mnemonic == Mnemonic.Unpcklps && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16
                && instruction.Op1Register.GetSize() == 16) candidates.Add(index);
        }
        var info = new InstructionInfoFactory();
        var isWin64 = pe is { is32Bit: false };
        // Every incoming path of a shared qword consumer must have the same
        // packed bit view. Remove unsafe producers and repeat that proof.
        for (var iteration = 0; iteration < 64 && candidates.Count != 0; iteration++)
        {
            var inputs = PackedInputs(candidates);
            if (inputs == null) return [];
            var rejected = candidates.Where(index => !LowWordOnly(index, candidates, inputs)).ToArray();
            if (rejected.Length == 0) return candidates;
            candidates.ExceptWith(rejected);
        }
        return [];

        HashSet<Register>?[]? PackedInputs(HashSet<int> pairs)
        {
            var inputs = new HashSet<Register>?[body.Count]; var outputs = new HashSet<Register>?[body.Count];
            var pending = new Queue<int>(); var queued = new HashSet<int>(); pending.Enqueue(0); queued.Add(0); var visits = 0;
            while (pending.Count != 0)
            {
                if (++visits > body.Count * 64 + 16384) return null;
                var index = pending.Dequeue(); queued.Remove(index);
                HashSet<Register>? state = index == 0 ? [] : null;
                foreach (var predecessor in predecessors[index])
                {
                    if (outputs[predecessor] is not { } previous) continue;
                    if (state == null) state = new HashSet<Register>(previous);
                    else state.IntersectWith(previous);
                }
                if (state == null) continue;
                inputs[index] = new HashSet<Register>(state);
                var instruction = body[index];
                var copy = WholeCopy(instruction) && state.Contains(instruction.Op1Register.GetFullRegister());
                var lowQwordLoad = (instruction.Mnemonic == Mnemonic.Movsd && instruction.Op0Kind == OpKind.Register
                        && instruction.Op1Kind == OpKind.Memory && instruction.MemorySize.GetSize() == 8)
                    || (instruction.Mnemonic == Mnemonic.Movq && instruction.Op0Kind == OpKind.Register
                        && instruction.Op0Register.GetSize() == 16);
                if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                {
                    if (isWin64)
                        state.RemoveWhere(IsWin64VolatileXmm);
                    else
                        state.Clear();
                }
                foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                    if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        state.Remove(used.Register.GetFullRegister());
                if (pairs.Contains(index) || copy || lowQwordLoad) state.Add(instruction.Op0Register.GetFullRegister());
                if (outputs[index] is { } existing && state.SetEquals(existing)) continue;
                outputs[index] = state;
                foreach (var successor in successors[index]) if (queued.Add(successor)) pending.Enqueue(successor);
            }
            return reachable.All(index => inputs[index] != null && outputs[index] != null) ? inputs : null;
        }

        bool LowWordOnly(int producer, HashSet<int> pairs, HashSet<Register>?[] inputs)
        {
            var states = new Dictionary<int, HashSet<Register>>(); var pending = new Queue<int>(); var queued = new HashSet<int>();
            var root = new HashSet<Register> { body[producer].Op0Register.GetFullRegister() }; var visits = 0;
            foreach (var successor in successors[producer]) Push(successor, root);
            while (pending.Count != 0)
            {
                if (++visits > body.Count * 64 + 16384) return false;
                var index = pending.Dequeue(); queued.Remove(index); var aliases = new HashSet<Register>(states[index]);
                if (aliases.Count == 0) continue;
                var instruction = body[index];
                if (tails.TryGetValue(index, out var target))
                {
                    // Only the declared ABI arguments are visible across a
                    // managed tail call. A scalar Single still needs its own
                    // bit interpretation, rather than a Double conversion.
                    foreach (var operand in context.AppContext.InstructionSet.GetParameterOperandsFromMethod(target))
                        if (operand is ISIL.Register register && aliases.Any(alias => X86Utils.GetRegisterName(
                            (Register)((int)Register.XMM0 + (int)alias.GetFullRegister() - (int)Register.ZMM0)) == register.Name)) return false;
                    continue;
                }
                if (instruction.FlowControl == FlowControl.Return)
                {
                    if (aliases.Contains(Register.XMM0.GetFullRegister())
                        && (context.ReturnType.FullName == "System.Single" || context.ReturnType.FullName == "System.Double"
                            && !inputs[index]!.Contains(Register.XMM0.GetFullRegister()))) return false;
                    continue;
                }
                if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                {
                    if (!isWin64) return false;
                    if (aliases.Any(IsWin64VolatileXmm))
                    {
                        if (instruction.FlowControl == FlowControl.IndirectCall
                            && icallSites != null && icallSites.TryGetValue(index, out var icallTarget))
                        {
                            var icallParams = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(icallTarget);
                            foreach (var alias in aliases.Where(IsWin64VolatileXmm))
                            {
                                var xmmReg = (Register)((int)Register.XMM0 + (int)alias.GetFullRegister() - (int)Register.ZMM0);
                                var regName = X86Utils.GetRegisterName(xmmReg);
                                if (icallParams.Any(op => op is ISIL.Register r && r.Name == regName))
                                    return false;
                            }
                            aliases.RemoveWhere(IsWin64VolatileXmm);
                            foreach (var successor in successors[index]) Push(successor, aliases);
                            continue;
                        }
                        if (instruction.FlowControl != FlowControl.Call
                            || instruction.Op0Kind is not (OpKind.NearBranch32 or OpKind.NearBranch64))
                            return false;
                        var regInputs = X86RegisterInputs.ForApplication(context.AppContext);
                        var targetVa = instruction.NearBranchTarget;
                        var hasMethods = context.AppContext.MethodsByAddress.TryGetValue(targetVa, out var callTargets)
                            && callTargets.Count > 0;
                        foreach (var alias in aliases.Where(IsWin64VolatileXmm))
                        {
                            var xmmReg = (Register)((int)Register.XMM0 + (int)alias.GetFullRegister() - (int)Register.ZMM0);
                            if (xmmReg is Register.XMM4 or Register.XMM5) continue;
                            if (regInputs?.DoesNotRead(targetVa, xmmReg) == true) continue;
                            if (X86RegisterInputs.SemanticCallDoesNotRead(context.AppContext, targetVa, xmmReg)) continue;
                            if (hasMethods)
                            {
                                var regName = X86Utils.GetRegisterName(xmmReg);
                                var readByAny = false;
                                foreach (var ct in callTargets!)
                                {
                                    if (context.AppContext.InstructionSet.GetParameterOperandsFromMethod(ct)
                                        .Any(op => op is ISIL.Register r && r.Name == regName))
                                    { readByAny = true; break; }
                                }
                                if (!readByAny) continue;
                            }
                            return false;
                        }
                        aliases.RemoveWhere(IsWin64VolatileXmm);
                    }
                    // Win64 callees preserve callee-saved xmm6..xmm15 and clobber unread volatile xmm0..xmm5.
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
                        var source = instruction.Op1Kind == OpKind.Register ? instruction.Op1Register.GetFullRegister() : Register.None;
                        var packed = inputs[index]!.Contains(source);
                        var copy = WholeCopy(instruction) && packed;
                        var qword = packed && instruction.Mnemonic == Mnemonic.Movq && instruction.Op0Kind == OpKind.Register
                            && instruction.Op0Register.IsGPR64();
                        var store = packed && instruction.Mnemonic == Mnemonic.Movsd && instruction.Op0Kind == OpKind.Memory
                            && instruction.MemorySize.GetSize() == 8;
                        if (!copy && !qword && !store && !pairs.Contains(index)) return false;
                        if (copy) aliases.Add(destination);
                        else if (pairs.Contains(index)) aliases.Remove(destination);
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
                if (queued.Add(index)) pending.Enqueue(index);
            }
        }
    }

    private static bool IsWin64VolatileXmm(Register register) =>
        register.GetFullRegister() is Register.ZMM0 or Register.ZMM1 or Register.ZMM2
            or Register.ZMM3 or Register.ZMM4 or Register.ZMM5;

    private static bool WholeCopy(Instruction instruction) => instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
        && instruction.Op0Register.GetSize() == 16 && instruction.Op1Register.GetSize() == 16
        && instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu;
}
