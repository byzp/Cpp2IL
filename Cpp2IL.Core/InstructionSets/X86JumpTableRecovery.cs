using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86JumpTableRecovery
{
    internal sealed record Dispatch(int Lookup, int GuardStart, Register Selector, Register Destination,
        ulong ImageBase, ulong DefaultTarget, uint[] Rvas, ulong[] Targets);
    internal delegate bool TableReader(ulong address, int size, out byte[] bytes);

    internal static List<Dispatch> Find(IReadOnlyList<Instruction> body, TableReader readTable, bool windows64HoistedImage = false)
    {
        var result = new List<Dispatch>();
        var hoisted = new HashSet<Dispatch>();
        var hoistedIndex = new HashSet<Dispatch>();
        var boundaries = new HashSet<ulong>(body.Select(i => i.IP));
        for (var lookup = 2; lookup + 2 < body.Count; lookup++)
        {
            var load = body[lookup]; var add = body[lookup + 1]; var jump = body[lookup + 2];
            if (load.Mnemonic != Mnemonic.Mov || load.Op0Kind != OpKind.Register || load.Op0Register.GetSize() != 4
                || load.Op1Kind != OpKind.Memory || load.MemorySize.GetSize() != 4 || load.MemoryIndexScale != 4
                || load.SegmentPrefix != Register.None
                || load.MemoryIndex == Register.None || load.MemoryBase == Register.None
                || add.Mnemonic != Mnemonic.Add || add.Op0Register != load.Op0Register.GetFullRegister() || add.Op1Register != load.MemoryBase
                || jump.Mnemonic != Mnemonic.Jmp || jump.Op0Kind != OpKind.Register || jump.Op0Register != add.Op0Register
                || load.MemoryBase == add.Op0Register || load.MemoryBase == load.MemoryIndex)
                continue;
            // Accept `lea base, [image]` and `cdqe` (when index == RAX) or `movsxd idx, src32`
            // in either order immediately before `lookup`.
            // Note: line 31 already guarantees MemoryBase != MemoryIndex, so extending index cannot clobber MemoryBase.
            var cursor = lookup - 1;
            Instruction? foundImage = null;
            var extendedAfterGuard = false;
            var expectedCompareReg = load.MemoryIndex;
            ulong? expectedStackDisp = null;
            for (var step = 0; step < 2 && cursor >= 0; step++)
            {
                if (foundImage == null && Image(body[cursor], load.MemoryBase))
                {
                    foundImage = body[cursor];
                    cursor--;
                }
                else if (!extendedAfterGuard && body[cursor].Mnemonic == Mnemonic.Cdqe && load.MemoryIndex == Register.RAX)
                {
                    extendedAfterGuard = true;
                    cursor--;
                }
                else if (!extendedAfterGuard && body[cursor].Mnemonic == Mnemonic.Movsxd
                    && body[cursor].Op0Kind == OpKind.Register && body[cursor].Op0Register == load.MemoryIndex
                    && body[cursor].Op1Kind == OpKind.Register && body[cursor].Op1Register.GetSize() == 4)
                {
                    extendedAfterGuard = true;
                    expectedCompareReg = body[cursor].Op1Register.GetFullRegister();
                    cursor--;
                }
                else if (!extendedAfterGuard && body[cursor].Mnemonic == Mnemonic.Movsxd
                    && body[cursor].Op0Kind == OpKind.Register && body[cursor].Op0Register == load.MemoryIndex
                    && body[cursor].Op1Kind == OpKind.Memory && body[cursor].MemoryBase == Register.RSP
                    && body[cursor].MemoryIndex == Register.None && body[cursor].SegmentPrefix == Register.None
                    && body[cursor].MemorySize.GetSize() == 4)
                {
                    extendedAfterGuard = true;
                    expectedStackDisp = body[cursor].MemoryDisplacement64;
                    cursor--;
                }
                else break;
            }
            var adjacentImage = foundImage != null;
            if (!adjacentImage && (!windows64HoistedImage || !Nonvolatile(load.MemoryBase))) continue;
            var branch = cursor;
            if (branch < 1 || body[branch].Mnemonic != Mnemonic.Ja || body[branch].Op0Kind != OpKind.NearBranch64) continue;
            int guardStart;
            Instruction compare;
            if (expectedStackDisp is { } stackDisp)
            {
                // Allow bounded flag-preserving, non-aliasing intervening moves between `cmp dword ptr [rsp+disp], imm` and `ja`.
                var cmpIdx = -1;
                var infoFactory = new InstructionInfoFactory();
                for (var back = branch - 1; back >= 0 && branch - back <= 8; back--)
                {
                    var cand = body[back];
                    if (cand.Mnemonic == Mnemonic.Cmp && cand.Op0Kind == OpKind.Memory
                        && cand.MemoryBase == Register.RSP && cand.MemoryIndex == Register.None
                        && cand.SegmentPrefix == Register.None && cand.MemorySize.GetSize() == 4
                        && cand.MemoryDisplacement64 == stackDisp
                        && cand.Op1Kind.IsImmediate() && cand.GetImmediate(1) < int.MaxValue / 4)
                    {
                        cmpIdx = back;
                        break;
                    }
                    if (cand.FlowControl != FlowControl.Next || cand.HasLockPrefix || cand.RflagsModified != RflagsBits.None)
                        break;
                    if (Writes(cand, Register.RSP)) break;
                    if (cand.Op0Kind == OpKind.Memory)
                    {
                        if (cand.MemoryBase != Register.RSP || cand.MemoryIndex != Register.None || cand.SegmentPrefix != Register.None)
                            break;
                        var wBytes = (ulong)Math.Max(1, cand.MemorySize.GetSize());
                        if (cand.MemoryDisplacement64 < stackDisp + 4 && cand.MemoryDisplacement64 + wBytes > stackDisp)
                            break;
                    }
                    if (infoFactory.GetInfo(cand).GetUsedRegisters().Any(u => u.Register.GetFullRegister() == Register.RSP && u.Access != OpAccess.Read))
                        break;
                }
                if (cmpIdx < 0 || !boundaries.Contains(body[branch].NearBranchTarget)) continue;
                compare = body[cmpIdx];
                guardStart = cmpIdx;
            }
            else
            {
                compare = body[branch - 1];
                if (compare.Mnemonic != Mnemonic.Cmp || compare.Op0Kind != OpKind.Register || compare.Op0Register.GetSize() != 4
                    || compare.Op0Register.GetFullRegister() != expectedCompareReg || !compare.Op1Kind.IsImmediate()
                    || compare.GetImmediate(1) >= int.MaxValue / 4 || !boundaries.Contains(body[branch].NearBranchTarget)) continue;
                guardStart = branch - 1;
            }
            var needsHoistedIndexProof = false;
            if (!extendedAfterGuard)
            {
                var definition = guardStart - 1;
                while (definition >= 0 && guardStart - definition <= 4 && !Writes(body[definition], load.MemoryIndex)) definition--;
                if (definition >= 0 && guardStart - definition <= 4 && Normalizes32(body[definition], load.MemoryIndex)
                    && !body.Skip(definition + 1).Take(guardStart - definition - 1).Any(i => i.FlowControl != FlowControl.Next))
                {
                    guardStart = definition;
                }
                else if (windows64HoistedImage)
                {
                    // MSVC frequently hoists `movsxd rdi, edx` / `movsxd rsi, r8d` / `movsxd rdx, ecx`
                    // into the prologue; verify 32-bit normalization via CFG dataflow below (which kills
                    // volatile registers across any intervening Call/IndirectCall).
                    needsHoistedIndexProof = true;
                }
                else
                {
                    continue;
                }
            }
            // No alternate entry may bypass the index normalization or its range check.
            if (body.Any(i => i.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && i.NearBranchTarget > body[guardStart].IP && i.NearBranchTarget <= jump.IP)) continue;
            var count = checked((int)compare.GetImmediate(1) + 1);
            if ((!adjacentImage || needsHoistedIndexProof) && count > 4096) continue;
            var images = adjacentImage ? new[] { foundImage!.Value } : body.Where(candidate => Image(candidate, load.MemoryBase)).ToArray();
            // Different possible constants need separate state proofs. Avoid
            // choosing a base merely because one table happens to look valid.
            if (images.Length == 0 || images.Select(candidate => candidate.IPRelativeMemoryAddress).Distinct().Count() != 1) continue;
            var imageBase = images[0].IPRelativeMemoryAddress;
            var tableAddress = unchecked(imageBase + load.MemoryDisplacement64);
            if (!readTable(tableAddress, count * 4, out var table) || table.Length != count * 4) continue;
            var rvas = new uint[count]; var targets = new ulong[count];
            var valid = true;
            for (var index = 0; index < count; index++)
            {
                var offset = index * 4;
                var rva = (uint)table[offset] | (uint)table[offset + 1] << 8 | (uint)table[offset + 2] << 16 | (uint)table[offset + 3] << 24;
                rvas[index] = rva; targets[index] = unchecked(imageBase + rva);
                if (!boundaries.Contains(targets[index]) || targets[index] > body[guardStart].IP && targets[index] <= jump.IP) valid = false;
            }
            if (!valid) continue;
            var dispatch = new Dispatch(lookup, guardStart, load.MemoryIndex, load.Op0Register, imageBase, body[branch].NearBranchTarget, rvas, targets);
            result.Add(dispatch);
            if (!adjacentImage) hoisted.Add(dispatch);
            if (needsHoistedIndexProof) hoistedIndex.Add(dispatch);
        }
        // Other proven switches are also incoming CFG edges. They must not
        // enter the middle of a dispatch and bypass its range/width proof.
        var tableTargets = result.SelectMany(d => d.Targets).ToArray();
        result = result.Where(d => !tableTargets.Any(target => target > body[d.GuardStart].IP && target <= body[d.Lookup + 2].IP)).ToList();
        // All provisional switch edges form a closed graph. Every hoisted
        // base and hoisted 32-bit index must be established before committing.
        if (result.Where(hoisted.Contains).Any(dispatch => !ConstantImage(body, dispatch, result)))
            result.RemoveAll(hoisted.Contains);
        if (result.Where(hoistedIndex.Contains).Any(dispatch => !NormalizedIndex(body, dispatch, result)))
            result.RemoveAll(hoistedIndex.Contains);
        return result;
    }

    private static bool Image(Instruction instruction, Register register) => instruction.Mnemonic == Mnemonic.Lea
        && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == register && register.GetSize() == 8
        && instruction.IsIPRelativeMemoryOperand && instruction.MemoryIndex == Register.None && instruction.SegmentPrefix == Register.None;

    private static bool Nonvolatile(Register register) => register is Register.RBX or Register.RBP or Register.RSI or Register.RDI
        or Register.R12 or Register.R13 or Register.R14 or Register.R15;

    private static bool ConstantImage(IReadOnlyList<Instruction> body, Dispatch dispatch, IReadOnlyList<Dispatch> switches)
    {
        if (body.Count == 0 || body.Count > 4096) return false;
        var byAddress = body.Select((instruction, index) => (instruction.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        var jumps = switches.ToDictionary(candidate => candidate.Lookup + 2, candidate => candidate.Targets);
        if (body.Select((instruction, index) => (instruction, index)).Any(pair => pair.instruction.FlowControl == FlowControl.IndirectBranch
            && !jumps.ContainsKey(pair.index))) return false;
        var register = body[dispatch.Lookup].MemoryBase;
        var pending = new Stack<(int Index, bool Initialized)>(); pending.Push((0, false));
        var seen = new HashSet<(int, bool)>(); var info = new InstructionInfoFactory(); var reached = false;
        while (pending.Count != 0)
        {
            var (index, initialized) = pending.Pop();
            if (index < 0 || index >= body.Count) return false;
            if (!seen.Add((index, initialized))) continue;
            var instruction = body[index]; if (instruction.IsInvalid) return false;
            if (index == dispatch.Lookup) { if (!initialized) return false; reached = true; }
            if (Image(instruction, register)) initialized = instruction.IPRelativeMemoryAddress == dispatch.ImageBase;
            else if (instruction.FlowControl is not (FlowControl.Call or FlowControl.IndirectCall)
                && info.GetInfo(instruction).GetUsedRegisters().Any(used => used.Register.GetFullRegister() == register
                    && used.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)) initialized = false;
            // Windows x64 callees preserve this nonvolatile register. Calls
            // remain real operations; this is a register-value/edge proof.
            switch (instruction.FlowControl)
            {
                case FlowControl.Next:
                case FlowControl.Call:
                case FlowControl.IndirectCall: pending.Push((index + 1, initialized)); break;
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64 || !byAddress.TryGetValue(instruction.NearBranchTarget, out var conditional)) return false;
                    pending.Push((conditional, initialized)); pending.Push((index + 1, initialized)); break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    if (byAddress.TryGetValue(instruction.NearBranchTarget, out var direct)) pending.Push((direct, initialized));
                    break;
                case FlowControl.IndirectBranch:
                    if (!jumps.TryGetValue(index, out var targets)) return false;
                    foreach (var target in targets)
                    { if (!byAddress.TryGetValue(target, out var destination)) return false; pending.Push((destination, initialized)); }
                    break;
                case FlowControl.Return:
                case FlowControl.Interrupt:
                case FlowControl.Exception: break;
                default: return false;
            }
        }
        return reached;
    }

    private static bool NormalizedIndex(IReadOnlyList<Instruction> body, Dispatch dispatch, IReadOnlyList<Dispatch> switches)
    {
        if (body.Count == 0 || body.Count > 4096) return false;
        var byAddress = body.Select((instruction, index) => (instruction.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        var jumps = switches.ToDictionary(candidate => candidate.Lookup + 2, candidate => candidate.Targets);
        if (body.Select((instruction, index) => (instruction, index)).Any(pair => pair.instruction.FlowControl == FlowControl.IndirectBranch
            && !jumps.ContainsKey(pair.index))) return false;
        var register = body[dispatch.Lookup].MemoryIndex;
        var isNonvolatile = Nonvolatile(register);
        var pending = new Stack<(int Index, bool Normalized)>(); pending.Push((0, false));
        var seen = new HashSet<(int, bool)>(); var info = new InstructionInfoFactory(); var reached = false;
        while (pending.Count != 0)
        {
            var (index, normalized) = pending.Pop();
            if (index < 0 || index >= body.Count) return false;
            if (!seen.Add((index, normalized))) continue;
            var instruction = body[index]; if (instruction.IsInvalid) return false;
            if (index == dispatch.GuardStart) { if (!normalized) return false; reached = true; }
            if (Normalizes32Wide(instruction, register)) normalized = true;
            else if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (!isNonvolatile) normalized = false;
            }
            else if (info.GetInfo(instruction).GetUsedRegisters().Any(used => used.Register.GetFullRegister() == register
                    && used.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite))
                normalized = false;
            // Windows x64 callees preserve nonvolatile registers.
            switch (instruction.FlowControl)
            {
                case FlowControl.Next:
                case FlowControl.Call:
                case FlowControl.IndirectCall: pending.Push((index + 1, normalized)); break;
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64 || !byAddress.TryGetValue(instruction.NearBranchTarget, out var conditional)) return false;
                    pending.Push((conditional, normalized)); pending.Push((index + 1, normalized)); break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    if (byAddress.TryGetValue(instruction.NearBranchTarget, out var direct)) pending.Push((direct, normalized));
                    break;
                case FlowControl.IndirectBranch:
                    if (!jumps.TryGetValue(index, out var targets)) return false;
                    foreach (var target in targets)
                    { if (!byAddress.TryGetValue(target, out var destination)) return false; pending.Push((destination, normalized)); }
                    break;
                case FlowControl.Return:
                case FlowControl.Interrupt:
                case FlowControl.Exception: break;
                default: return false;
            }
        }
        return reached;
    }

    private static bool Normalizes32Wide(Instruction instruction, Register register) =>
        Normalizes32(instruction, register)
        || instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register
            && instruction.Op0Register.GetSize() == 4
            && instruction.Mnemonic is Mnemonic.Xor or Mnemonic.Add or Mnemonic.Sub or Mnemonic.And or Mnemonic.Or or Mnemonic.Lea or Mnemonic.Shr or Mnemonic.Sar or Mnemonic.Shl;

    private static bool Writes(Instruction instruction, Register register) => instruction.Op0Kind == OpKind.Register
        && instruction.Op0Register.GetFullRegister() == register && instruction.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Push);

    private static bool Normalizes32(Instruction instruction, Register register) =>
        instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register
        && (instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx && instruction.Op0Register.GetSize() == 4
            || instruction.Mnemonic == Mnemonic.Movsxd && instruction.Op0Register.GetSize() == 8);

    internal static IEnumerable<(string Name, long Value)> AddFlags(ulong left, uint right)
    {
        var sum = unchecked(left + right);
        yield return ("ZF", sum == 0 ? 1 : 0);
        yield return ("SF", (sum & (1UL << 63)) != 0 ? 1 : 0);
        yield return ("CF", sum < left ? 1 : 0);
        yield return ("OF", ((~(left ^ right) & (left ^ sum)) & (1UL << 63)) != 0 ? 1 : 0);
        var low = (byte)sum; var parity = 0;
        for (var bit = 0; bit < 8; bit++) parity ^= low >> bit & 1;
        yield return ("PF", parity == 0 ? 1 : 0);
    }
}
