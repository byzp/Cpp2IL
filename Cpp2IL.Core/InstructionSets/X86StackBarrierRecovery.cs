using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// LOCK OR of zero on an allocated stack word leaves its bits unchanged,
// including when other instructions read it or take its address. Its fence
// remains when the complete native control flow proves its flags unobserved.
internal static class X86StackBarrierRecovery
{
    internal static HashSet<int> Find(IReadOnlyList<Instruction> body)
        => FindWithCalls(body, null);

    internal static HashSet<int> FindWithCalls(IReadOnlyList<Instruction> body, X86FlagInputs? flagInputs,
        ISet<int>? nonReturningCalls = null, IReadOnlyDictionary<int, ulong[]>? switchTargets = null, bool windowsAbi = true)
    {
        var result = new HashSet<int>();
        if (!body.Any(instruction => IsFence(instruction) || IsRegisterOr(instruction)) || !FrameWithControlFlow(body, nonReturningCalls, switchTargets,
            out var size, out _, out var reachable, windowsAbi, allowIndirectAliasTail: flagInputs != null)) return result;
        var byAddress = body.Select((instruction, index) => (instruction.IP, index)).ToDictionary(x => x.IP, x => x.index);
        var zeros = body.Any(IsRegisterOr)
            ? X86ZeroRegisters.Find(body, reachable, nonReturningCalls, switchTargets, windowsAbi) : null;
        var fences = body.Select((instruction, index) => IsFence(instruction)
            || IsRegisterOr(instruction) && zeros != null && X86ZeroRegisters.Contains(zeros[index], instruction.Op1Register)).ToArray();
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (!reachable[index] || !fences[index] || instruction.MemoryDisplacement64 > (ulong)size
                || (ulong)instruction.MemorySize.GetSize() > (ulong)size - instruction.MemoryDisplacement64) continue;
            // This RMW publishes no new value. Reads, partial writes and
            // escaped addresses still observe the original bytes; retain all
            // those instructions and replace only the redundant zero write
            // with a full fence. A nonzero or unproven register OR stays atomic.
            if (FlagsUnobservedWithCalls(body, index, byAddress, flagInputs, nonReturningCalls, switchTargets, windowsAbi)) result.Add(index);
        }
        return result;
    }

    private static bool StackOr(Instruction instruction) => instruction.Mnemonic == Mnemonic.Or && instruction.HasLockPrefix
        && !instruction.HasXacquirePrefix && !instruction.HasXreleasePrefix
        && instruction.Op0Kind == OpKind.Memory && instruction.MemoryBase == Register.RSP && instruction.MemoryIndex == Register.None
        && instruction.MemorySize.GetSize() is 4 or 8
        && instruction.SegmentPrefix is not (Register.FS or Register.GS);

    private static bool IsFence(Instruction instruction) => StackOr(instruction)
        && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 0;

    private static bool IsRegisterOr(Instruction instruction) => StackOr(instruction) && instruction.Op1Kind == OpKind.Register
        && instruction.Op1Register.GetSize() == instruction.MemorySize.GetSize();

    private static bool Frame(IReadOnlyList<Instruction> body, out int size, out int[] stackOffsets)
        => FrameWithControlFlow(body, null, null, out size, out stackOffsets, out _);

    private static bool FrameWithControlFlow(IReadOnlyList<Instruction> body, ISet<int>? nonReturningCalls,
        IReadOnlyDictionary<int, ulong[]>? switchTargets, out int size, out int[] stackOffsets, out bool[] reachable,
        bool windowsAbi = true, bool allowIndirectAliasTail = false)
    {
        size = 0;
        stackOffsets = new int[body.Count];
        reachable = new bool[body.Count];
        var pushes = new List<Register>();
        var first = 0;
        var hasPrologueAlias = false;
        var factory = new InstructionInfoFactory();
        // Optional MSVC shrink-wrapped early-exit prefix before frame setup:
        // pure non-RSP instructions plus conditional branches jumping straight to a bare RET or external tail-JMP.
        var preFrameBranches = new HashSet<int>();
        var guardEnd = 0;
        {
            var probe = 0;
            var sawBranch = false;
            while (probe < body.Count && probe < 24)
            {
                var ins = body[probe];
                if (ins.IsInvalid || ins.SegmentPrefix is Register.FS or Register.GS) { probe = 0; break; }
                // Stop scanning shrink-wrap prefix once frame prologue begins (ShadowSave, mov rax,rsp, push, sub rsp).
                if (ShadowSave(ins, false)
                    || ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.RAX
                        && ins.Op1Kind == OpKind.Register && ins.Op1Register == Register.RSP
                    || ins.Mnemonic == Mnemonic.Push
                    || ins.Mnemonic == Mnemonic.Sub && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.RSP)
                    break;
                if (ins.FlowControl == FlowControl.ConditionalBranch && ins.Op0Kind == OpKind.NearBranch64)
                {
                    sawBranch = true;
                    preFrameBranches.Add(probe);
                    probe++;
                    continue;
                }
                if (ins.FlowControl == FlowControl.Next
                    && !factory.GetInfo(ins).GetUsedRegisters().Any(r => r.Register.GetFullRegister() == Register.RSP)
                    && ins.MemoryBase != Register.RSP && ins.MemoryIndex != Register.RSP)
                {
                    probe++;
                    continue;
                }
                probe = 0;
                break;
            }
            if (sawBranch && probe > 0)
                guardEnd = probe;
            else
                preFrameBranches.Clear();
        }
        first = guardEnd;
        // MSVC prologue: MOV RAX, RSP before shadow saves, or LEA RBP, [RSP + disp] / MOV RBP, RSP
        // after pushes. Verify below that RAX/RBP never write RSP outside proven epilogues.
        while (first < body.Count)
        {
            var instruction = body[first];
            if (instruction.Mnemonic == Mnemonic.Nop || pushes.Count == 0 && ShadowSave(instruction, hasPrologueAlias)) { first++; continue; }
            if (pushes.Count == 0 && !hasPrologueAlias && instruction.Mnemonic == Mnemonic.Mov
                && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == Register.RAX
                && instruction.Op1Kind == OpKind.Register && instruction.Op1Register == Register.RSP)
            {
                hasPrologueAlias = true;
                first++;
                continue;
            }
            if (instruction.Mnemonic != Mnemonic.Push || instruction.Op0Kind != OpKind.Register
                || !Nonvolatile(instruction.Op0Register) || pushes.Contains(instruction.Op0Register)) break;
            pushes.Add(instruction.Op0Register);
            first++;
        }
        // MSVC frame-pointer setup: MOV RBP, RSP or LEA RBP, [RSP + disp] immediately after pushes, before SUB RSP, size.
        if (first < body.Count && pushes.Contains(Register.RBP)
            && (body[first].Mnemonic == Mnemonic.Lea
                    && body[first].Op0Kind == OpKind.Register && body[first].Op0Register == Register.RBP
                    && body[first].Op1Kind == OpKind.Memory && body[first].MemoryBase == Register.RSP
                    && body[first].MemoryIndex == Register.None
                || body[first].Mnemonic == Mnemonic.Mov
                    && body[first].Op0Kind == OpKind.Register && body[first].Op0Register == Register.RBP
                    && body[first].Op1Kind == OpKind.Register && body[first].Op1Register == Register.RSP))
            first++;
        if (first == body.Count || body[first].Mnemonic != Mnemonic.Sub || body[first].Op0Kind != OpKind.Register
            || body[first].Op0Register != Register.RSP || !body[first].Op1Kind.IsImmediate()
            || body[first].GetImmediate(1) is 0 or > 4096) return false;
        size = (int)body[first].GetImmediate(1);
        // Post-sub MSVC frame-pointer setup: `lea rbp, [rsp + K]` or `mov rbp, rsp` immediately after `sub rsp, size`.
        var hasPostSubFp = false;
        var fpOffset = 0;
        if (first + 1 < body.Count && pushes.Contains(Register.RBP))
        {
            var fpIns = body[first + 1];
            if (fpIns.Mnemonic == Mnemonic.Lea && fpIns.Op0Kind == OpKind.Register && fpIns.Op0Register == Register.RBP
                && fpIns.Op1Kind == OpKind.Memory && fpIns.MemoryBase == Register.RSP
                && fpIns.MemoryIndex == Register.None && fpIns.SegmentPrefix == Register.None
                && fpIns.MemoryDisplacement64 <= (ulong)size)
            {
                hasPostSubFp = true;
                fpOffset = (int)fpIns.MemoryDisplacement64;
                first++;
            }
            else if (fpIns.Mnemonic == Mnemonic.Mov && fpIns.Op0Kind == OpKind.Register && fpIns.Op0Register == Register.RBP
                && fpIns.Op1Kind == OpKind.Register && fpIns.Op1Register == Register.RSP)
            {
                hasPostSubFp = true;
                fpOffset = 0;
                first++;
            }
        }
        // Offsets are measured from the fixed, fully allocated frame. Prologue
        // shadow saves and epilogue reads use a different RSP value.
        var offset = size + pushes.Count * 8;
        for (var index = 0; index <= first; index++)
        {
            stackOffsets[index] = offset;
            if (index >= guardEnd && body[index].Mnemonic == Mnemonic.Push) offset -= 8;
        }

        var epilogues = new bool[body.Count];
        var epilogueStarts = new bool[body.Count];
        var exits = new bool[body.Count];
        var addresses = body.Select((instruction, index) => (instruction.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        var pending = new Stack<int>(); pending.Push(0);
        while (pending.Count != 0)
        {
            var index = pending.Pop();
            if (index >= body.Count || reachable[index]) continue;
            reachable[index] = true;
            var instruction = body[index];
            if (nonReturningCalls?.Contains(index) == true)
            {
                if (instruction.FlowControl != FlowControl.Call) return false;
                continue;
            }
            if (index + 1 == body.Count && instruction.FlowControl is FlowControl.Next or FlowControl.Call
                or FlowControl.IndirectCall or FlowControl.ConditionalBranch) return false;
            if (switchTargets != null && switchTargets.TryGetValue(index, out var targets))
            {
                if (instruction.FlowControl != FlowControl.IndirectBranch || targets.Length == 0) return false;
                foreach (var address in targets)
                {
                    if (!addresses.TryGetValue(address, out var target) || target <= first) return false;
                    pending.Push(target);
                }
                continue;
            }
            if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            {
                if (instruction.Op0Kind == OpKind.NearBranch64 && addresses.TryGetValue(instruction.NearBranchTarget, out var target)) pending.Push(target);
                if (instruction.FlowControl == FlowControl.ConditionalBranch) pending.Push(index + 1);
            }
            else if (instruction.FlowControl is FlowControl.Next or FlowControl.Call or FlowControl.IndirectCall or FlowControl.Interrupt)
                pending.Push(index + 1);
        }
        var sawExit = false;
        for (var index = 0; index < body.Count; index++)
            sawExit |= reachable[index] && nonReturningCalls?.Contains(index) == true;
        for (var index = first + 1; index < body.Count; index++)
        {
            if (!reachable[index] || !Restore(body[index], size, hasPostSubFp, fpOffset)) continue;
            var next = index + 1;
            var aliasRestore = body[index].Mnemonic == Mnemonic.Lea && body[index].Op0Register == Register.R11;
            if (aliasRestore)
            {
                // The scratch address must reach MOV RSP without a call,
                // branch, overwrite or escape. Saved-register loads (integer
                // or XMM) from the frame/shadow space and pure return-value
                // setup instructions touching neither R11 nor RSP may intervene.
                while (next < body.Count && (body[next].Mnemonic == Mnemonic.Nop
                    || SavedLoad(body[next], size, pushes.Count)
                    || EpilogueRegisterSetup(body[next], factory))) next++;
                if (next == body.Count || body[next].Mnemonic != Mnemonic.Mov
                    || body[next].Op0Kind != OpKind.Register || body[next].Op0Register != Register.RSP
                    || body[next].Op1Kind != OpKind.Register || body[next].Op1Register != Register.R11) return false;
                next++;
            }
            offset = size;
            for (var pop = pushes.Count - 1; pop >= 0; pop--)
            {
                while (next < body.Count && body[next].Mnemonic == Mnemonic.Nop)
                    stackOffsets[next++] = offset;
                if (next == body.Count || body[next].Mnemonic != Mnemonic.Pop
                    || body[next].Op0Kind != OpKind.Register || body[next].Op0Register != pushes[pop]) return false;
                stackOffsets[next++] = offset;
                offset += 8;
            }
            while (next < body.Count && body[next].Mnemonic == Mnemonic.Nop)
                stackOffsets[next++] = offset;
            if (next == body.Count || !FrameExit(body[next])) return false;
            // Returning cannot publish R11. On Win64, R11 is strictly volatile scratch (never a parameter),
            // so a tail-call jump that does not read R11 as its target cannot observe R11 either; replacing
            // `lock or [rsp], 0` with MemoryBarrier does not modify R11 or any stack bytes.
            if (aliasRestore && body[next].Mnemonic != Mnemonic.Ret)
            {
                if (!windowsAbi) return false;
                var isDirectTail = body[next].Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64;
                var isSafeIndirectTail = allowIndirectAliasTail
                    && body[next].Op0Kind == OpKind.Register && body[next].Op0Register.GetFullRegister() != Register.R11;
                if (!isDirectTail && !isSafeIndirectTail) return false;
            }
            stackOffsets[next] = offset;
            for (var part = index; part <= next; part++) epilogues[part] = true;
            epilogueStarts[index] = true;
            exits[next] = true;
            sawExit = true;
            index = next;
        }
        // Verify every shrink-wrap early-exit branch targets a bare RET (which may be a shared epilogue exit)
        // or an external tail-JMP, and never jumps into the middle of the frame.
        foreach (var branchIdx in preFrameBranches)
        {
            var branch = body[branchIdx];
            if (addresses.TryGetValue(branch.NearBranchTarget, out var bTarget))
            {
                if (body[bTarget].Mnemonic != Mnemonic.Ret || body[bTarget].OpCount != 0) return false;
                exits[bTarget] = true;
            }
            else if (branch.NearBranchTarget >= body[0].IP && branch.NearBranchTarget < body[^1].NextIP)
            {
                return false;
            }
        }
        if (!sawExit) return false;

        for (var index = 0; index < body.Count; index++)
        {
            if (!reachable[index]) continue;
            var instruction = body[index];
            if (instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS) return false;
            if (instruction.FlowControl is FlowControl.Interrupt or FlowControl.Exception) return false;
            if (instruction.FlowControl == FlowControl.IndirectBranch)
            {
                // A complete epilogue has already ended this frame's lifetime.
                // Its tail target need not be known to prove the earlier private
                // word and dead flags. Jumps inside the live frame still fail.
                if (exits[index]) continue;
                if (switchTargets == null || !switchTargets.TryGetValue(index, out var targets)) return false;
                foreach (var address in targets)
                    if (epilogues[addresses[address]] && !epilogueStarts[addresses[address]]) return false;
            }
            if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            {
                if (exits[index]) continue; // A direct tailcall after a complete epilogue.
                if (preFrameBranches.Contains(index)) continue; // Verified shrink-wrap early exit before frame setup.
                if (instruction.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                    || instruction.NearBranchTarget <= body[first].IP
                    || !addresses.TryGetValue(instruction.NearBranchTarget, out var target)) return false;
                if (epilogues[target] && !epilogueStarts[target]) return false;
            }
            if (instruction.Mnemonic == Mnemonic.Ret && !exits[index]) return false;
            if (index <= first || epilogues[index]) continue;
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // Allow recursive self-calls to function entry (body[0].IP), which execute a normal
                // Win64 call/return frame; reject interior calls (> body[0].IP).
                if (instruction.FlowControl == FlowControl.Call && instruction.NearBranchTarget > body[0].IP
                    && instruction.NearBranchTarget < body[^1].NextIP) return false;
                continue;
            }
            // Taking a stack address does not change the zero OR's value or
            // invalidate its allocated word. The register checks below still
            // reject writes to RSP (and to RBP when post-sub FP is active) outside proven epilogues.
            foreach (var register in factory.GetInfo(instruction).GetUsedRegisters())
            {
                if (hasPostSubFp && register.Register.GetFullRegister() == Register.RBP
                    && register.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    return false;
                if (register.Register.GetFullRegister() == Register.RSP
                    && (register.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite
                        || instruction.MemoryBase != Register.RSP || instruction.MemoryIndex != Register.None
                        || Enumerable.Range(0, instruction.OpCount).Any(operand => instruction.GetOpKind(operand) == OpKind.Register
                            && instruction.GetOpRegister(operand).GetFullRegister() == Register.RSP))) return false;
            }
        }
        return true;

        bool FrameExit(Instruction instruction)
        {
            if (instruction.Mnemonic == Mnemonic.Ret && instruction.OpCount == 0) return true;
            if (instruction.Mnemonic != Mnemonic.Jmp) return false;
            return instruction.Op0Kind switch
            {
                OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64 =>
                    !addresses.ContainsKey(instruction.NearBranchTarget)
                    && (instruction.NearBranchTarget < body[0].IP || instruction.NearBranchTarget >= body[^1].NextIP),
                OpKind.Register => instruction.Op0Register.GetFullRegister() != Register.RSP,
                OpKind.Memory => instruction.MemoryBase != Register.RSP && instruction.MemoryIndex != Register.RSP,
                _ => false,
            };
        }
    }

    private static bool Nonvolatile(Register register) => register is Register.RBX or Register.RBP or Register.RSI or Register.RDI
        or Register.R12 or Register.R13 or Register.R14 or Register.R15;

    private static bool ShadowSave(Instruction instruction, bool allowRaxAlias)
    {
        // Parameter home stores precede SUB RSP just like nonvolatile saves.
        // They touch the caller-provided shadow space, above this frame's
        // private fence word. Keep their instructions and original widths.
        // X86StackFrameRecovery rewrites [rax+disp] to [rsp+disp] when the
        // prologue begins with MOV RAX, RSP, and a function without normalization
        // may still address the shadow space directly through RAX.
        if (instruction.Mnemonic != Mnemonic.Mov || instruction.Op0Kind != OpKind.Memory
            || instruction.MemoryBase != Register.RSP && !(allowRaxAlias && instruction.MemoryBase == Register.RAX)
            || instruction.MemoryIndex != Register.None
            || instruction.SegmentPrefix is Register.FS or Register.GS
            || instruction.Op1Kind != OpKind.Register) return false;
        var width = instruction.MemorySize.GetSize();
        var register = instruction.Op1Register;
        return width == 8 && Nonvolatile(register) && instruction.MemoryDisplacement64 is >= 8 and <= 0x20
            || instruction.MemoryDisplacement64 is 8 or 16 or 24 or 32
                && width is 1 or 2 or 4 or 8 && register.GetSize() == width
                && register.GetFullRegister() is Register.RCX or Register.RDX or Register.R8 or Register.R9;
    }

    private static bool Restore(Instruction instruction, int size, bool hasPostSubFp = false, int fpOffset = 0) => instruction.Op0Kind == OpKind.Register
        && (instruction.Mnemonic == Mnemonic.Add && instruction.Op0Register == Register.RSP
            && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == (ulong)size
            || instruction.Mnemonic == Mnemonic.Lea && instruction.Op0Register is Register.RSP or Register.R11
                && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase == Register.RSP
                && instruction.MemoryIndex == Register.None && instruction.MemoryDisplacement64 == (ulong)size
                && instruction.SegmentPrefix is not (Register.FS or Register.GS)
            || hasPostSubFp && instruction.Mnemonic == Mnemonic.Lea && instruction.Op0Register is Register.RSP or Register.R11
                && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase == Register.RBP
                && instruction.MemoryIndex == Register.None
                && (long)fpOffset + unchecked((long)instruction.MemoryDisplacement64) == size
                && instruction.SegmentPrefix is not (Register.FS or Register.GS)
            || hasPostSubFp && fpOffset == size && instruction.Mnemonic == Mnemonic.Mov
                && instruction.Op0Register is Register.RSP or Register.R11
                && instruction.Op1Kind == OpKind.Register && instruction.Op1Register == Register.RBP);

    private static bool SavedLoad(Instruction instruction, int size, int pushCount)
    {
        var shadowTop = (ulong)pushCount * 8 + 0x20;
        if (instruction.Op0Kind != OpKind.Register || instruction.Op1Kind != OpKind.Memory
            || instruction.MemoryIndex != Register.None || instruction.SegmentPrefix is Register.FS or Register.GS)
            return false;
        if (instruction.Mnemonic == Mnemonic.Mov && Nonvolatile(instruction.Op0Register)
            && instruction.MemorySize.GetSize() == 8)
            return instruction.MemoryBase == Register.RSP
                    && instruction.MemoryDisplacement64 >= (ulong)size
                    && instruction.MemoryDisplacement64 <= (ulong)size + shadowTop
                || instruction.MemoryBase == Register.R11 && instruction.MemoryDisplacement64 <= shadowTop;
        if (instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups
            && instruction.Op0Register is >= Register.XMM6 and <= Register.XMM15
            && instruction.MemorySize.GetSize() == 16)
        {
            var disp = unchecked((long)instruction.MemoryDisplacement64);
            return instruction.MemoryBase == Register.RSP && disp >= 0 && (ulong)disp + 16 <= (ulong)size
                || instruction.MemoryBase == Register.R11 && disp >= -size && disp + 16 <= 0;
        }
        return false;
    }

    private static bool EpilogueRegisterSetup(Instruction instruction, InstructionInfoFactory factory)
    {
        if (instruction.FlowControl != FlowControl.Next || instruction.IsInvalid
            || instruction.HasLockPrefix || instruction.SegmentPrefix is Register.FS or Register.GS
            || instruction.MemoryBase is Register.RSP or Register.R11
            || instruction.MemoryIndex is Register.RSP or Register.R11)
            return false;
        foreach (var used in factory.GetInfo(instruction).GetUsedRegisters())
            if (used.Register.GetFullRegister() is Register.RSP or Register.R11)
                return false;
        return true;
    }

    private static bool FlagsUnobserved(IReadOnlyList<Instruction> body, int fence, Dictionary<ulong, int> byAddress)
        => FlagsUnobservedWithCalls(body, fence, byAddress, null, null, null, windowsAbi: false);

    private static bool FlagsUnobservedWithCalls(IReadOnlyList<Instruction> body, int fence, Dictionary<ulong, int> byAddress,
        X86FlagInputs? flagInputs, ISet<int>? nonReturningCalls, IReadOnlyDictionary<int, ulong[]>? switchTargets, bool windowsAbi)
    {
        const RflagsBits ArithmeticStatusFlags = RflagsBits.CF | RflagsBits.PF | RflagsBits.AF | RflagsBits.ZF | RflagsBits.SF | RflagsBits.OF;
        var pending = new Stack<(int Index, RflagsBits Flags)>();
        pending.Push((fence + 1, body[fence].RflagsModified));
        var seen = new HashSet<(int, RflagsBits)>();
        while (pending.Count != 0)
        {
            var (index, flags) = pending.Pop();
            if (flags == 0) continue;
            if (index >= body.Count) return false;
            if (!seen.Add((index, flags))) continue;
            var instruction = body[index];
            if ((instruction.RflagsRead & flags) != 0) return false;
            flags &= ~(instruction.RflagsWritten | instruction.RflagsCleared | instruction.RflagsSet);
            if (flags == 0) continue;
            if (instruction.FlowControl == FlowControl.Call)
            {
                if (instruction.Op0Kind != OpKind.NearBranch64
                    || flagInputs?.DoesNotRead(instruction.NearBranchTarget, flags) != true) return false;
                if (flagInputs.OverwritesBeforeControlFlow(instruction.NearBranchTarget, flags)) continue;
                if (nonReturningCalls?.Contains(index) != true) pending.Push((index + 1, flags));
                continue;
            }
            if (instruction.FlowControl == FlowControl.IndirectCall)
            {
                // Under the Windows x64 ABI, indirect call targets (virtual/interface/delegate/icall
                // pointers) do not consume incoming arithmetic status flags (CF/PF/AF/ZF/SF/OF).
                // Keep live flags live across the call so the caller must still overwrite them before
                // any flag read or return.
                if (!windowsAbi || flagInputs == null || (flags & ~ArithmeticStatusFlags) != 0) return false;
                if (nonReturningCalls?.Contains(index) != true) pending.Push((index + 1, flags));
                continue;
            }
            if (instruction.FlowControl == FlowControl.IndirectBranch && switchTargets != null
                && switchTargets.TryGetValue(index, out var targets))
            {
                foreach (var address in targets)
                {
                    if (!byAddress.TryGetValue(address, out var target)) return false;
                    pending.Push((target, flags));
                }
                continue;
            }
            if (instruction.FlowControl == FlowControl.Return)
            {
                // Under the Windows x64 ABI (when flagInputs is provided), arithmetic status flags
                // (CF/PF/AF/ZF/SF/OF) are volatile across function returns and cannot be observed by
                // ABI-conforming callers. Raw Find(body) passes flagInputs == null and stays strict.
                if (windowsAbi && flagInputs != null && (flags & ~ArithmeticStatusFlags) == 0) continue;
                return false;
            }
            if (instruction.FlowControl == FlowControl.IndirectBranch)
            {
                if (windowsAbi && flagInputs != null && (flags & ~ArithmeticStatusFlags) == 0) continue;
                return false;
            }
            if (instruction.FlowControl is FlowControl.Interrupt or FlowControl.Exception) return false;
            if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            {
                if (!byAddress.TryGetValue(instruction.NearBranchTarget, out var target))
                {
                    if (instruction.FlowControl == FlowControl.UnconditionalBranch && windowsAbi && flagInputs != null
                        && instruction.Op0Kind == OpKind.NearBranch64 && flagInputs.DoesNotRead(instruction.NearBranchTarget, flags))
                        continue;
                    return false;
                }
                pending.Push((target, flags));
                if (instruction.FlowControl == FlowControl.UnconditionalBranch) continue;
            }
            pending.Push((index + 1, flags));
        }
        return true;
    }
}
