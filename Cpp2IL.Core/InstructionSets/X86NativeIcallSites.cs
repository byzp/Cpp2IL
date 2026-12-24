using System.Collections.Generic;
using System.Text;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Identifies native `IndirectCall` (`call reg`) and tail `IndirectBranch` (`jmp reg`)
// sites that dispatch through an IL2CPP cached Unity internal-call slot populated by
// `il2cpp_resolve_icall("Type::Method")` in the same function body. Used at x86 lifting
// time by X86PackedSinglePairsControlFlow, X86ScalarFloatResults, and X86ScalarLaneShuffle
// so unread or matching-width volatile XMM registers do not abort lowering.
internal static class X86NativeIcallSites
{
    internal static Dictionary<int, MethodAnalysisContext> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context)
    {
        var result = new Dictionary<int, MethodAnalysisContext>();
        if (body.Count == 0 || context.AppContext.Binary is not PE { is32Bit: false } pe)
            return result;
        var resolveVa = context.AppContext.GetOrCreateKeyFunctionAddresses().InternalCalls_Resolve;
        if (resolveVa == 0) return result;

        // Pass 1: discover (cacheAddr -> MethodAnalysisContext) from `lea rcx, [name]; call resolveVa; ... mov [cache], rax`.
        var cacheToMethod = new Dictionary<ulong, MethodAnalysisContext>();
        var byIp = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++) byIp[body[i].IP] = i;

        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.Mnemonic != Mnemonic.Call || ins.Op0Kind != OpKind.NearBranch64 || ins.NearBranchTarget != resolveVa)
                continue;

            // Find `lea rcx, [rip + nameDisp]` within 8 instructions before the call.
            ulong nameVa = 0;
            for (var k = i - 1; k >= 0 && k >= i - 8; k--)
            {
                var pre = body[k];
                if (pre.FlowControl != FlowControl.Next) break;
                if (pre.Mnemonic == Mnemonic.Lea && pre.Op0Kind == OpKind.Register && pre.Op0Register == Register.RCX
                    && pre.IsIPRelativeMemoryOperand)
                {
                    nameVa = pre.IPRelativeMemoryAddress;
                    break;
                }
            }
            if (nameVa == 0 || ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(context.AppContext, nameVa, 1024) is not { Length: >= 4 } icallName) continue;
            var resolved = KeyFunctionRecovery.ResolveInternalCallName(context.AppContext, icallName);
            if (resolved == null) continue;

            // Find `mov [rip + cacheDisp], rax` within 8 instructions after the call (skipping null-check branch).
            for (var k = i + 1; k < body.Count && k <= i + 8; k++)
            {
                var post = body[k];
                if (post.Mnemonic == Mnemonic.Mov && post.IsIPRelativeMemoryOperand && post.MemorySize.GetSize() == 8
                    && post.Op1Kind == OpKind.Register && post.Op1Register == Register.RAX)
                {
                    cacheToMethod[post.IPRelativeMemoryAddress] = resolved;
                    break;
                }
                if (post.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return)
                    break;
            }
        }
        if (cacheToMethod.Count == 0) return result;

        // Pass 2: match `mov reg, [rip + cacheAddr]` -> optional `test reg, reg; jne dispatch` -> `call/jmp reg`
        // (and also direct `call/jmp qword ptr [rip + cacheAddr]`).
        var info = new InstructionInfoFactory();
        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch
                && ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8
                && cacheToMethod.TryGetValue(ins.IPRelativeMemoryAddress, out var directMethod))
            {
                result[i] = directMethod;
                continue;
            }

            if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Register || ins.Op0Register.GetSize() != 8
                || !ins.IsIPRelativeMemoryOperand || ins.MemorySize.GetSize() != 8
                || !cacheToMethod.TryGetValue(ins.IPRelativeMemoryAddress, out var cachedMethod))
                continue;

            var ptrReg = ins.Op0Register.GetFullRegister();
            var dispatchStart = -1;
            // Trace straight-line (or across `test ptrReg, ptrReg; jne dispatchStart`) to `call ptrReg` / `jmp ptrReg`.
            for (var k = i + 1; k < body.Count && k <= i + 10; k++)
            {
                var cur = body[k];
                if (cur.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch
                    && cur.Op0Kind == OpKind.Register && cur.Op0Register.GetFullRegister() == ptrReg)
                {
                    result[k] = cachedMethod;
                    break;
                }
                if (cur.FlowControl == FlowControl.ConditionalBranch
                    && cur.Mnemonic == Mnemonic.Jne && cur.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64
                    && byIp.TryGetValue(cur.NearBranchTarget, out var jt))
                {
                    dispatchStart = jt;
                    break;
                }
                if (cur.FlowControl != FlowControl.Next) break;
                if (WritesReg(info, cur, ptrReg)) break;
            }
            if (dispatchStart >= 0)
            {
                for (var k = dispatchStart; k < body.Count && k <= dispatchStart + 16; k++)
                {
                    var cur = body[k];
                    if (cur.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch
                        && cur.Op0Kind == OpKind.Register && cur.Op0Register.GetFullRegister() == ptrReg)
                    {
                        result[k] = cachedMethod;
                        break;
                    }
                    if (cur.FlowControl != FlowControl.Next) break;
                    if (WritesReg(info, cur, ptrReg)) break;
                }
            }
        }

        return result;
    }

    private static bool WritesReg(InstructionInfoFactory info, Instruction ins, Register fullReg)
    {
        foreach (var u in info.GetInfo(ins).GetUsedRegisters())
            if (u.Register.GetFullRegister() == fullReg
                && u.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                return true;
        return false;
    }

    private static string? ReadAsciiString(PE pe, ulong va)
    {
        if (!pe.TryReadReadOnlyBytes(va, 256, out var raw) || raw.Length < 4) return null;
        var len = 0;
        while (len < raw.Length && raw[len] != 0)
        {
            if (raw[len] < 0x20 || raw[len] > 0x7E) return null;
            len++;
        }
        return len >= 4 && len < raw.Length ? Encoding.ASCII.GetString(raw, 0, len) : null;
    }
}
