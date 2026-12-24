using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// CVTDQ2PS converts four signed dwords, not a double or a bitwise copy. A
// scalar lowering is valid only when MOVD zeroed the other three inputs in the
// same unbroken straight-line run (no branch enters between MOVD and CVTDQ2PS)
// and every surviving use consumes only the low single-precision result.
internal static class X86ScalarIntegerConversion
{
    internal static HashSet<int> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context,
        IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches = null,
        ISet<int>? nonReturning = null,
        ISet<int>? lane0OnlyReads = null,
        ISet<int>? packedSinglePairs = null,
        IReadOnlyDictionary<int, MethodAnalysisContext>? icallSites = null)
    {
        var result = new HashSet<int>();
        if (body.Count == 0) return result;
        // Collect all branch target IPs so we never look back across a control-flow merge.
        var branchTargets = new HashSet<ulong>();
        var dispatchJumps = new HashSet<int>();
        if (dispatches != null)
        {
            foreach (var d in dispatches.Values)
            {
                dispatchJumps.Add(d.Lookup + 2);
                foreach (var t in d.Targets) branchTargets.Add(t);
            }
        }
        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.FlowControl == FlowControl.IndirectBranch && !dispatchJumps.Contains(i))
            {
                // Allow indirect tail-jumps (`jmp reg` where reg is not computed from a jump table),
                // since an indirect tail-call exits the function rather than branching back into `body`.
                if (ins.Mnemonic != Mnemonic.Jmp || ins.Op0Kind != OpKind.Register)
                    return result;
                continue;
            }
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && ins.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                branchTargets.Add(ins.NearBranchTarget);
        }

        var info = new InstructionInfoFactory();
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.Mnemonic != Mnemonic.Cvtdq2ps || instruction.Op0Kind != OpKind.Register
                || instruction.Op1Kind != OpKind.Register || instruction.Op0Register.GetSize() != 16
                || instruction.Op1Register.GetSize() != 16 || instruction.SegmentPrefix is Register.FS or Register.GS)
                continue;
            var source = instruction.Op1Register.GetFullRegister();
            var initialized = false;
            for (var previous = index - 1; previous >= 0; previous--)
            {
                // Do not cross a branch target into `previous + 1` (another path could enter with unknown upper lanes).
                if (branchTargets.Contains(body[previous + 1].IP)) break;
                var producer = body[previous];
                if (producer.IsInvalid || producer.FlowControl != FlowControl.Next) break;
                var writes = false;
                foreach (var used in info.GetInfo(producer).GetUsedRegisters())
                    if (used.Register.GetFullRegister() == source && used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        writes = true;
                if (!writes) continue;
                initialized = producer.Mnemonic == Mnemonic.Movd && producer.Op0Kind == OpKind.Register
                    && producer.Op0Register.GetFullRegister() == source
                    && (producer.Op1Kind == OpKind.Register && producer.Op1Register.IsGPR32()
                        || producer.Op1Kind == OpKind.Memory && producer.MemorySize.GetSize() == 4);
                break;
            }
            if (initialized && X86ScalarFloatResults.CanRepresent(body, index, context, 32, dispatches, nonReturning, lane0OnlyReads, packedSinglePairs, icallSites))
                result.Add(index);
        }
        return result;
    }
}
