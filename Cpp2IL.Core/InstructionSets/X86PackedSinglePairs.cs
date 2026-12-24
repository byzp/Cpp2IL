using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// UNPCKLPS puts the two low singles in its low qword. Representing that
// qword as a double is a bit view, valid only when no other vector lane or
// scalar interpretation of the result is observed.
internal static class X86PackedSinglePairs
{
    internal static HashSet<int> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context,
        IReadOnlyDictionary<int, MethodAnalysisContext>? icallSites = null)
    {
        if (body.Any(instruction => instruction.FlowControl is not (FlowControl.Next or FlowControl.Return)))
            return X86PackedSinglePairsControlFlow.Find(body, context, icallSites);
        var result = new HashSet<int>();
        var pe = context.AppContext.Binary as LibCpp2IL.PE.PE;
        if (context.UnderlyingPointer != 0 && (pe == null || !pe.IsExceptionHandlerFree(context.UnderlyingPointer))) return result;
        var end = 0;
        for (; end < body.Count; end++)
        {
            var instruction = body[end];
            if (instruction.IsInvalid) return result;
            if (instruction.FlowControl == FlowControl.Return) break;
        }
        if (end == body.Count) return result;
        // Metadata byte extents can also include the next native routine. A
        // branch-free prefix cannot reach anything after its first return.
        var info = new InstructionInfoFactory();
        for (var index = 0; index < end; index++)
        {
            var instruction = body[index];
            if (instruction.Mnemonic == Mnemonic.Unpcklps && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16
                && instruction.Op1Register.GetSize() == 16 && instruction.SegmentPrefix is not (Register.FS or Register.GS)
                && (pe == null || context.UnderlyingPointer == 0 || pe.IsExceptionHandlerFree(instruction.IP))
                && !HasEntryIntoResult(body, index, end)
                && LowWordOnly(body, index, context, info))
                result.Add(index);
        }
        return result;
    }

    // Earlier calls and guards do not observe this later result. A branch
    // into its lifetime could skip the unpack and needs independent storage.
    private static bool HasEntryIntoResult(IReadOnlyList<Instruction> body, int unpack, int end)
    {
        for (var index = 0; index < unpack; index++)
        {
            var instruction = body[index];
            if (instruction.FlowControl is FlowControl.IndirectBranch or FlowControl.IndirectCall) return true;
            if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch or FlowControl.Call
                && (instruction.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                    || instruction.NearBranchTarget > body[unpack].IP && instruction.NearBranchTarget <= body[end].IP)) return true;
        }
        return false;
    }

    private static bool LowWordOnly(IReadOnlyList<Instruction> body, int unpack, MethodAnalysisContext context, InstructionInfoFactory info)
    {
        var register = body[unpack].Op0Register.GetFullRegister();
        for (var index = unpack + 1; index < body.Count; index++)
        {
            var instruction = body[index];
            var pe = context.AppContext.Binary as LibCpp2IL.PE.PE;
            if (instruction.IsInvalid || instruction.FlowControl is not (FlowControl.Next or FlowControl.Return)
                || instruction.SegmentPrefix is Register.FS or Register.GS
                || pe != null && context.UnderlyingPointer != 0 && !pe.IsExceptionHandlerFree(instruction.IP)) return false;
            if (instruction.FlowControl == FlowControl.Return)
                return register != Register.XMM0.GetFullRegister() || context.ReturnType.FullName != "System.Single";
            if (instruction.Mnemonic is Mnemonic.Fxsave or Mnemonic.Fxsave64 or Mnemonic.Xsave or Mnemonic.Xsave64
                or Mnemonic.Xsavec or Mnemonic.Xsavec64 or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64 or Mnemonic.Xsaves or Mnemonic.Xsaves64)
                return false;
            if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == instruction.Op1Register && instruction.Op0Register.GetFullRegister() == register)
                return true;
            var reads = false;
            var replaces = false;
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
            {
                if (used.Register.GetFullRegister() != register) continue;
                reads |= used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
                replaces |= used.Access == OpAccess.Write && used.Register.GetSize() >= 16
                    && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register;
            }
            var lowWordRead = instruction.Op1Kind == OpKind.Register && instruction.Op1Register.GetFullRegister() == register
                && (instruction.Mnemonic == Mnemonic.Movsd && instruction.Op0Kind == OpKind.Memory && instruction.MemorySize.GetSize() == 8
                    || instruction.Mnemonic == Mnemonic.Movq && instruction.Op0Kind == OpKind.Register
                    && instruction.Op0Register.GetSize() == 8);
            if (reads && !lowWordRead) return false;
            if (replaces) return true;
        }
        return false;
    }
}
