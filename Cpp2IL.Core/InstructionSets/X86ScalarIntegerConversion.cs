using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// CVTDQ2PS converts four signed dwords, not a double or a bitwise copy. A
// scalar lowering is valid only when MOVD zeroed the other three inputs and
// every surviving use consumes the low single-precision result.
internal static class X86ScalarIntegerConversion
{
    internal static HashSet<int> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context)
    {
        var result = new HashSet<int>();
        // Until this proof models CFG dominance, a branch could enter after
        // MOVD and expose uninitialized upper inputs. Calls can also observe
        // the vector. Restrict the complete native leaf to straight-line flow.
        foreach (var instruction in body)
            if (instruction.FlowControl is not (FlowControl.Next or FlowControl.Return)) return result;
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
                var producer = body[previous];
                if (producer.IsInvalid || producer.FlowControl != FlowControl.Next) break;
                var writes = false;
                foreach (var used in info.GetInfo(producer).GetUsedRegisters())
                    if (used.Register.GetFullRegister() == source && used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        writes = true;
                if (!writes) continue;
                initialized = producer.Mnemonic == Mnemonic.Movd && producer.Op0Kind == OpKind.Register
                    && producer.Op0Register.GetFullRegister() == source && producer.Op1Kind == OpKind.Register && producer.Op1Register.IsGPR32();
                break;
            }
            if (initialized && LowResultOnly(body, index, context, info)) result.Add(index);
        }
        return result;
    }

    private static bool LowResultOnly(IReadOnlyList<Instruction> body, int conversion, MethodAnalysisContext context, InstructionInfoFactory info)
    {
        var register = body[conversion].Op0Register.GetFullRegister();
        for (var index = conversion + 1; index < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS) return false;
            if (instruction.FlowControl == FlowControl.Return)
                return register != Register.XMM0.GetFullRegister() || context.ReturnType.FullName != "System.Double";
            if (instruction.FlowControl != FlowControl.Next) return false;
            // Implicit vector state reads are not described as ordinary operands.
            if (instruction.Mnemonic is Mnemonic.Fxsave or Mnemonic.Fxsave64 or Mnemonic.Xsave or Mnemonic.Xsave64
                or Mnemonic.Xsavec or Mnemonic.Xsavec64 or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64 or Mnemonic.Xsaves or Mnemonic.Xsaves64)
                return false;
            if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == instruction.Op1Register && instruction.Op0Register.GetFullRegister() == register)
                return true;
            var reads = false; var writes = false;
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
            {
                if (used.Register.GetFullRegister() != register) continue;
                reads |= used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
                writes |= used.Access == OpAccess.Write && used.Register.GetSize() >= 16
                    && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register;
            }
            if (reads && !(instruction.Mnemonic == Mnemonic.Movss && instruction.Op0Kind == OpKind.Memory
                && instruction.Op1Kind == OpKind.Register && instruction.Op1Register.GetFullRegister() == register
                && instruction.MemorySize.GetSize() == 4)) return false;
            if (writes) return true;
        }
        return false;
    }
}
