using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// DIVSD changes only the low qword. Keep its scalar lowering restricted to
// known double inputs and results whose preserved high qword is unobserved.
internal static class X86ScalarDoubleDivision
{
    internal static HashSet<int> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context)
    {
        var result = new HashSet<int>();
        var hasDivision = false;
        foreach (var instruction in body) hasDivision |= instruction.Mnemonic == Mnemonic.Divsd;
        if (!hasDivision) return result;
        var pe = context.AppContext.Binary as PE;
        if (context.UnderlyingPointer != 0 && (pe == null || !pe.IsExceptionHandlerFree(context.UnderlyingPointer))) return result;
        var end = 0;
        for (; end < body.Count; end++)
        {
            var instruction = body[end];
            if (instruction.IsInvalid || instruction.FlowControl is not (FlowControl.Next or FlowControl.Return)
                || instruction.SegmentPrefix is Register.FS or Register.GS
                || TouchesFloatingState(instruction.Mnemonic)
                || pe != null && context.UnderlyingPointer != 0 && !pe.IsExceptionHandlerFree(instruction.IP)) return result;
            if (instruction.FlowControl == FlowControl.Return) break;
        }
        if (end == body.Count) return result;
        var scalars = new HashSet<Register>();
        var parameters = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        for (var index = 0; index < context.Parameters.Count; index++)
        {
            var position = index + (context.IsStatic ? 0 : 1);
            if (context.Parameters[index].ParameterType.FullName == "System.Double" && position < parameters.Count
                && parameters[position] is ISIL.Register parameter && RegisterByName(parameter.Name) is { } register)
                scalars.Add(register.GetFullRegister());
        }
        var info = new InstructionInfoFactory();
        for (var index = 0; index < end; index++)
        {
            var instruction = body[index];
            var destination = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetFullRegister() : Register.None;
            var sourceScalar = instruction.Op1Kind == OpKind.Register && scalars.Contains(instruction.Op1Register.GetFullRegister());
            var division = instruction.Mnemonic == Mnemonic.Divsd && instruction.Op0Kind == OpKind.Register
                && instruction.Op0Register.GetSize() == 16 && scalars.Contains(destination)
                && (sourceScalar || instruction.Op1Kind == OpKind.Memory && instruction.MemorySize.GetSize() == 8);
            if (division && HighWordUnobserved(body, index, end, context, info)) result.Add(index);
            var copy = instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16
                && (instruction.Mnemonic == Mnemonic.Movsd && (sourceScalar || instruction.Op1Kind == OpKind.Memory && instruction.MemorySize.GetSize() == 8)
                    || instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu && sourceScalar);
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    scalars.Remove(used.Register.GetFullRegister());
            if (division || copy) scalars.Add(destination);
        }
        return result;
    }

    private static bool HighWordUnobserved(IReadOnlyList<Instruction> body, int division, int end, MethodAnalysisContext context, InstructionInfoFactory info)
    {
        var aliases = new HashSet<Register> { body[division].Op0Register.GetFullRegister() };
        for (var index = division + 1; index <= end; index++)
        {
            var instruction = body[index];
            if (instruction.FlowControl == FlowControl.Return)
                return !aliases.Contains(Register.XMM0.GetFullRegister()) || context.ReturnType.FullName != "System.Single";
            var destination = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetFullRegister() : Register.None;
            if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
            { aliases.Remove(destination); if (aliases.Count == 0) return true; continue; }
            var reads = false;
            var replaces = false;
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
            {
                if (!aliases.Contains(used.Register.GetFullRegister())) continue;
                reads |= used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
                replaces |= used.Access == OpAccess.Write && used.Register.GetSize() >= 16 && used.Register.GetFullRegister() == destination;
            }
            if (reads)
            {
                var copy = instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                    && instruction.Op0Register.GetSize() == 16 && instruction.Op1Register.GetSize() == 16
                    && instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu;
                var scalar = instruction.Mnemonic == Mnemonic.Movsd && (instruction.Op0Kind == OpKind.Memory && instruction.MemorySize.GetSize() == 8
                        || instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register)
                    || instruction.Mnemonic == Mnemonic.Divsd
                    || instruction.Mnemonic is Mnemonic.Comisd or Mnemonic.Ucomisd or Mnemonic.Cvttsd2si;
                if (!copy && !scalar) return false;
                if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16
                    && (copy || instruction.Mnemonic is Mnemonic.Movsd or Mnemonic.Divsd)) aliases.Add(destination);
            }
            else if (replaces) aliases.Remove(destination);
            if (aliases.Count == 0) return true;
        }
        return false;
    }

    // Exception status survives replacement of the result register. Reject
    // observers throughout the prefix, even after all result aliases die.
    private static bool TouchesFloatingState(Mnemonic mnemonic) => mnemonic is
        Mnemonic.Fxsave or Mnemonic.Fxsave64 or Mnemonic.Xsave or Mnemonic.Xsave64
        or Mnemonic.Xsavec or Mnemonic.Xsavec64 or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64 or Mnemonic.Xsaves or Mnemonic.Xsaves64
        or Mnemonic.Fxrstor or Mnemonic.Fxrstor64 or Mnemonic.Xrstor or Mnemonic.Xrstor64 or Mnemonic.Xrstors or Mnemonic.Xrstors64
        or Mnemonic.Stmxcsr or Mnemonic.Ldmxcsr;

    private static Register? RegisterByName(string name) => name switch
    {
        "xmm0" => Register.XMM0, "xmm1" => Register.XMM1, "xmm2" => Register.XMM2, "xmm3" => Register.XMM3,
        _ => null,
    };
}
