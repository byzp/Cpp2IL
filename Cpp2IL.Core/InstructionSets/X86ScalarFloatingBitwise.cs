using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Packed bitwise instructions can represent a scalar only when both inputs
// are known scalars and every surviving result use ignores the other lanes.
internal static class X86ScalarFloatingBitwise
{
    internal static Dictionary<int, int> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context, ISet<int>? nonReturningCalls = null,
        ISet<int>? scalarLaneShuffles = null, IReadOnlyDictionary<int, X86JumpTableRecovery.Dispatch>? dispatches = null)
    {
        var result = new Dictionary<int, int>();
        var found = false;
        foreach (var instruction in body) found |= IsBitwise(instruction.Mnemonic);
        if (!found || context.AppContext.Binary.is32Bit) return result;
        var pe = context.AppContext.Binary as PE;
        if (context.UnderlyingPointer != 0 && (pe == null || !pe.IsExceptionHandlerFree(context.UnderlyingPointer))) return result;
        var end = 0;
        for (; end < body.Count; end++)
        {
            var instruction = body[end];
            if (instruction.FlowControl is not (FlowControl.Next or FlowControl.Return))
                return X86ScalarFloatingBitwiseControlFlow.Find(body, context, nonReturningCalls ?? X86NonReturningCalls.Find(context, body), scalarLaneShuffles, dispatches);
            if (instruction.IsInvalid
                || instruction.SegmentPrefix is Register.FS or Register.GS || TouchesFloatingState(instruction.Mnemonic)
                || pe != null && context.UnderlyingPointer != 0 && (!pe.IsExceptionHandlerFree(instruction.IP)
                    || !pe.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _))) return result;
            if (instruction.FlowControl == FlowControl.Return) break;
        }
        if (end == body.Count) return result;
        var scalars = InitialScalars(context);
        var candidates = new Dictionary<int, int>(); var scalarUses = new Dictionary<int, int>(); var info = new InstructionInfoFactory();
        for (var index = 0; index < end; index++)
        {
            var instruction = body[index];
            var destination = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetFullRegister() : Register.None;
            var candidate = false;
            var width = scalarLaneShuffles?.Contains(index) == true ? 32 : DefinedPrecision(instruction, scalars, pe, out candidate);
            if (candidate) candidates[index] = width;
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    scalars.Remove(used.Register.GetFullRegister());
            if (width >= 0) scalars[destination] = width;
            if (width > 0 && !IsBitwise(instruction.Mnemonic)) scalarUses[index] = width;
        }
        var pairs = X86PackedSinglePairs.Find(body, context);
        foreach (var pair in candidates)
            if (HighLanesUnobserved(body, pair.Key, end, pair.Value, context, candidates, scalarUses, pairs, info)) result.Add(pair.Key, pair.Value);
        return result;
    }

    internal static Dictionary<Register, int> InitialScalars(MethodAnalysisContext context)
    {
        var scalars = new Dictionary<Register, int>();
        var parameters = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        for (var index = 0; index < context.Parameters.Count; index++)
        {
            var width = context.Parameters[index].ParameterType.FullName switch { "System.Single" => 32, "System.Double" => 64, _ => -1 };
            var position = index + (context.IsStatic ? 0 : 1);
            if (width > 0 && position < parameters.Count && parameters[position] is ISIL.Register parameter
                && RegisterByName(parameter.Name) is { } register) scalars[register.GetFullRegister()] = width;
        }
        return scalars;
    }

    internal static int DefinedPrecision(Instruction instruction, IReadOnlyDictionary<Register, int> scalars, PE? pe, out bool candidate)
    {
        var destination = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetFullRegister() : Register.None;
        var first = scalars.TryGetValue(destination, out var known) ? known : -1;
        var second = instruction.Op1Kind == OpKind.Register && scalars.TryGetValue(instruction.Op1Register.GetFullRegister(), out known) ? known : -1;
        var width = -1; candidate = false;
        if (IsBitwise(instruction.Mnemonic) && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16)
        {
            if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == instruction.Op1Register) width = 0;
            else if (first >= 0)
            {
                var precision = first > 0 ? first : second > 0 ? second : instruction.Mnemonic is Mnemonic.Andpd or Mnemonic.Orpd or Mnemonic.Xorpd ? 64 : 32;
                if (second >= 0 && (second == 0 || second == precision) || ReadOnlyPackedOperand(instruction, pe))
                { width = precision; candidate = true; }
                else if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Andps or Mnemonic.Orps
                    && ((first == 64 && second == 32) || (first == 32 && second == 64)))
                {
                    // Single-precision *ps bitwise op on lane 0 of a 64-bit movsd pair with a 32-bit scalar mask.
                    width = 32;
                    candidate = true;
                }
            }
        }
        else if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16)
        {
            var precision = ScalarPrecision(instruction.Mnemonic);
            if (instruction.Mnemonic is Mnemonic.Cvtss2sd or Mnemonic.Cvtsd2ss
                && (second == 0 || second == (instruction.Mnemonic == Mnemonic.Cvtss2sd ? 32 : 64)
                    || instruction.Op1Kind == OpKind.Memory && instruction.MemorySize.GetSize() * 8 == (instruction.Mnemonic == Mnemonic.Cvtss2sd ? 32 : 64)))
                width = instruction.Mnemonic == Mnemonic.Cvtss2sd ? 64 : 32;
            else if (instruction.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd
                && (instruction.Op1Kind == OpKind.Memory && instruction.MemorySize.GetSize() * 8 == precision
                    || second >= 0 && (second == 0 || second == precision))) width = precision;
            else if (instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu && second >= 0) width = second;
            else if (precision > 0 && first >= 0 && (first == 0 || first == precision)
                && (second >= 0 && (second == 0 || second == precision)
                    || instruction.Op1Kind == OpKind.Memory && instruction.MemorySize.GetSize() * 8 == precision)) width = precision;
        }
        return width;
    }

    private static bool HighLanesUnobserved(IReadOnlyList<Instruction> body, int producer, int end, int width,
        MethodAnalysisContext context, Dictionary<int, int> candidates, Dictionary<int, int> scalarUses, HashSet<int> pairs, InstructionInfoFactory info)
    {
        var aliases = new HashSet<Register> { body[producer].Op0Register.GetFullRegister() };
        for (var index = producer + 1; index <= end; index++)
        {
            var instruction = body[index];
            if (instruction.FlowControl == FlowControl.Return)
                return !aliases.Contains(Register.XMM0.GetFullRegister()) || context.ReturnType.FullName switch
                { "System.Single" => width == 32, "System.Double" => width == 64, _ => true };
            var destination = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetFullRegister() : Register.None;
            if (instruction.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
            { aliases.Remove(destination); if (aliases.Count == 0) return true; continue; }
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
                { aliases.Remove(destination); if (aliases.Count == 0) return true; continue; }
                var knownUse = scalarUses.TryGetValue(index, out var scalarPrecision) && scalarPrecision == width;
                var copy = knownUse && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                    && instruction.Op0Register.GetSize() == 16 && instruction.Op1Register.GetSize() == 16
                    && instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu;
                var move = instruction.Mnemonic == (width == 32 ? Mnemonic.Movss : Mnemonic.Movsd)
                    && (instruction.Op0Kind == OpKind.Memory && instruction.MemorySize.GetSize() * 8 == width
                        || knownUse && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register);
                var arithmetic = knownUse && ScalarPrecision(instruction.Mnemonic) == width;
                var comparison = width == 32 ? instruction.Mnemonic is Mnemonic.Comiss or Mnemonic.Ucomiss or Mnemonic.Cvttss2si
                    : instruction.Mnemonic is Mnemonic.Comisd or Mnemonic.Ucomisd or Mnemonic.Cvttsd2si;
                var bitwise = candidates.TryGetValue(index, out var precision) && precision == width;
                if (!copy && !move && !arithmetic && !comparison && !bitwise) return false;
                if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16
                    && (copy || move || arithmetic || bitwise)) aliases.Add(destination);
            }
            else if (replaces) aliases.Remove(destination);
            if (aliases.Count == 0) return true;
        }
        return false;
    }

    private static bool ReadOnlyPackedOperand(Instruction instruction, PE? pe)
    {
        if (pe == null || instruction.Op1Kind != OpKind.Memory || instruction.MemorySize.GetSize() != 16
            || !instruction.IsIPRelativeMemoryOperand && instruction is not { MemoryBase: Register.None, MemoryIndex: Register.None }) return false;
        var address = instruction.IsIPRelativeMemoryOperand ? instruction.IPRelativeMemoryAddress : instruction.MemoryDisplacement64;
        return (address & 15) == 0 && pe.TryReadReadOnlyUnrelocatedBytes(address, 16, out _);
    }

    internal static bool IsBitwise(Mnemonic mnemonic) => mnemonic is Mnemonic.Andps or Mnemonic.Andpd or Mnemonic.Orps or Mnemonic.Orpd or Mnemonic.Xorps or Mnemonic.Xorpd;
    internal static int ScalarPrecision(Mnemonic mnemonic) => mnemonic switch
    {
        Mnemonic.Movss or Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss
            or Mnemonic.Minss or Mnemonic.Maxss or Mnemonic.Sqrtss or Mnemonic.Vsqrtss => 32,
        Mnemonic.Movsd or Mnemonic.Addsd or Mnemonic.Subsd or Mnemonic.Mulsd or Mnemonic.Divsd
            or Mnemonic.Minsd or Mnemonic.Maxsd or Mnemonic.Sqrtsd or Mnemonic.Vsqrtsd => 64,
        _ => -1,
    };
    internal static bool TouchesFloatingState(Mnemonic mnemonic) => mnemonic is
        Mnemonic.Fxsave or Mnemonic.Fxsave64 or Mnemonic.Xsave or Mnemonic.Xsave64 or Mnemonic.Xsavec or Mnemonic.Xsavec64
        or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64 or Mnemonic.Xsaves or Mnemonic.Xsaves64 or Mnemonic.Fxrstor or Mnemonic.Fxrstor64
        or Mnemonic.Xrstor or Mnemonic.Xrstor64 or Mnemonic.Xrstors or Mnemonic.Xrstors64 or Mnemonic.Stmxcsr or Mnemonic.Ldmxcsr;
    private static Register? RegisterByName(string name) => name switch
    { "xmm0" => Register.XMM0, "xmm1" => Register.XMM1, "xmm2" => Register.XMM2, "xmm3" => Register.XMM3, _ => null };
}
