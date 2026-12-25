using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Drop any operands beyond the known arguments to a method, e.g. if it was unresolved at ISIL gen time and we guessed 4 operands but it's only actually 2.
public static class CallArgumentTrimmer
{
    public static void Run(MethodAnalysisContext method)
    {
        var native = method.ControlFlowGraph!.Instructions.Any(instruction => instruction.IsCall
            && instruction.NativeArgumentRegisters != null && instruction.Operands[0] is not MethodAnalysisContext);
        Run(method, native ? X86RegisterInputs.ForApplication(method.AppContext) : null);
    }

    internal static void Run(MethodAnalysisContext method, X86RegisterInputs? nativeInputs)
    {
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions)
        {
            if (!instruction.IsCall) continue;
            if (instruction.Operands[0] is not MethodAnalysisContext called)
            {
                TrimNative(instruction, method, nativeInputs);
                continue;
            }

            if (instruction.NativeArgumentRegisters != null
                && method.AppContext.InstructionSet.CallingConventionResolver?.HasManagedArgumentLayout(instruction, called) != true)
                throw new DecompilerException("Cannot recover a resolved call with an unproven native argument layout");

            // target, [return value], [this], parameters...
            var expected = 1
                + (instruction.OpCode == OpCode.Call ? 1 : 0)
                + (called.IsStatic ? 0 : 1)
                + called.Parameters.Count;

            for (var i = instruction.Operands.Count - 1 - (instruction.HasNativeReturnBuffer ? 1 : 0); i >= expected; i--)
                instruction.RemoveOperandAt(i);
            instruction.NativeArgumentRegisters = null;
            instruction.NativeStackArgumentOffsets = null;
            instruction.NativeStackArgumentWidths = null;
        }
    }

    private static void TrimNative(Instruction instruction, MethodAnalysisContext method, X86RegisterInputs? inputs)
    {
        if (inputs == null || method.AppContext.InstructionSet is not X86InstructionSet
            || instruction.NativeArgumentRegisters is not { } registers) return;
        var argumentBase = instruction.OpCode == OpCode.Call ? 2 : 1;
        var stackCount = instruction.NativeStackArgumentOffsets?.Count ?? 0;
        if (instruction.Operands.Count != argumentBase + registers.Count + stackCount) return;
        var target = instruction.Operands[0] switch
        {
            Immediate address => address.UnsignedValue,
            StringLiteral name => method.AppContext.GetOrCreateKeyFunctionAddresses().Pairs
                .FirstOrDefault(pair => pair.Key == name.Value).Value,
            _ => 0ul,
        };
        // Ambiguous managed callees can still acquire a signature later. Their
        // register layout must remain available to that resolution.
        if (target == 0 || method.AppContext.MethodsByAddress.ContainsKey(target)) return;
        for (var index = registers.Count - 1; index >= 0; index--)
        {
            var register = registers[index] switch
            {
                "rcx" => Iced.Intel.Register.RCX,
                "rdx" => Iced.Intel.Register.RDX,
                "r8" => Iced.Intel.Register.R8,
                "r9" => Iced.Intel.Register.R9,
                "xmm0" => Iced.Intel.Register.XMM0,
                "xmm1" => Iced.Intel.Register.XMM1,
                "xmm2" => Iced.Intel.Register.XMM2,
                "xmm3" => Iced.Intel.Register.XMM3,
                _ => Iced.Intel.Register.None,
            };
            if (register == Iced.Intel.Register.None || !inputs.DoesNotRead(target, register)) continue;
            instruction.RemoveOperandAt(argumentBase + index);
            registers.RemoveAt(index);
        }
    }
}
