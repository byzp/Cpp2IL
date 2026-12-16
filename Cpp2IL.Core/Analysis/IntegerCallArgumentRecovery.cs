using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A resolved signature consumes only its declared integer argument bits. Keep
// this projection in SSA, before a partial-register producer is emitted.
internal static class IntegerCallArgumentRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet)
            return false;
        var calls = method.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions
            .Where(instruction => instruction.IsCall && instruction.Operands[0] is MethodAnalysisContext)
            .Select(call => (Block: block, Call: call))).ToArray();
        if (calls.Length == 0)
            return false;
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        foreach (var instruction in method.ControlFlowGraph.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        var count = 0;
        var changed = false;
        var names = new HashSet<string>(method.Locals.Select(local => local.Register.Name));
        foreach (var (block, call) in calls)
        {
            var target = (MethodAnalysisContext)call.Operands[0];
            var offset = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            var position = block.Instructions.IndexOf(call);
            for (var index = 0; index < target.Parameters.Count && offset + index < call.Operands.Count; index++)
            {
                if (IntegerSignature.WidthOf(target.Parameters[index].ParameterType) is not { } width
                    || call.Operands[offset + index] is not LocalVariable argument)
                    continue;
                if (definitions.TryGetValue(argument, out var definition)
                    && definition is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate extractedWidth, Immediate { Value: 0 }, _] }
                    && extractedWidth.Value == width)
                    continue;
                string name;
                do name = "TEMP_INTEGER_ARGUMENT_" + ++count; while (!names.Add(name));
                var projected = new LocalVariable("argumentBits" + count, new Register(null, name, 1), method.AppContext.SystemTypes.SystemInt64Type);
                var extract = new Instruction(call.Index, OpCode.IntegerExtract, projected, argument,
                    new Immediate(width), new Immediate(0), new Immediate(0));
                block.Instructions.Insert(position++, extract);
                method.Locals.Add(projected);
                definitions[projected] = extract;
                call.SetOperand(offset + index, projected);
                changed = true;
            }
        }
        if (changed)
            IntegerSliceRecovery.Run(method.ControlFlowGraph);
        return changed;
    }
}
