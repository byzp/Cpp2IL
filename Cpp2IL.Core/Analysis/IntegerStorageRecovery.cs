using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Native integer stores consume the physical destination width. Project those
// bits while SSA still records the incoming paths of a partial-register value.
internal static class IntegerStorageRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet)
            return false;
        var count = 0;
        var changed = false;
        var names = new HashSet<string>(method.Locals.Select(local => local.Register.Name));
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [var destination, LocalVariable value] })
                continue;
            // A small value type may also use a scalar native store. Its
            // proven layout supplies the copied bytes without an integer cast.
            if (value.Type is not { } type || !(type.IsEnumType || IntegerSignature.WidthOf(type) != null
                || type is PointerTypeAnalysisContext || type.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"))
                continue;
            var width = destination switch
            {
                FieldReference field => IntegerSignature.WidthOf(field.Field.FieldType),
                MemoryOperand { IsFloatingPoint: false, WidthBits: 8 or 16 or 32 } memory => memory.WidthBits,
                _ => null,
            };
            if (width == null) continue;
            string name;
            do name = "TEMP_INTEGER_STORE_" + ++count; while (!names.Add(name));
            var projected = new LocalVariable("storeBits" + count, new Register(null, name, 1), method.AppContext.SystemTypes.SystemInt64Type);
            var extract = new Instruction(instruction.Index, OpCode.IntegerExtract, projected, value,
                new Immediate(width.Value), new Immediate(0), new Immediate(0));
            block.Instructions.Insert(block.Instructions.IndexOf(instruction), extract);
            method.Locals.Add(projected);
            instruction.SetOperand(1, projected);
            changed = true;
        }
        return IntegerSliceRecovery.Run(method) || changed;
    }
}
