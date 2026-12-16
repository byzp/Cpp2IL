using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>Finds the actual producer of the bits consumed by an integer extraction, while still in SSA.</summary>
public static class IntegerSliceRecovery
{
    public static bool Run(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        var changed = false;
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction is not { OpCode: OpCode.IntegerExtract, Operands: [_, var source, Immediate width, Immediate offset, Immediate sign] }
                || width.Value is not (8 or 16 or 32 or 64) || offset.Value < 0 || offset.Value + width.Value > 64)
                continue;
            var bitOffset = offset.Value;
            var visited = new HashSet<LocalVariable>();
            while (source is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition))
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] }
                    && copied is LocalVariable or Immediate)
                {
                    source = copied;
                    continue;
                }
                if (definition is { OpCode: OpCode.IntegerInsert,
                    Operands: [_, var previous, var inserted, Immediate insertedWidth, Immediate insertedOffset] }
                    && insertedWidth.Value is 8 or 16 or 32 or 64 && insertedOffset.Value >= 0
                    && insertedWidth.Value + insertedOffset.Value <= 64)
                {
                    if (bitOffset >= insertedOffset.Value && bitOffset + width.Value <= insertedOffset.Value + insertedWidth.Value
                        && inserted is LocalVariable or Immediate)
                    {
                        source = inserted;
                        bitOffset -= insertedOffset.Value;
                        continue;
                    }
                    // A full dword write clears bits 32..63. A smaller write
                    // leaves bits outside its written range in the old value.
                    if (insertedWidth.Value == 32 && insertedOffset.Value == 0 && bitOffset >= 32)
                    {
                        source = new Immediate(0);
                        bitOffset = 0;
                        break;
                    }
                    if (insertedWidth.Value < 32 && (bitOffset + width.Value <= insertedOffset.Value
                        || bitOffset >= insertedOffset.Value + insertedWidth.Value) && previous is LocalVariable or Immediate)
                    {
                        source = previous;
                        continue;
                    }
                }
                if (definition is { OpCode: OpCode.IntegerExtract,
                    Operands: [_, var extracted, Immediate extractedWidth, Immediate extractedOffset, _] }
                    && bitOffset + width.Value <= extractedWidth.Value && extracted is LocalVariable or Immediate)
                {
                    source = extracted;
                    bitOffset += extractedOffset.Value;
                    continue;
                }
                break;
            }
            if (source is Immediate constant)
            {
                var bits = unchecked((ulong)constant.Value) >> (int)bitOffset;
                var value = width.Value == 64 ? unchecked((long)bits) : sign.Value != 0
                    ? unchecked((long)(bits << (64 - (int)width.Value))) >> (64 - (int)width.Value)
                    : unchecked((long)(bits & ((1UL << (int)width.Value) - 1)));
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(instruction.Operands[0], new Immediate(value));
                changed = true;
            }
            else if (!ReferenceEquals(source, instruction.Operands[1]) || bitOffset != offset.Value)
            {
                instruction.SetOperand(1, source);
                instruction.SetOperand(3, new Immediate(bitOffset));
                changed = true;
            }
        }
        return changed;
    }
}
