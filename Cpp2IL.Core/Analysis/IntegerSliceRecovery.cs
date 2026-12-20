using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Finds the actual producer of the bits consumed by an integer extraction, while still in SSA.</summary>
public static class IntegerSliceRecovery
{
    public static bool Run(ISILControlFlowGraph cfg) => Run(cfg, null);

    public static bool Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method);

    private static bool Run(ISILControlFlowGraph cfg, MethodAnalysisContext? method)
    {
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        var blocks = new Dictionary<Instruction, Block>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                blocks[instruction] = block;

        var projections = new Dictionary<(LocalVariable, long, long, long), LocalVariable>();
        var names = method == null ? new HashSet<string>() : new HashSet<string>(method.Locals.Select(local => local.Register.Name));
        var count = 0;

        LocalVariable NewLocal()
        {
            string name;
            do name = "TEMP_INTEGER_SLICE_" + ++count; while (!names.Add(name));
            var local = new LocalVariable("sliceBits" + count, new Register(null, name, 1), method!.AppContext.SystemTypes.SystemInt64Type);
            method.Locals.Add(local);
            return local;
        }

        var changed = false;
        if (method != null)
        {
            var partialWrites = new Dictionary<LocalVariable, bool>();
            foreach (var block in cfg.Blocks)
            {
                var flagInputs = new Dictionary<(LocalVariable, long), LocalVariable>();
                foreach (var flag in block.Instructions.ToArray())
                {
                    if (flag is not { OpCode: OpCode.IntegerTestFlag or OpCode.IntegerCompareFlag,
                            Operands: [_, _, _, Immediate { Value: 8 or 16 or 32 } width, _] })
                        continue;
                    for (var index = 1; index <= 2; index++)
                    {
                        if (flag.Operands[index] is not LocalVariable input || !HasPartialWrite(input)) continue;
                        var key = (input, width.Value);
                        if (!flagInputs.TryGetValue(key, out var projected))
                        {
                            projected = NewLocal();
                            var extract = new Instruction(flag.Index, OpCode.IntegerExtract, projected, input,
                                new Immediate(width.Value), new Immediate(0), new Immediate(0));
                            block.Instructions.Insert(block.Instructions.IndexOf(flag), extract);
                            definitions[projected] = extract;
                            blocks[extract] = block;
                            flagInputs[key] = projected;
                        }
                        flag.SetOperand(index, projected);
                        changed = true;
                    }
                }
            }

            bool HasPartialWrite(LocalVariable input)
            {
                if (partialWrites.TryGetValue(input, out var found)) return found;
                var visited = new HashSet<LocalVariable>();
                var pending = new Stack<LocalVariable>();
                pending.Push(input);
                while (pending.Count > 0)
                {
                    var local = pending.Pop();
                    if (!visited.Add(local) || !definitions.TryGetValue(local, out var definition)) continue;
                    if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 8 or 16 }, _] })
                        return partialWrites[input] = true;
                    // Follow SSA copies and all incoming paths, including loops.
                    // Arithmetic still needs every original input bit it reads.
                    if (definition?.OpCode is OpCode.Move or OpCode.Phi)
                        foreach (var source in definition.Operands.Skip(1).OfType<LocalVariable>()) pending.Push(source);
                }
                return partialWrites[input] = false;
            }
        }
        foreach (var instruction in cfg.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.IntegerExtract, Operands: [_, var source, Immediate width, Immediate offset, Immediate sign] }
                || width.Value is not (8 or 16 or 32 or 64) || offset.Value < 0 || offset.Value + width.Value > 64 || sign.Value is not (0 or 1))
                continue;
            var (producer, bitOffset, exact) = Resolve(source, width.Value, offset.Value, sign.Value);
            if (exact)
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(instruction.Operands[0], producer);
                changed = true;
            }
            else if (!ReferenceEquals(producer, source) || bitOffset != offset.Value)
            {
                instruction.SetOperand(1, producer);
                instruction.SetOperand(3, new Immediate(bitOffset));
                changed = true;
            }
        }
        return changed;

        (IOperand Source, long Offset, bool Exact) Resolve(IOperand source, long width, long bitOffset, long sign)
        {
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
                    if (bitOffset >= insertedOffset.Value && bitOffset + width <= insertedOffset.Value + insertedWidth.Value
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
                    if (insertedWidth.Value < 32 && (bitOffset + width <= insertedOffset.Value
                        || bitOffset >= insertedOffset.Value + insertedWidth.Value) && previous is LocalVariable or Immediate)
                    {
                        source = previous;
                        continue;
                    }
                }
                if (definition is { OpCode: OpCode.IntegerExtract,
                    Operands: [_, var extracted, Immediate extractedWidth, Immediate extractedOffset, _] }
                    && bitOffset + width <= extractedWidth.Value && extracted is LocalVariable or Immediate)
                {
                    source = extracted;
                    bitOffset += extractedOffset.Value;
                    continue;
                }
                if (method != null && definition is { OpCode: OpCode.Phi } phi
                    && blocks.TryGetValue(phi, out var merge) && merge.Predecessors.Count > 0
                    && phi.Operands.Count == merge.Predecessors.Count + 1
                    && phi.Operands.Skip(1).All(input => input is LocalVariable or Immediate))
                {
                    var key = (local, width, bitOffset, sign);
                    if (projections.TryGetValue(key, out var existing))
                        return (existing, 0, true);

                    // Extract each incoming value on its own edge, leaving the
                    // original full-width phi intact for any other consumers.
                    // Publish the new phi first so loop-carried slices terminate.
                    var projected = NewLocal();
                    projections[key] = projected;
                    var projectedPhi = new Instruction(-1, OpCode.Phi, projected);
                    merge.Instructions.Insert(merge.Instructions.FindLastIndex(i => i.OpCode == OpCode.Phi) + 1, projectedPhi);
                    definitions[projected] = projectedPhi;
                    blocks[projectedPhi] = merge;
                    for (var index = 0; index < merge.Predecessors.Count; index++)
                    {
                        var (input, inputOffset, inputExact) = Resolve(phi.Operands[index + 1], width, bitOffset, sign);
                        if (!inputExact)
                        {
                            var edge = merge.Predecessors[index];
                            var edgeResult = NewLocal();
                            var extract = new Instruction(-1, OpCode.IntegerExtract, edgeResult, input,
                                new Immediate(width), new Immediate(inputOffset), new Immediate(sign));
                            var position = edge.Instructions.Count;
                            if (position > 0 && !edge.Instructions[position - 1].IsFallThrough) position--;
                            edge.Instructions.Insert(position, extract);
                            definitions[edgeResult] = extract;
                            blocks[extract] = edge;
                            input = edgeResult;
                        }
                        projectedPhi.AddOperands([input]);
                    }
                    return (projected, 0, true);
                }
                break;
            }
            if (source is Immediate constant)
            {
                var bits = unchecked((ulong)constant.Value) >> (int)bitOffset;
                var value = width == 64 ? unchecked((long)bits) : sign != 0
                    ? unchecked((long)(bits << (64 - (int)width))) >> (64 - (int)width)
                    : unchecked((long)(bits & ((1UL << (int)width) - 1)));
                return (new Immediate(value), 0, true);
            }
            return (source, bitOffset, false);
        }
    }
}
