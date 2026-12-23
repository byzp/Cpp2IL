using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

public class StackAnalyzer
{
    [DebuggerDisplay("Size = {Size}")]
    private class StackState
    {
        public int Size;
        public StackState Copy() => new() { Size = this.Size };
    }

    private Dictionary<Block, StackState> _inComingState = [];
    private Dictionary<Block, StackState> _outGoingState = [];
    private Dictionary<Instruction, StackState> _instructionState = [];

    /// <summary>
    /// Max allowed count of blocks to visit (-1 for no limit).
    /// </summary>
    public static int MaxBlockVisitCount = 500000; //High enough to not be legitimately hit, but still give up if something loops infinitely.

    public static void Analyze(MethodAnalysisContext method)
    {
        var analyzer = new StackAnalyzer();

        var graph = method.ControlFlowGraph!;
        graph.RemoveUnreachableBlocks(); // Without this indirect jumps (in try catch i think) cause some weird stuff

        analyzer._inComingState = new Dictionary<Block, StackState> { { graph.EntryBlock, new StackState() } };

        analyzer.TraverseGraph(graph.EntryBlock);

        // The exit block has no outgoing state if it was never reached (e.g. every path loops or
        // throws). That's fine - just skip the end-of-method stack balance check in that case.
        if (analyzer._outGoingState.TryGetValue(graph.ExitBlock, out var outDelta) && outDelta.Size != 0)
        {
            var outText = outDelta.Size < 0 ? "-" + (-outDelta.Size).ToString("X") : outDelta.Size.ToString("X");
            method.AddWarning($"Method ends with non empty stack ({outText}), the output could be wrong!");
        }

        analyzer.ResolveFrameAliases(graph);
        NativeInternalCallRecovery.Run(method, (added, template) =>
        {
            if (analyzer._instructionState.TryGetValue(template, out var state))
                analyzer._instructionState[added] = state;
        });
        NativeStackCallArguments.Capture(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        analyzer.CorrectOffsets(graph);
        NativeFakeBoxRecovery.Bind(method);
        NativeZeroVectorStackWrites.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        NativeSmallReferenceStackValues.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        NativeStackValueArguments.Bind(method);
        NativeStackReturnBuffers.Bind(method);
        NativeStackByRefLocals.Bind(method);
        NativeScalarStackStorage.Bind(method, analyzer._instructionState.ToDictionary(pair => pair.Key, pair => pair.Value.Size));
        ReplaceStackWithRegisters(method);

        graph.RemoveNops();
        graph.RemoveEmptyBlocks();
    }

    // Flow-sensitive frame-pointer alias resolution: tracks `mov reg, rsp` and
    // entry-prologue `lea rbp, [rsp + disp]` (e.g. `lea rbp, [rsp - 1F8h]`), preserves
    // Win64 callee-saved frame pointers across calls, kills on reassignment (e.g. epilogue
    // `pop rbp`), and rewrites frame-relative memory accesses and address computations into StackOffsets.
    private void ResolveFrameAliases(ISILControlFlowGraph graph)
    {
        // Fast skip: only methods that establish a frame pointer (`mov reg, rsp` or prologue `lea rbp, [rsp + disp]`).
        var entrySuccessors = graph.EntryBlock.Successors;
        var hasFrameSetup = entrySuccessors.Any(b => b.Instructions.Any(i =>
            i is { OpCode: OpCode.Move, Operands: [Register, Register { Name: "rsp" }] }
            || i is { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" }, AddressOf { Target: StackOffset }] }))
            || graph.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [Register, Register { Name: "rsp" }] });
        if (!hasFrameSetup)
            return;

        var entrySet = new HashSet<Block>(entrySuccessors);
        var outputs = graph.Blocks.ToDictionary(b => b, _ => new Dictionary<string, int>());
        var queue = new Queue<Block>(graph.Blocks);
        var queued = new HashSet<Block>(graph.Blocks);
        var visits = 0;

        while (queue.Count > 0)
        {
            if (++visits > 50000) return;
            var block = queue.Dequeue();
            queued.Remove(block);

            var state = ComputeBlockEntryState(graph, block, outputs);
            var isEntry = entrySet.Contains(block);

            foreach (var instruction in block.Instructions)
                StepFrameState(instruction, state, isEntry);

            var prev = outputs[block];
            if (state.Count == prev.Count && state.All(p => prev.TryGetValue(p.Key, out var v) && v == p.Value))
                continue;
            outputs[block] = state;
            foreach (var succ in block.Successors)
                if (queued.Add(succ)) queue.Enqueue(succ);
        }

        // Single linear pass to rewrite frame-relative accesses using converged block entry states.
        foreach (var block in graph.Blocks)
        {
            var state = ComputeBlockEntryState(graph, block, outputs);
            var isEntry = entrySet.Contains(block);

            foreach (var instruction in block.Instructions)
            {
                if (state.Count > 0 && _instructionState.TryGetValue(instruction, out var stackState))
                {
                    if (instruction is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [Register addrDst, Register frameSrc, Immediate disp] }
                        && state.TryGetValue(frameSrc.Name, out var addBase)
                        && addrDst.Name != "rsp")
                    {
                        var delta = instruction.OpCode == OpCode.Add ? disp.Value : -disp.Value;
                        var relOff = addBase + delta - stackState.Size;
                        if (relOff is >= int.MinValue and <= int.MaxValue)
                        {
                            instruction.OpCode = OpCode.Move;
                            instruction.SetOperands(addrDst, new AddressOf(new StackOffset((int)relOff)));
                            StepFrameState(instruction, state, isEntry);
                            continue;
                        }
                    }

                    if (instruction is { OpCode: OpCode.Move, Operands: [Register copyDst, Register copySrc] }
                        && copyDst.Name is "rax" or "rcx" or "rdx" or "r8" or "r9" or "r10" or "r11"
                        && state.TryGetValue(copySrc.Name, out var copyBase))
                    {
                        var relOff = (long)copyBase - stackState.Size;
                        if (relOff is >= int.MinValue and <= int.MaxValue)
                        {
                            instruction.SetOperand(1, new AddressOf(new StackOffset((int)relOff)));
                            StepFrameState(instruction, state, isEntry);
                            continue;
                        }
                    }

                    for (var i = 0; i < instruction.Operands.Count; i++)
                    {
                        if (instruction.Operands[i] is not MemoryOperand { Index: null, Scale: 0, Base: Register frameBase } memory)
                            continue;

                        if (!state.TryGetValue(frameBase.Name, out var frameOffset))
                            continue;

                        instruction.SetOperand(i, new StackOffset((int)(frameOffset + memory.Addend - stackState.Size))
                        {
                            WidthBits = memory.WidthBits, RequiredAlignment = memory.RequiredAlignment,
                            IsFloatingPoint = memory.IsFloatingPoint, SignExtend = memory.SignExtend, ClearUpper32 = memory.ClearUpper32,
                        });
                    }
                }

                StepFrameState(instruction, state, isEntry);
            }
        }

        static Dictionary<string, int> ComputeBlockEntryState(ISILControlFlowGraph g, Block blk, Dictionary<Block, Dictionary<string, int>> outs)
        {
            if (blk == g.EntryBlock || blk.Predecessors.Count == 0)
                return new Dictionary<string, int>();
            var first = outs[blk.Predecessors[0]];
            if (first.Count == 0) return new Dictionary<string, int>();
            var s = new Dictionary<string, int>(first);
            for (var p = 1; p < blk.Predecessors.Count && s.Count > 0; p++)
            {
                var predOut = outs[blk.Predecessors[p]];
                foreach (var pair in s.ToArray())
                    if (!predOut.TryGetValue(pair.Key, out var val) || val != pair.Value)
                        s.Remove(pair.Key);
            }
            return s;
        }

        void StepFrameState(Instruction instruction, Dictionary<string, int> state, bool isEntry)
        {
            int? newFrameOffset = null;
            if (instruction is { OpCode: OpCode.Move, Operands: [Register, Register { Name: "rsp" }] }
                && _instructionState.TryGetValue(instruction, out var atCopy))
            {
                newFrameOffset = atCopy.Size;
            }
            else if (isEntry && instruction is { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" }, AddressOf { Target: StackOffset leaSlot }] }
                && _instructionState.TryGetValue(instruction, out var atLea))
            {
                newFrameOffset = atLea.Size + leaSlot.Offset;
            }
            else if (instruction is { OpCode: OpCode.Move, Operands: [Register { Name: "rbp" }, Register srcReg] }
                && state.TryGetValue(srcReg.Name, out var copiedOff))
            {
                newFrameOffset = copiedOff;
            }

            if (instruction.Destination is Register written)
            {
                state.Remove(written.Name);
                if (newFrameOffset is { } off)
                    state[written.Name] = off;
            }

            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall)
            {
                foreach (var vol in new[] { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" })
                    state.Remove(vol);
            }
        }
    }

    private void CorrectOffsets(ISILControlFlowGraph graph)
    {
        foreach (var block in graph.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (instruction is { OpCode: OpCode.ShiftStack })
                {
                    // Nop the shift stack instruction
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    continue;
                }

                int? state = null;

                // Correct offset for stack operands.
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    var op = instruction.Operands[i];

                    var slot = op switch
                    {
                        StackOffset direct => direct,
                        AddressOf { Target: StackOffset addressed } => addressed,
                        _ => (StackOffset?)null
                    };

                    if (slot is { } offset)
                    {
                        // This can only be done before modifying any of the instruction operands,
                        // as doing so will make the dictionary lookup impossible.
                        state ??= _instructionState[instruction].Size;

                        var actual = offset;
                        actual.Offset += state.Value;
                        instruction.SetOperand(i, op is AddressOf ? new AddressOf(actual) : actual);
                    }
                }
            }
        }
    }

    // Traverse the graph and calculate the stack state for each block and instruction
    private void TraverseGraph(Block initialBlock, int initialVisitedBlockCount = 0)
    {
        var blockLevelState = new Stack<(Block, int)>();
        blockLevelState.Push((initialBlock, initialVisitedBlockCount));

        while (blockLevelState.Count > 0)
        {
            var (block, visitedBlockCount) = blockLevelState.Pop();

            // Copy current state
            var incomingState = _inComingState[block];
            var currentState = incomingState.Copy();

            // Process instructions
            foreach (var instruction in block.Instructions)
            {
                _instructionState[instruction] = currentState;

                if (instruction.OpCode == OpCode.ShiftStack)
                {
                    var offset = (int)((Immediate)instruction.Operands[0]).Value;
                    currentState = currentState.Copy();
                    currentState.Size += offset;
                }
                else if (block.Instructions[^1] == instruction && block.BlockType == BlockType.TailCall)
                {
                    // Tail calls clear stack
                    currentState = currentState.Copy();
                    currentState.Size = 0;
                }
            }

            // Tail calls clear stack
            if (block.BlockType == BlockType.TailCall)
                currentState.Size = 0;

            _outGoingState[block] = currentState;

            visitedBlockCount++;

            if (MaxBlockVisitCount != -1 && visitedBlockCount > MaxBlockVisitCount)
                throw new DecompilerException($"Stack state not settling! ({visitedBlockCount} blocks already visited)");

            // Visit successors
            foreach (var successor in block.Successors)
            {
                // Already visited
                if (_inComingState.TryGetValue(successor, out var existingState))
                {
                    if (existingState.Size != currentState.Size)
                    {
                        _inComingState[successor] = currentState.Copy();
                        blockLevelState.Push((successor, visitedBlockCount + 1));
                    }
                }
                else
                {
                    // Set incoming delta and add to queue
                    _inComingState[successor] = currentState.Copy();
                    blockLevelState.Push((successor, visitedBlockCount + 1));
                }
            }
        }
    }

    private static void ReplaceStackWithRegisters(MethodAnalysisContext method)
    {
        // A local holds a scalar value, while a native stack load consumes only
        // its access-width bits. In particular MOVZX and dword loads must not
        // inherit the sign or high bits of the value saved in the slot.
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [Register destination,
                StackOffset { WidthBits: 8 or 16 or 32, IsFloatingPoint: false } loaded] }) continue;
            instruction.OpCode = OpCode.IntegerExtract;
            instruction.SetOperands(destination, new Register(null, NameForSlot(loaded)),
                new Immediate(loaded.WidthBits), new Immediate(0), new Immediate(loaded.SignExtend ? 1 : 0));
            if (loaded.SignExtend && loaded.ClearUpper32)
                block.Instructions.Insert(block.Instructions.IndexOf(instruction) + 1,
                    new Instruction(instruction.Index, OpCode.IntegerInsert, destination, destination, destination,
                        new Immediate(32), new Immediate(0)));
        }
        var instructions = method.ControlFlowGraph!.Instructions;

        // Replace stack offset operands
        foreach (var instruction in instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is StackOffset offset)
                    instruction.SetOperand(i, new Register(null, NameForSlot(offset)));

                if (operand is AddressOf { Target: StackOffset addressed })
                    instruction.SetOperand(i, new AddressOf(new Register(null, NameForSlot(addressed))));
            }
        }

        // Replace params
        for (var i = 0; i < method.ParameterOperands.Count; i++)
        {
            var parameter = method.ParameterOperands[i];

            if (parameter is StackOffset offset)
                method.ParameterOperands[i] = new Register(null, NameForSlot(offset));
        }
    }

    private static string NameForSlot(StackOffset offset) => offset.Offset < 0 ? $"stack_-{-offset.Offset:X}" : $"stack_{offset.Offset:X}";
}
