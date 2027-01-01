using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Prove the complete inlined operation before replacing private collection
// state with public MoveNext/Current calls. No intermediate state or pointer
// may escape the operation.
internal static class NativeKeyEnumeratorRecovery
{
    private enum Kind { Unknown, Zero, One, Dictionary, Version, DictionaryVersion, Index, NextIndex, SignedIndex,
        SignedNextIndex, TwiceIndex, ThreeIndex, EntryOffset, EntryPointer, Count, CountPlusOne, Entries, Length, Hash, Key,
        DictionaryNull, VersionsEqual, IndexBelowCount, EntriesNull, IndexBelowLength, HashNegative }
    private readonly record struct Value(Kind Kind, bool Inverted = false);
    private readonly record struct Location(Block Block, int Index);
    private sealed class State
    {
        internal int Phase;
        internal bool IndexStored, CurrentStored, SawEntries, SawCount;
        internal Dictionary<LocalVariable, Value> Values = new();
        internal State Copy() => new() { Phase = Phase, IndexStored = IndexStored, CurrentStored = CurrentStored,
            SawEntries = SawEntries, SawCount = SawCount, Values = new(Values) };
    }

    internal static bool Run(MethodAnalysisContext method) => Run(method, type => NativeKeyEnumeratorContract.Find(method, type));

    internal static bool Run(MethodAnalysisContext method, Func<GenericInstanceTypeAnalysisContext, NativeKeyEnumeratorContract.Plan?> find)
    {
        if (method.ControlFlowGraph is not { } graph) return false;
        var changed = false;
        foreach (var block in graph.Blocks.ToArray().Where(graph.Blocks.Contains))
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var first = block.Instructions[index];
            if (first is not { OpCode: OpCode.Move, Operands: [LocalVariable dictionary, var input] }
                || Receiver(input) is not { Type: GenericInstanceTypeAnalysisContext type } storage
                || find(type) is not { } plan || !NativeKeyEnumeratorContract.Field(input, storage, plan.Owner)
                || !PrivateStorage(method, storage, plan)) continue;
            var proof = new Proof(method, plan, storage, dictionary, new(block, index));
            if (!proof.Run()) continue;
            proof.Apply(); RemoveDeadBufferReads(method, plan.Enumerator); changed = true;
            break;
        }
        return changed;
    }

    private static void RemoveDeadBufferReads(MethodAnalysisContext method, TypeAnalysisContext type)
    {
        var body = method.ControlFlowGraph!.Instructions;
        foreach (var instruction in body)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable value, MemoryOperand {
                    Base: LocalVariable buffer, Index: null, Scale: 0, WidthBits: 128, RequiredAlignment: 0,
                    IsLocalStorage: false, Addend: 0 } ] }
                || buffer.Type == null || !NativeMethodInfoDispatchRecovery.SameType(buffer.Type, type)
                || body.Count(other => ReferenceEquals(other.Destination, value)) != 1
                || body.Any(other => !ReferenceEquals(other, instruction) && DeadCodeEliminator.UsedLocals(other).Contains(value))
                || !NativeStackReturnBuffers.IsUnescapedPrivateBuffer(method, buffer)) continue;
            // Its complete managed result was already copied to private value
            // storage. An unused in-bounds vector read of that return buffer
            // cannot fault or expose its bits.
            instruction.OpCode = OpCode.Nop; instruction.SetOperands();
        }
    }

    private static LocalVariable? Receiver(IOperand operand) => operand switch
    {
        FieldReference field => field.Local,
        MemoryOperand { Base: LocalVariable local, Index: null, Scale: 0 } => local,
        _ => null,
    };

    private static bool PrivateStorage(MethodAnalysisContext method, LocalVariable storage, NativeKeyEnumeratorContract.Plan plan)
    {
        if (!storage.Register.IsStorage || storage.ParameterIndex != null
            || !storage.Register.Name.StartsWith("native_stack_copy_", StringComparison.Ordinal)) return false;
        var initializes = 0;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (!Instruction.EnumerateOperandLocals(operand).Contains(storage)) continue;
            if (operand is FieldReference field && ReferenceEquals(field.Local, storage) && !field.Field.IsStatic) continue;
            if (operand is MemoryOperand { Base: LocalVariable local, Index: null, Scale: 0, IsLocalStorage: false,
                RequiredAlignment: 0 } && ReferenceEquals(local, storage)) continue;
            if (index == 0 && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] }
                && ReferenceEquals(destination, storage) && source.Type != null
                && NativeMethodInfoDispatchRecovery.SameType(source.Type, plan.Enumerator)
                && NativeStackReturnBuffers.IsUnescapedPrivateBuffer(method, source)) { initializes++; continue; }
            if (operand is AddressOf { Target: LocalVariable addressed } && ReferenceEquals(addressed, storage)
                && instruction.IsCall && index == (instruction.OpCode == OpCode.Call ? 2 : 1)
                && instruction.Operands[0] is MethodAnalysisContext target && target.DeclaringType != null
                && NativeMethodInfoDispatchRecovery.SameType(target.DeclaringType, plan.Enumerator)
                && target.Parameters.Count == 0 && !target.IsStatic
                && (NativeMethodInfoDispatchRecovery.SameMethod(target, plan.MoveNext)
                    || NativeMethodInfoDispatchRecovery.SameMethod(target, plan.CurrentGetter))) continue;
            return false;
        }
        return initializes == 1;
    }

    private sealed class Proof(MethodAnalysisContext method, NativeKeyEnumeratorContract.Plan plan, LocalVariable storage,
        LocalVariable dictionary, Location start)
    {
        private readonly ISILControlFlowGraph graph = method.ControlFlowGraph!;
        private readonly HashSet<Instruction> region = new();
        private readonly HashSet<Block> blocks = new();
        private Location? success, loopHead;
        private Block? failure;
        private State? cycle;
        private int budget;

        internal bool Run()
        {
            if (!Walk(start, new State()) || success == null || failure == null || cycle == null || loopHead == null) return false;
            // Prove the carried index on a second symbolic iteration. This
            // checks the native loop's copies as well as its first entry.
            var next = cycle.Copy(); next.Phase = 2; next.IndexStored = next.CurrentStored = next.SawEntries = next.SawCount = false;
            foreach (var local in next.Values.Keys.ToArray())
            {
                var value = next.Values[local];
                next.Values[local] = value.Kind switch {
                    Kind.NextIndex => new(Kind.Index), Kind.SignedNextIndex => new(Kind.SignedIndex),
                    Kind.Index or Kind.SignedIndex or Kind.TwiceIndex or Kind.ThreeIndex or Kind.EntryOffset or Kind.EntryPointer or Kind.Key or Kind.Hash => new(Kind.Unknown),
                    _ => value,
                };
            }
            if (!Walk(loopHead.Value, next, repeat: true)) return false;
            var internalLocals = new HashSet<LocalVariable>(region.Select(instruction => instruction.Destination).OfType<LocalVariable>());
            foreach (var instruction in graph.Instructions)
            {
                if (region.Contains(instruction)) continue;
                if (DeadCodeEliminator.UsedLocals(instruction).Any(internalLocals.Contains)) return false;
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    var operand = instruction.Operands[index];
                    if (!Instruction.EnumerateOperandLocals(operand).Contains(storage)) continue;
                    if (index == 0 && instruction.OpCode == OpCode.Move && ReferenceEquals(operand, storage)) continue;
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, _] } && index == 1
                        && NativeKeyEnumeratorContract.Field(operand, storage, plan.Current)) continue;
                    if (operand is AddressOf && instruction.IsCall) continue;
                    return false;
                }
            }
            foreach (var block in blocks)
                if (!ReferenceEquals(block, start.Block) && block.Predecessors.Any(previous => !blocks.Contains(previous))) return false;
            var initializes = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.Move && ReferenceEquals(instruction.Destination, storage));
            var home = graph.FindBlockByInstruction(initializes)!;
            var dom = new DominatorInfo(graph);
            return home == start.Block ? home.Instructions.IndexOf(initializes) < start.Index : dom.Dominates(home, start.Block);
        }

        private bool Walk(Location cursor, State state, bool repeat = false)
        {
            var seen = new HashSet<Location>();
            while (++budget < 1000 && seen.Add(cursor))
            {
                var block = cursor.Block;
                if (cursor.Index >= block.Instructions.Count)
                {
                    if (block.Successors is not [{ } next]) return false;
                    cursor = new(next, 0); continue;
                }
                var instruction = block.Instructions[cursor.Index];
                if (state.Phase == 6 && state.IndexStored && state.CurrentStored
                    && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, var input] }
                    && NativeKeyEnumeratorContract.Field(input, storage, plan.Current))
                {
                    if (success != null && success.Value != cursor) return false;
                    success = cursor; return true;
                }
                if (state.Phase == 7 && state.IndexStored && state.CurrentStored && instruction.OpCode == OpCode.Jump)
                {
                    var exit = Target(instruction); if (exit == null || blocks.Contains(exit)) return false;
                    if (failure != null && !ReferenceEquals(failure, exit)) return false;
                    region.Add(instruction); blocks.Add(block); failure = exit; return true;
                }
                if (state.Phase == 2 && instruction is { OpCode: OpCode.Move, Operands: [_, var count] }
                    && NativeKeyEnumeratorContract.Field(count, dictionary, plan.Count))
                    loopHead ??= cursor;
                region.Add(instruction); blocks.Add(block);
                if (blocks.Count > 24) return false;
                if (instruction.OpCode == OpCode.Nop) { cursor = new(block, cursor.Index + 1); continue; }
                if (instruction.OpCode == OpCode.Jump)
                { var target = Target(instruction); if (target == null) return false; cursor = new(target, 0); continue; }
                if (instruction.OpCode == OpCode.ConditionalJump)
                {
                    if (block.Successors.Count != 2 || cursor.Index != block.Instructions.Count - 1) return false;
                    var test = Read(instruction.Operands[1], state);
                    var target = Target(instruction); if (target == null || !block.Successors.Contains(target)) return false;
                    var other = block.Successors.Single(next => !ReferenceEquals(next, target));
                    var yes = test.Inverted ? other : target; var no = test.Inverted ? target : other;
                    switch (state.Phase)
                    {
                        case 0 when test.Kind == Kind.DictionaryNull:
                            if (!Throws(yes, "System.NullReferenceException")) return false;
                            state.Phase = 1; cursor = new(no, 0); break;
                        case 1 when test.Kind == Kind.VersionsEqual:
                            if (!Throws(no, null)) return false;
                            state.Phase = 2; cursor = new(yes, 0); break;
                        case 2 when test.Kind == Kind.IndexBelowCount && state.SawCount:
                            var empty = state.Copy(); empty.Phase = 7;
                            if (!Walk(new(no, 0), empty, repeat)) return false;
                            state.Phase = 3; cursor = new(yes, 0); break;
                        case 3 when test.Kind == Kind.EntriesNull && state.IndexStored && state.SawEntries:
                            if (!Throws(yes, "System.NullReferenceException")) return false;
                            state.Phase = 4; cursor = new(no, 0); break;
                        case 4 when test.Kind == Kind.IndexBelowLength:
                            if (!Throws(no, "System.IndexOutOfRangeException")) return false;
                            state.Phase = 5; cursor = new(yes, 0); break;
                        case 5 when test.Kind == Kind.HashNegative:
                            if (loopHead == null || !Backedge(new(yes, 0), state.Copy(), loopHead.Value)) return false;
                            state.Phase = 6; cursor = new(no, 0); break;
                        default: return false;
                    }
                    continue;
                }
                if (!Execute(instruction, state)) return false;
                cursor = new(block, cursor.Index + 1);
            }
            return false;
        }

        private bool Backedge(Location cursor, State state, Location head)
        {
            var seen = new HashSet<Location>();
            while (++budget < 1000 && seen.Add(cursor))
            {
                if (cursor == head) { cycle = state; return state.IndexStored && !state.CurrentStored; }
                var block = cursor.Block;
                if (cursor.Index >= block.Instructions.Count)
                { if (block.Successors is not [{ } next]) return false; cursor = new(next, 0); continue; }
                var instruction = block.Instructions[cursor.Index]; region.Add(instruction); blocks.Add(block);
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump)
                {
                    if (instruction.OpCode == OpCode.Jump) { var next = Target(instruction); if (next == null) return false; cursor = new(next, 0); }
                    else cursor = new(block, cursor.Index + 1);
                    continue;
                }
                // The loop bridge carries only the newly incremented index.
                if (instruction.OpCode is not (OpCode.Move or OpCode.IntegerExtract or OpCode.IntegerInsert)
                    || instruction.Destination is not LocalVariable || instruction.SourcesAndConstants.Any(operand => operand is FieldReference or MemoryOperand)
                    || !Execute(instruction, state)) return false;
                cursor = new(block, cursor.Index + 1);
            }
            return false;
        }

        private bool Execute(Instruction instruction, State state)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [var output, var storedInput] } && output is not LocalVariable)
            {
                var storedValue = Read(storedInput, state);
                if (NativeKeyEnumeratorContract.Field(output, storage, plan.Index)
                    && !state.IndexStored && storedValue.Kind == (state.Phase == 7 ? Kind.CountPlusOne : Kind.NextIndex)
                    && state.Phase is 3 or 7) { state.IndexStored = true; return true; }
                if (NativeKeyEnumeratorContract.Field(output, storage, plan.Current) && !state.CurrentStored
                    && (state.Phase == 6 && storedValue.Kind == Kind.Key || state.Phase == 7 && storedValue.Kind == Kind.Zero))
                { state.CurrentStored = true; return true; }
                return false;
            }
            if (instruction.Destination is not LocalVariable local) return false;
            var operands = instruction.Operands;
            if (operands.Skip(1).Any(operand => operand is FieldReference or MemoryOperand or ArrayLength
                && Read(operand, state).Kind == Kind.Unknown)) return false;
            Value value;
            switch (instruction.OpCode)
            {
                case OpCode.Move: value = Read(operands[1], state); break;
                case OpCode.IntegerInsert when operands is [_, _, var input, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }]:
                    value = Read(input, state); break;
                case OpCode.IntegerExtract when operands is [_, var input, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }, Immediate sign]:
                    value = Read(input, state);
                    if (sign.Value == 1 && value.Kind == Kind.Index) value = new(Kind.SignedIndex);
                    else if (sign.Value == 1 && value.Kind == Kind.NextIndex) value = new(Kind.SignedNextIndex);
                    else if (sign.Value == 0 && value.Kind == Kind.SignedIndex) value = new(Kind.Index);
                    else if (sign.Value == 0 && value.Kind == Kind.SignedNextIndex) value = new(Kind.NextIndex);
                    break;
                case OpCode.Add:
                    var left = Read(operands[1], state).Kind; var right = Read(operands[2], state).Kind;
                    value = (left, right) switch {
                        (Kind.Index, Kind.One) or (Kind.One, Kind.Index) => new(Kind.NextIndex),
                        (Kind.Count, Kind.One) or (Kind.One, Kind.Count) => new(Kind.CountPlusOne),
                        (Kind.SignedIndex, Kind.TwiceIndex) or (Kind.TwiceIndex, Kind.SignedIndex) => new(Kind.ThreeIndex),
                        (Kind.Entries, Kind.EntryOffset) or (Kind.EntryOffset, Kind.Entries) => new(Kind.EntryPointer),
                        _ => new(Kind.Unknown),
                    }; break;
                case OpCode.Multiply:
                    var source = Read(operands[1], state).Kind;
                    value = source == Kind.SignedIndex && operands[2] is Immediate { Value: 2 } ? new(Kind.TwiceIndex)
                        : source == Kind.ThreeIndex && operands[2] is Immediate { Value: 8 } ? new(Kind.EntryOffset) : new(Kind.Unknown);
                    break;
                case OpCode.Not:
                    value = Read(operands[1], state); value = value with { Inverted = !value.Inverted }; break;
                case OpCode.CheckNotEqual when operands[2] is Immediate { Value: 0 }: value = Read(operands[1], state); break;
                case OpCode.IntegerCompareFlag:
                    var a = Read(operands[1], state).Kind; var b = Read(operands[2], state).Kind;
                    value = operands[3] is Immediate { Value: 32 } && operands[4] is Immediate flag ? (a, b, flag.Value) switch {
                        (Kind.Version, Kind.DictionaryVersion, 0) or (Kind.DictionaryVersion, Kind.Version, 0) => new(Kind.VersionsEqual),
                        (Kind.Index, Kind.Count, 1) => new(Kind.IndexBelowCount),
                        (Kind.SignedIndex, Kind.Length, 1) or (Kind.Index, Kind.Length, 1) => new(Kind.IndexBelowLength),
                        (Kind.Hash, Kind.Zero, 3) => new(Kind.HashNegative),
                        _ => new(Kind.Unknown),
                    } : new(Kind.Unknown); break;
                case OpCode.IntegerTestFlag:
                    var tested = Read(operands[1], state); var second = Read(operands[2], state);
                    value = operands[3] is Immediate { Value: 64 } && operands[4] is Immediate { Value: 0 } && tested == second
                        ? tested.Kind switch { Kind.Dictionary => new(Kind.DictionaryNull), Kind.Entries => new(Kind.EntriesNull), _ => new(Kind.Unknown) }
                        : new(Kind.Unknown); break;
                default: return false;
            }
            state.Values[local] = value;
            return true;
        }

        private Value Read(IOperand operand, State state)
        {
            if (operand is Immediate constant) return new(constant.Value == 0 ? Kind.Zero : constant.Value == 1 ? Kind.One : Kind.Unknown);
            if (operand is LocalVariable local) return state.Values.TryGetValue(local, out var value) ? value : new(Kind.Unknown);
            if (NativeKeyEnumeratorContract.Field(operand, storage, plan.Owner) && state.Phase == 0) return new(Kind.Dictionary);
            if (NativeKeyEnumeratorContract.Field(operand, storage, plan.Version) && state.Phase == 1) return new(Kind.Version);
            if (NativeKeyEnumeratorContract.Field(operand, dictionary, plan.DictionaryVersion) && state.Phase == 1) return new(Kind.DictionaryVersion);
            if (NativeKeyEnumeratorContract.Field(operand, storage, plan.Index) && state.Phase == 2) return new(Kind.Index);
            if (NativeKeyEnumeratorContract.Field(operand, dictionary, plan.Count) && state.Phase is 2 or 7)
            { state.SawCount = true; return new(Kind.Count); }
            if (NativeKeyEnumeratorContract.Field(operand, dictionary, plan.Entries) && state.Phase == 3)
            { state.SawEntries = true; return new(Kind.Entries); }
            if (operand is ArrayLength length && Read(length.Array, state).Kind == Kind.Entries && state.Phase == 4) return new(Kind.Length);
            if (operand is MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0, IsLocalStorage: false,
                    IsFloatingPoint: false, RequiredAlignment: 0, SignExtend: false, ClearUpper32: false } memory
                && Read(pointer, state).Kind == Kind.EntryPointer)
            {
                if (memory.Addend == 32 && memory.WidthBits == 32 && state.Phase == 5) return new(Kind.Hash);
                if (memory.Addend == 40 && memory.WidthBits == 64 && state.Phase == 6) return new(Kind.Key);
            }
            return new(Kind.Unknown);
        }

        private Block? Target(Instruction instruction) => instruction.Operands[0] switch {
            Block block => block, Instruction target => graph.FindBlockByInstruction(target), _ => null,
        };

        private bool Throws(Block block, string? type)
        {
            var body = block.Instructions.Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
            if (body.Length != 1) return false;
            var instruction = body[0];
            if (type == null) return instruction is { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext target] }
                && target.UnderlyingPointer == plan.VersionThrow;
            return instruction.OpCode == OpCode.Throw && instruction.Operands.Count == 1 && instruction.Operands[0] switch {
                MethodAnalysisContext constructor => constructor.Name == ".ctor" && constructor.DeclaringType != null
                    && ReferenceEquals(constructor.DeclaringType, method.AppContext.AssembliesByName["mscorlib"].GetTypeByFullName(type)),
                TypeAnalysisContext thrown => ReferenceEquals(thrown, method.AppContext.AssembliesByName["mscorlib"].GetTypeByFullName(type)),
                _ => false,
            };
        }

        internal void Apply()
        {
            var boundary = success!.Value;
            var tail = new Block { ID = graph.Blocks.Max(block => block.ID) + 1,
                Instructions = boundary.Block.Instructions.Skip(boundary.Index).ToList(), Successors = boundary.Block.Successors.ToList() };
            graph.Blocks.Add(tail);
            foreach (var next in tail.Successors)
                for (var index = 0; index < next.Predecessors.Count; index++)
                    if (ReferenceEquals(next.Predecessors[index], boundary.Block)) next.Predecessors[index] = tail;
            var name = "TEMP_KEY_ENUMERATOR_RESULT_" + start.Block.ID;
            while (method.Locals.Any(local => local.Register.Name == name)) name += "_";
            var result = new LocalVariable(name, new Register(null, name), method.AppContext.SystemTypes.SystemBooleanType); method.Locals.Add(result);
            var call = start.Block.Instructions[start.Index];
            start.Block.Instructions.RemoveRange(start.Index, start.Block.Instructions.Count - start.Index);
            call.OpCode = OpCode.Call; call.SetOperands(plan.MoveNext, result, new AddressOf(storage)); call.ManagedCallTarget = plan.MoveNext;
            start.Block.Instructions.Add(call);
            var done = new LocalVariable(name + "_DONE", new Register(null, name + "_DONE"), method.AppContext.SystemTypes.SystemBooleanType); method.Locals.Add(done);
            start.Block.Instructions.Add(new Instruction(0, OpCode.Not, done, result));
            start.Block.Instructions.Add(new Instruction(0, OpCode.ConditionalJump, failure!, done));
            start.Block.Successors.Clear(); start.Block.Successors.Add(tail); start.Block.Successors.Add(failure!);
            tail.Predecessors.Add(start.Block);
            foreach (var instruction in graph.Instructions.Where(instruction => !region.Contains(instruction)))
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] }
                    && NativeKeyEnumeratorContract.Field(source, storage, plan.Current))
                {
                    instruction.OpCode = OpCode.Call; instruction.SetOperands(plan.CurrentGetter, destination, new AddressOf(storage));
                    instruction.ManagedCallTarget = plan.CurrentGetter; destination.Type = plan.Current.FieldType;
                }
            foreach (var block in graph.Blocks) block.Predecessors.Clear();
            foreach (var block in graph.Blocks)
                foreach (var next in block.Successors) if (!next.Predecessors.Contains(block)) next.Predecessors.Add(block);
            graph.RemoveUnreachableBlocks();
            foreach (var block in graph.Blocks) block.CalculateBlockType();
            method.DominatorInfo = new DominatorInfo(graph);
        }
    }
}
