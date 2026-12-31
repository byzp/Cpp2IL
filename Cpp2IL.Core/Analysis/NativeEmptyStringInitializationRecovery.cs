using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Only slots admitted by the complete native empty-string protocol are
// registered. Ordinary callers and the recognized getters share the same
// pointer storage and literal cache; the caller retains its guard and fence.
internal static class NativeEmptyStringInitializationRecovery
{
    private const string StateKey = "NativeEmptyStringInitializers";
    private sealed record Storage(FieldAnalysisContext Slot, FieldAnalysisContext Cache, MethodAnalysisContext Initializer);

    internal static void Install(ApplicationAnalysisContext app, IEnumerable<(FieldAnalysisContext Slot, FieldAnalysisContext Cache)> values)
    {
        var slots = new Dictionary<ulong, Storage>();
        foreach (var (slot, cache) in values)
        {
            var address = ulong.Parse(slot.Name.Substring("Slot_".Length), System.Globalization.NumberStyles.HexNumber,
                System.Globalization.CultureInfo.InvariantCulture);
            if (slots.ContainsKey(address)) continue;
            var initializer = ((InjectedTypeAnalysisContext)slot.DeclaringType).InjectMethodContext("Initialize" + slot.Name, app.SystemTypes.SystemStringType,
                MethodAttributes.Public | MethodAttributes.Static);
            slots.Add(address, new Storage(slot, cache, initializer));
        }
        app.PutExtraData(StateKey, slots);
    }

    internal static bool TryFill(MethodAnalysisContext context, MethodDefinition method)
    {
        if (context.AppContext.GetExtraData<Dictionary<ulong, Storage>>(StateKey) is not { } slots) return false;
        var storage = slots.Values.FirstOrDefault(value => ReferenceEquals(value.Initializer, context));
        if (storage == null) return false;
        NativeEmptyStringGetterRecovery.FillInitializer(method, storage.Slot, storage.Cache);
        return true;
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.GetExtraData<Dictionary<ulong, Storage>>(StateKey) is not { Count: > 0 } slots) return false;
        var cfg = method.ControlFlowGraph!;
        var modified = false;
        foreach (var instruction in cfg.Instructions)
        {
            if (!instruction.IsCall || instruction.IsVirtualCall || instruction.IsNonReturning || instruction.HasNativeReturnBuffer
                || instruction.Operands[0] is not StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata" }) continue;
            var start = instruction.OpCode == OpCode.Call ? 2 : 1;
            if (instruction.Operands.Count <= start || instruction.Operands[start] is not Immediate address
                || !slots.TryGetValue(address.UnsignedValue, out var storage)
                || instruction.Operands.Skip(start + 1).Any(operand => operand is not (LocalVariable or Immediate))
                || instruction.NativeArgumentRegisters is { } registers
                    && (registers.Count != instruction.Operands.Count - start || registers[0] != "rcx")
                || instruction.OpCode == OpCode.Call && instruction.Operands[1] is not LocalVariable { Type: null or { FullName: "System.String" } }) continue;
            if (instruction.OpCode == OpCode.Call)
            {
                var result = (LocalVariable)instruction.Operands[1];
                result.Type = method.AppContext.SystemTypes.SystemStringType;
                instruction.SetOperands(storage.Initializer, result);
            }
            else instruction.SetOperands(storage.Initializer);
            instruction.NativeArgumentRegisters = null;
            modified = true;
        }

        if (!cfg.Instructions.Any(instruction => instruction is { OpCode: OpCode.Move, Operands: [LocalVariable,
                MemoryOperand { Base: null, Index: null, Scale: 0 } memory] } && slots.ContainsKey(unchecked((ulong)memory.Addend)))) return modified;

        // An uninitialized slot contains an encoded native token, not a null
        // string. Resolve a read only after initialization on every incoming
        // path. Calls and writes with unproven effects invalidate the fact.
        var reachable = new HashSet<Block>();
        var pending = new Stack<Block>(); pending.Push(cfg.EntryBlock);
        while (pending.Count != 0)
        {
            var block = pending.Pop();
            if (!reachable.Add(block)) continue;
            foreach (var successor in block.Successors) pending.Push(successor);
        }
        var initializedBy = slots.ToDictionary(pair => pair.Value.Initializer, pair => pair.Key);
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        // If a proven metadata initialization flag guard branches to `bypass` on `Flag != 0`,
        // every empty-string slot proven to be initialized before `Flag = 1` is guaranteed
        // initialized on that bypass edge (never on arbitrary unproven branch conditions).
        var bypassEdgeSlots = new Dictionary<(Block Guard, Block Bypass), HashSet<ulong>>();
        foreach (var guard in cfg.Blocks.Where(reachable.Contains))
        {
            if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump } jump) continue;
            if (FlagGuardPredicate(jump.Operands[1], definitions, new HashSet<LocalVariable>()) is not { } pred) continue;
            if (MetadataInitializationFlagRecovery.GetProvenSlotsForFlag(method.AppContext, pred.FlagField) is not { Count: > 0 } provenForFlag) continue;
            var matchedSlots = new HashSet<ulong>(provenForFlag.Where(slots.ContainsKey));
            if (matchedSlots.Count == 0) continue;
            var target = jump.Operands[0] switch
            {
                Block b => b,
                Instruction ins => cfg.FindBlockByInstruction(ins),
                _ => null,
            };
            if (target == null || !guard.Successors.Contains(target)) continue;
            var other = guard.Successors.Single(s => s != target);
            var bypass = pred.IsZero ? other : target;
            bypassEdgeSlots[(guard, bypass)] = matchedSlots;
        }

        var flagProvenSlots = new HashSet<ulong>(bypassEdgeSlots.Values.SelectMany(s => s));
        var incoming = reachable.ToDictionary(block => block, block => block == cfg.EntryBlock ? new HashSet<ulong>() : new HashSet<ulong>(slots.Keys));
        var outgoing = reachable.ToDictionary(block => block, _ => new HashSet<ulong>(slots.Keys));
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in cfg.Blocks.Where(reachable.Contains))
            {
                var state = new HashSet<ulong>();
                if (block != cfg.EntryBlock)
                {
                    var predecessors = block.Predecessors.Where(reachable.Contains).ToArray();
                    if (predecessors.Length != 0)
                    {
                        var firstEdge = new HashSet<ulong>(outgoing[predecessors[0]]);
                        if (bypassEdgeSlots.TryGetValue((predecessors[0], block), out var extra0)) firstEdge.UnionWith(extra0);
                        state.UnionWith(firstEdge);
                        foreach (var predecessor in predecessors.Skip(1))
                        {
                            var edge = new HashSet<ulong>(outgoing[predecessor]);
                            if (bypassEdgeSlots.TryGetValue((predecessor, block), out var extra)) edge.UnionWith(extra);
                            state.IntersectWith(edge);
                        }
                    }
                }
                if (!incoming[block].SetEquals(state)) { incoming[block] = new HashSet<ulong>(state); changed = true; }
                foreach (var instruction in block.Instructions) Transfer(instruction, state);
                if (!outgoing[block].SetEquals(state)) { outgoing[block] = state; changed = true; }
            }
        }
        foreach (var block in cfg.Blocks.Where(reachable.Contains))
        {
            var state = new HashSet<ulong>(incoming[block]);
            foreach (var instruction in block.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: null or { FullName: "System.String" } } result,
                        MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false, SignExtend: false } memory] }
                    && state.Contains(unchecked((ulong)memory.Addend)) && slots.TryGetValue(unchecked((ulong)memory.Addend), out var storage))
                {
                    var owner = new LocalVariable("nativeImage", new Register(null, "nativeImage"), storage.Slot.DeclaringType);
                    instruction.SetOperand(1, new FieldReference(storage.Slot, owner, 0));
                    result.Type = method.AppContext.SystemTypes.SystemStringType;
                    modified = true;
                }
                Transfer(instruction, state);
            }
        }
        return modified;

        void Transfer(Instruction instruction, HashSet<ulong> state)
        {
            if (instruction.IsCall)
            {
                if (instruction.Operands[0] is MethodAnalysisContext target)
                {
                    if (initializedBy.TryGetValue(target, out var address)) state.Add(address);
                    // A resolved managed method cannot write an uninitialized native encoded token
                    // back into a registered empty-string slot; keep proven slot initialization facts.
                }
                else state.IntersectWith(flagProvenSlots);
            }
            else if (instruction.OpCode == OpCode.IndirectCall) state.IntersectWith(flagProvenSlots);
            else if (instruction.OpCode is OpCode.Newobj or OpCode.NewException
                or OpCode.NewArr or OpCode.Box or OpCode.RunClassConstructor)
                state.IntersectWith(flagProvenSlots);
            if (instruction.OpCode == OpCode.Move && instruction.Operands[0] is MemoryOperand memory)
            {
                if (memory.IsLocalStorage && memory.Base is LocalVariable && memory.Index == null && memory.Scale == 0)
                    return;
                if (memory.Base != null || memory.Index != null || memory.WidthBits <= 0) state.Clear();
                else state.RemoveWhere(address => unchecked((ulong)memory.Addend) >= address
                    ? unchecked((ulong)memory.Addend) - address < 8
                    : address - unchecked((ulong)memory.Addend) < (ulong)((memory.WidthBits + 7) / 8));
            }
            else if (instruction.Operands.Count != 0 && instruction.Operands[0] is FieldReference field)
                state.RemoveWhere(address => ReferenceEquals(slots[address].Slot, field.Field));
            else if (instruction.OpCode is OpCode.AtomicOr or OpCode.CompareExchange) state.Clear();
        }
    }

    private static (FieldAnalysisContext FlagField, bool IsZero)? FlagGuardPredicate(IOperand operand,
        Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> seen)
    {
        if (operand is FieldReference direct && IsFlagField(direct.Field)) return (direct.Field, false);
        if (operand is not LocalVariable local || !seen.Add(local) || !definitions.TryGetValue(local, out var def)) return null;
        if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) return FlagGuardPredicate(src, definitions, seen);
        if (def is { OpCode: OpCode.Not, Operands: [_, var inner] } && FlagGuardPredicate(inner, definitions, seen) is { } inv)
            return (inv.FlagField, !inv.IsZero);
        if (def is { OpCode: OpCode.IntegerCompareFlag, Operands: [_, var lhs, Immediate { Value: 0 }, Immediate { Value: 8 }, Immediate { Value: (int)IntegerFlag.Zero }] }
            && ResolveFlagField(lhs, definitions) is { } cmpFlag)
            return (cmpFlag, true);
        if (def is { OpCode: OpCode.IntegerTestFlag, Operands: [_, var tLeft, var tRight, Immediate { Value: 8 }, Immediate { Value: (int)IntegerFlag.Zero }] }
            && ReferenceEquals(tLeft, tRight) && ResolveFlagField(tLeft, definitions) is { } testFlag)
            return (testFlag, true);
        if (def is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] })
        {
            var isZero = def.OpCode == OpCode.CheckEqual;
            if (b is Immediate { Value: 0 } && ResolveFlagField(a, definitions) is { } f1) return (f1, isZero);
            if (a is Immediate { Value: 0 } && ResolveFlagField(b, definitions) is { } f2) return (f2, isZero);
        }
        return null;
    }

    private static FieldAnalysisContext? ResolveFlagField(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
            operand = src;
        return operand is FieldReference f && IsFlagField(f.Field) ? f.Field : null;
    }

    private static bool IsFlagField(FieldAnalysisContext field) =>
        field.IsStatic && field.DeclaringType.DeclaringAssembly.Name == MetadataInitializationFlagRecovery.AssemblyName
        && field.Name.StartsWith("Flag_", System.StringComparison.Ordinal);

    internal static bool IsSlot(ApplicationAnalysisContext app, ulong address) =>
        app.GetExtraData<Dictionary<ulong, Storage>>(StateKey)?.ContainsKey(address) == true;
}
