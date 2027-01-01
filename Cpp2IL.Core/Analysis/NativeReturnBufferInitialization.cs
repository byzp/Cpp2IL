using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

// Managed locals start at zero. Never let that stand in for bytes that native
// code actually reads from an unwritten stack region.
internal static class NativeReturnBufferInitialization
{
    private sealed record Summary(HashSet<int> Required, HashSet<int> Written);
    private const string Key = "NativeReturnBufferInitializationSummary";

    internal static void Verify(MethodAnalysisContext method, IReadOnlyDictionary<string, TypeAnalysisContext> storageTypes,
        IReadOnlyDictionary<Instruction, MethodAnalysisContext>? indirectTargets = null)
    {
        var graph = method.ControlFlowGraph!;
        var sizes = storageTypes.ToDictionary(pair => pair.Key, pair => checked((int)TypeSizes.UnboxedSizeInCaller(pair.Value,
            method.AppContext.Binary.PointerSizeBytes, method)));
        var valueArguments = method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackValueArguments.TypesKey);
        var escapedAt = FindEscapedBuffersAtInstructions(graph, sizes.Keys,
            trackVolatileKills: method.AppContext.InstructionSet is X86InstructionSet,
            windows: method.AppContext.Binary is LibCpp2IL.PE.PE, indirectTargets);
        var universe = new HashSet<(string, int)>(sizes.SelectMany(pair => Enumerable.Range(0, pair.Value).Select(offset => (pair.Key, offset))));
        var outputs = graph.Blocks.ToDictionary(block => block, block => block == graph.EntryBlock ? new HashSet<(string, int)>() : new HashSet<(string, int)>(universe));
        var inputs = new Dictionary<Block, HashSet<(string, int)>>();
        var queue = new Queue<Block>(graph.Blocks); var queued = new HashSet<Block>(graph.Blocks);
        var visits = 0;
        while (queue.Count > 0)
        {
            if (++visits > 500000) throw new DecompilerException("Native return-buffer initialization analysis did not settle");
            var block = queue.Dequeue(); queued.Remove(block);
            var state = block == graph.EntryBlock || block.Predecessors.Count == 0 ? new HashSet<(string, int)>() : new HashSet<(string, int)>(universe);
            foreach (var predecessor in block.Predecessors) state.IntersectWith(outputs[predecessor]);
            inputs[block] = new HashSet<(string, int)>(state);
            foreach (var instruction in block.Instructions) Transfer(instruction, state, validate: false);
            if (state.SetEquals(outputs[block])) continue;
            outputs[block] = state;
            foreach (var successor in block.Successors) if (queued.Add(successor)) queue.Enqueue(successor);
        }
        foreach (var block in graph.Blocks)
        {
            var state = inputs[block];
            foreach (var instruction in block.Instructions) Transfer(instruction, state, validate: true);
        }

        void Transfer(Instruction instruction, HashSet<(string, int)> initialized, bool validate)
        {
            var writes = new List<(string, int)>();
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                if (validate && instruction.Operands[index] is AddressOf { Target: MemoryOperand
                    { ValueViewType: not null, IsLocalStorage: true, Base: Register viewOwner } view }
                    && sizes.ContainsKey(viewOwner.Name))
                    foreach (var offset in Enumerable.Range(checked((int)view.Addend), view.WidthBits / 8))
                        if (!initialized.Contains((viewOwner.Name, offset)))
                            throw new DecompilerException("Native value view reads an uninitialized stack byte");
                if (instruction.Operands[index] is Register { IsStorage: true } whole && sizes.TryGetValue(whole.Name, out var wholeSize))
                {
                    var wholeWrite = instruction.OpCode == OpCode.Move && Equals(instruction.Destination, whole);
                    foreach (var offset in Enumerable.Range(0, wholeSize))
                    {
                        if (!wholeWrite && validate && !initialized.Contains((whole.Name, offset)))
                            throw new DecompilerException("Native value argument reads an uninitialized stack byte");
                        if (wholeWrite) writes.Add((whole.Name, offset));
                    }
                }
                if (instruction.Operands[index] is not MemoryOperand { Base: Register { IsStorage: true } register } memory
                    || !sizes.ContainsKey(register.Name)) continue;
                var width = memory.WidthBits / 8;
                if (width <= 0) throw new DecompilerException("Cannot prove the initialized width of native return-buffer storage");
                var bytes = Enumerable.Range(checked((int)memory.Addend), width);
                var write = index == 0 && instruction.OpCode == OpCode.Move;
                foreach (var offset in bytes)
                {
                    if (!write && validate && !initialized.Contains((register.Name, offset)))
                        throw new DecompilerException("Native return-buffer read depends on an uninitialized stack byte");
                    if (write) writes.Add((register.Name, offset));
                }
            }
            initialized.UnionWith(writes);
            if (instruction is { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext constructor,
                    AddressOf { Target: Register { IsStorage: true } constructed }, ..] }
                && !instruction.IsVirtualCall && sizes.TryGetValue(constructed.Name, out var constructedSize)
                && constructedSize == 8 && storageTypes[constructed.Name].FullName == constructor.DeclaringType?.FullName
                && NativeSmallReferenceStackValues.InitializesCompleteValue(constructor))
                foreach (var offset in Enumerable.Range(0, constructedSize)) initialized.Add((constructed.Name, offset));
            if (instruction.IsCall && valueArguments != null)
            {
                var copied = instruction.Operands.OfType<Register>().Where(register => valueArguments.ContainsKey(register.Name)).ToArray();
                if (copied.GroupBy(register => register.Name).Any(group => group.Count() > 1))
                    throw new DecompilerException("Native value arguments share observable copied storage");
                foreach (var argument in copied)
                {
                    if (instruction.NativeReturnBuffer is AddressOf { Target: Register outputBuffer } && outputBuffer.Name == argument.Name)
                        throw new DecompilerException("Native value argument aliases its call return buffer");
                    if (instruction.Operands.Any(operand => operand switch
                        {
                            AddressOf { Target: Register reference } => reference.Name == argument.Name,
                            AddressOf { Target: MemoryOperand { IsLocalStorage: true, Base: Register reference } } => reference.Name == argument.Name,
                            _ => false,
                        }))
                        throw new DecompilerException("Native value argument aliases a managed reference");
                    // The native callee owns this copy and may change it. A
                    // managed by-value call does not publish those changes.
                    // Require new native writes before any subsequent read.
                    foreach (var offset in Enumerable.Range(0, sizes[argument.Name])) initialized.Remove((argument.Name, offset));
                }
            }
            var bufferIndex = ReturnBufferIndex(instruction, indirectTargets);
            if (bufferIndex < 0 || instruction.Operands[bufferIndex] is not AddressOf { Target: Register { IsStorage: true } buffer }
                || !sizes.TryGetValue(buffer.Name, out var size)) return;
            var target = instruction.OpCode == OpCode.IndirectCall && indirectTargets != null
                && indirectTargets.TryGetValue(instruction, out var indirectTarget) ? indirectTarget : instruction.Operands[0] as MethodAnalysisContext;
            if (target == null && instruction.Operands[0] is Immediate address
                && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                && candidates.Count == 1) target = candidates[0];
            var summary = target != null && !instruction.IsVirtualCall
                ? GetSummaryInCaller(target, method, size, allowEntryOverwrite: !(escapedAt.TryGetValue(instruction, out var esc) && esc.Contains(buffer.Name))
                    && !BufferAliasesOtherCallOperand(instruction, buffer, bufferIndex))
                : Unknown(size);
            if (validate && summary.Required.Any(offset => !initialized.Contains((buffer.Name, offset))))
                throw new DecompilerException("Native callee may read an uninitialized return-buffer byte");
            foreach (var offset in summary.Written) initialized.Add((buffer.Name, offset));
        }
    }

    private static Dictionary<Instruction, HashSet<string>> FindEscapedBuffersAtInstructions(
        ISILControlFlowGraph graph, IEnumerable<string> bufferNames, bool trackVolatileKills, bool windows,
        IReadOnlyDictionary<Instruction, MethodAnalysisContext>? indirectTargets)
    {
        var known = new HashSet<string>(bufferNames);
        var escapedAt = new Dictionary<Instruction, HashSet<string>>();
        if (known.Count == 0) return escapedAt;

        var savedRegisters = new HashSet<string>(StringComparer.Ordinal) { "rbx", "rbp", "r12", "r13", "r14", "r15" };
        if (windows) { savedRegisters.Add("rsi"); savedRegisters.Add("rdi"); }

        // Collect the register number -> register name map once from the CFG so volatile kills preserve callee-saved registers.
        var regNames = new Dictionary<int, string>();
        foreach (var ins in graph.Instructions)
        {
            if (ins.ImplicitDefinition is { } impReg) regNames[impReg.Number] = impReg.Name;
            foreach (var op in ins.Operands)
            {
                if (op is Register r) regNames[r.Number] = r.Name;
                else if (op is AddressOf { Target: Register ar }) regNames[ar.Number] = ar.Name;
                else if (op is MemoryOperand m)
                {
                    if (m.Base is Register mb) regNames[mb.Number] = mb.Name;
                    if (m.Index is Register mi) regNames[mi.Number] = mi.Name;
                }
            }
        }
        var savedNumbers = new HashSet<int>(regNames.Where(pair => savedRegisters.Contains(pair.Value)).Select(pair => pair.Key));

        // Forward flow-sensitive may-alias / may-escape analysis (pre-SSA physical Register.Number).
        var blockOutRegs = graph.Blocks.ToDictionary(b => b, _ => new Dictionary<int, HashSet<string>>());
        var blockOutEsc = graph.Blocks.ToDictionary(b => b, _ => new HashSet<string>());
        var queue = new Queue<Block>(graph.Blocks);
        var queued = new HashSet<Block>(graph.Blocks);
        var visits = 0;

        while (queue.Count > 0)
        {
            if (++visits > 500000)
            {
                // Conservative fallback: mark every buffer escaped at every instruction.
                foreach (var ins in graph.Instructions)
                    escapedAt[ins] = new HashSet<string>(known);
                return escapedAt;
            }
            var block = queue.Dequeue();
            queued.Remove(block);

            var regs = new Dictionary<int, HashSet<string>>();
            var esc = new HashSet<string>();
            if (block != graph.EntryBlock)
            {
                foreach (var pred in block.Predecessors)
                {
                    esc.UnionWith(blockOutEsc[pred]);
                    foreach (var pair in blockOutRegs[pred])
                    {
                        if (!regs.TryGetValue(pair.Key, out var set)) regs[pair.Key] = set = [];
                        set.UnionWith(pair.Value);
                    }
                }
            }

            foreach (var instruction in block.Instructions)
                StepEscape(instruction, regs, esc, known, savedNumbers, trackVolatileKills, indirectTargets, record: null);

            if (SameEscapeState(blockOutRegs[block], blockOutEsc[block], regs, esc)) continue;
            blockOutRegs[block] = regs;
            blockOutEsc[block] = esc;
            foreach (var succ in block.Successors)
                if (queued.Add(succ)) queue.Enqueue(succ);
        }

        // Final recording pass using converged incoming states.
        foreach (var block in graph.Blocks)
        {
            var regs = new Dictionary<int, HashSet<string>>();
            var esc = new HashSet<string>();
            if (block != graph.EntryBlock)
            {
                foreach (var pred in block.Predecessors)
                {
                    esc.UnionWith(blockOutEsc[pred]);
                    foreach (var pair in blockOutRegs[pred])
                    {
                        if (!regs.TryGetValue(pair.Key, out var set)) regs[pair.Key] = set = [];
                        set.UnionWith(pair.Value);
                    }
                }
            }
            foreach (var instruction in block.Instructions)
                StepEscape(instruction, regs, esc, known, savedNumbers, trackVolatileKills, indirectTargets, record: escapedAt);
        }

        return escapedAt;
    }

    private static void StepEscape(Instruction instruction, Dictionary<int, HashSet<string>> regs, HashSet<string> esc,
        HashSet<string> known, HashSet<int> savedNumbers, bool trackVolatileKills,
        IReadOnlyDictionary<Instruction, MethodAnalysisContext>? indirectTargets,
        Dictionary<Instruction, HashSet<string>>? record)
    {
        var bufferIndex = ReturnBufferIndex(instruction, indirectTargets);
        if (instruction.OpCode is OpCode.Invalid or OpCode.NotImplemented)
        {
            foreach (var set in regs.Values) esc.UnionWith(set);
        }
        else
        {
            var destSlot = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
            var hasRegDest = instruction.Destination is Register;
            var isFullWidthInsert = instruction is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] };

            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                if (operand is AddressOf { Target: Register { IsStorage: true } reg } && known.Contains(reg.Name))
                {
                    if (index != bufferIndex
                        && !(instruction.OpCode == OpCode.Move && index == 1 && hasRegDest))
                        esc.Add(reg.Name);
                    continue;
                }
                if (operand is AddressOf { Target: MemoryOperand addressedMem })
                {
                    if (addressedMem.IsLocalStorage && addressedMem.Base is Register { IsStorage: true } storage
                        && known.Contains(storage.Name)) esc.Add(storage.Name);
                    if (addressedMem.Base is Register ab && regs.TryGetValue(ab.Number, out var abNames)) esc.UnionWith(abNames);
                    if (addressedMem.Index is Register ai && regs.TryGetValue(ai.Number, out var aiNames)) esc.UnionWith(aiNames);
                    continue;
                }
                if (operand is Register maybeAlias && regs.TryGetValue(maybeAlias.Number, out var names))
                {
                    if (hasRegDest && index == destSlot) continue;
                    if (instruction.OpCode == OpCode.Move && index == 1 && hasRegDest) continue;
                    if (index == bufferIndex) continue;
                    if (isFullWidthInsert && index == 1) continue;
                    esc.UnionWith(names);
                }
                else if (operand is MemoryOperand { Index: Register memIdx } && regs.TryGetValue(memIdx.Number, out var idxNames))
                {
                    esc.UnionWith(idxNames);
                }
            }
        }

        if (record != null)
            record[instruction] = new HashSet<string>(esc);

        // Compute register alias updates from this instruction.
        HashSet<string>? nextDst = null;
        if (instruction.OpCode == OpCode.Move && instruction.Operands is [Register, AddressOf { Target: Register { IsStorage: true } srcBuf }]
            && known.Contains(srcBuf.Name))
            nextDst = [srcBuf.Name];
        else if (instruction.OpCode == OpCode.Move && instruction.Operands is [Register, Register srcReg]
            && regs.TryGetValue(srcReg.Number, out var copied))
            nextDst = new HashSet<string>(copied);

        HashSet<string>? callReturnAlias = null;
        if (bufferIndex >= 0 && instruction.Operands[bufferIndex] is AddressOf { Target: Register { IsStorage: true } retBuf }
            && known.Contains(retBuf.Name))
            callReturnAlias = [retBuf.Name];

        if ((instruction.IsCall || instruction.OpCode == OpCode.IndirectCall) && trackVolatileKills)
        {
            var volatileKeys = regs.Keys.Where(k => !savedNumbers.Contains(k)).ToArray();
            foreach (var k in volatileKeys) regs.Remove(k);
        }

        if (instruction.Destination is Register dstReg)
        {
            regs.Remove(dstReg.Number);
            if (nextDst != null) regs[dstReg.Number] = nextDst;
            else if (callReturnAlias != null && instruction.OpCode is OpCode.Call or OpCode.IndirectCall) regs[dstReg.Number] = callReturnAlias;
        }
        if (instruction.ImplicitDefinition is { } imp)
        {
            regs.Remove(imp.Number);
            if (callReturnAlias != null && instruction.OpCode == OpCode.CallVoid) regs[imp.Number] = callReturnAlias;
        }
    }

    private static bool SameEscapeState(Dictionary<int, HashSet<string>> prevRegs, HashSet<string> prevEsc,
        Dictionary<int, HashSet<string>> curRegs, HashSet<string> curEsc)
    {
        if (!prevEsc.SetEquals(curEsc) || prevRegs.Count != curRegs.Count) return false;
        foreach (var pair in curRegs)
            if (!prevRegs.TryGetValue(pair.Key, out var prevSet) || !prevSet.SetEquals(pair.Value))
                return false;
        return true;
    }

    private static int ReturnBufferIndex(Instruction instruction, IReadOnlyDictionary<Instruction, MethodAnalysisContext>? indirectTargets) =>
        instruction.HasNativeReturnBuffer ? instruction.Operands.Count - 1
            : instruction.OpCode == OpCode.IndirectCall && instruction.Operands.Count > 2
                && indirectTargets?.ContainsKey(instruction) == true ? 2 : -1;

    private static bool BufferAliasesOtherCallOperand(Instruction call, Register buffer, int bufferIndex)
    {
        for (var i = 0; i < call.Operands.Count; i++)
        {
            if (i == bufferIndex) continue;
            if (call.Operands[i] is AddressOf { Target: Register r } && r.Name == buffer.Name)
                return true;
            if (call.Operands[i] is AddressOf { Target: MemoryOperand { IsLocalStorage: true, Base: Register storage } }
                && storage.Name == buffer.Name)
                return true;
            if (call.Operands[i] is Register r2 && r2.Name == buffer.Name)
                return true;
        }
        return false;
    }

    private static Summary Unknown(int size) => new(new HashSet<int>(Enumerable.Range(0, size)), []);

    private static Summary GetSummaryInCaller(MethodAnalysisContext target, MethodAnalysisContext caller, int size, bool allowEntryOverwrite)
    {
        if (target is not ConcreteGenericMethodAnalysisContext { UnderlyingPointer: 0 } generic
            || caller is not OpenGenericSharedMethodAnalysisContext)
            return GetSummary(target, size, allowEntryOverwrite);
        var types = generic.TypeGenericParameters;
        var arguments = generic.MethodGenericParameters;
        var all = types.Concat(arguments).ToArray();
        if (!all.Any(type => type is GenericParameterTypeAnalysisContext)
            || all.Any(type => type is not GenericParameterTypeAnalysisContext && !MetadataValueProof.IsClosedClassToken(type)
                || !MetadataValueProof.IsValidClassTokenInMethod(type, caller))) return Unknown(size);
        var app = caller.AppContext;
        var objectType = app.SystemTypes.SystemObjectType;
        var native = RuntimeGenericMethodResolution.Resolve(generic.BaseMethodContext,
            types.Select(type => TypeSizes.SubstituteOpenParamsWithObject(type, objectType)).ToArray(),
            arguments.Select(type => TypeSizes.SubstituteOpenParamsWithObject(type, objectType)).ToArray(), true)
            as ConcreteGenericMethodAnalysisContext;
        if (native?.NativeEntryRegistration is not { GenericVariantPtr: not 0 } entry
            || TypeSizes.UnboxedSize(native.ReturnType, app.Binary.PointerSizeBytes) != size
            || !app.Binary.ConcreteGenericMethods.TryGetValue(generic.BaseMethodContext.Definition!, out var registrations)) return Unknown(size);
        // A caller's reference ABI does not establish which specialization a
        // callee uses. Every matching reference registration must share this
        // exact native entry before its initialization proof can be reused.
        foreach (var registration in registrations)
        {
            if (!app.ConcreteGenericMethodsByRef.TryGetValue(registration, out var candidate)) return Unknown(size);
            if (!Matches(types, candidate.TypeGenericParameters) || !Matches(arguments, candidate.MethodGenericParameters)) continue;
            if (candidate.NativeEntryRegistration is not { } actual || actual.GenericVariantPtr != entry.GenericVariantPtr
                || actual.AdjustorThunkPtr != entry.AdjustorThunkPtr) return Unknown(size);
        }
        return GetSummary(native, size, allowEntryOverwrite);

        static bool Matches(IReadOnlyList<TypeAnalysisContext> open, IReadOnlyList<TypeAnalysisContext> closed) =>
            open.Count == closed.Count && open.Zip(closed, (source, candidate) => source is GenericParameterTypeAnalysisContext
                ? !candidate.IsValueType && MetadataValueProof.IsClosedClassToken(candidate)
                : NativeMethodInfoDispatchRecovery.SameType(source, candidate)).All(match => match);
    }

    internal static bool HasCompleteValueOutput(MethodAnalysisContext method)
    {
        var size = checked((int)TypeSizes.UnboxedSize(method.ReturnType, method.AppContext.Binary.PointerSizeBytes));
        if (size <= 0) return false;
        var summary = GetSummary(method, size, allowEntryOverwrite: true);
        return summary.Required.Count == 0 && summary.Written.Count == size;
    }

    private static Summary GetSummary(MethodAnalysisContext method, int size, bool allowEntryOverwrite = false)
    {
        if (method.GetExtraData<Summary>(Key) is { } existing) return existing;
        if (method.AppContext.InstructionSet.CallingConventionResolver?.HiddenReturnBufferRegister(method) is not { } buffer)
            return Unknown(size);
        if (allowEntryOverwrite && NativeRegisterOf(buffer) is { } nativeBuffer
            && X86ReturnBufferEntryOverwrite.OverwritesAllBytes(method, nativeBuffer, size))
            return new Summary([], new HashSet<int>(Enumerable.Range(0, size)));
        IEnumerable<Instruction> instructions;
        if (method.ControlFlowGraph is { } graph)
        {
            // When the method's CFG has branches/calls (e.g. post-Analyze managed CFG in HasCompleteValueOutput),
            // run a forward must-write / may-read dataflow over the CFG instead of failing on any branch!
            if (allowEntryOverwrite && TrySummarizeManagedCfg(method, graph, buffer, size) is { } cfgSummary)
                return cfgSummary;
            var linear = new List<Instruction>(); var visited = new HashSet<Block>(); var block = graph.EntryBlock;
            while (block != graph.ExitBlock)
            {
                if (!visited.Add(block) || block.Successors.Count != 1) return Unknown(size);
                var successor = block.Successors[0];
                foreach (var instruction in block.Instructions)
                {
                    if (instruction.OpCode == OpCode.Jump)
                    {
                        if (!ReferenceEquals(instruction, block.Instructions.Last()) || instruction.Operands[0] switch
                            {
                                Block target => !ReferenceEquals(target, successor),
                                Instruction target => !successor.Instructions.Contains(target),
                                _ => true,
                            }) return Unknown(size);
                    }
                    else linear.Add(instruction);
                }
                block = successor;
            }
            instructions = linear;
        }
        else
        {
            method.EnsureRawBytes();
            if (method.RawBytes.Length == 0) return Unknown(size);
            instructions = method.AppContext.InstructionSet.GetIsilFromMethod(method);
        }
        var body = instructions.ToArray();
        // General calls/branches need interprocedural, path-sensitive summaries.
        // Requiring the original seed preserves them without guessing writes.
        if (body.Length == 0 || body.Any(instruction => instruction.OpCode is not (OpCode.Move or OpCode.Return or OpCode.Nop)
                && !(instruction.Destination is Register or LocalVariable && instruction.OpCode is
                    OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.IntegerInsert or OpCode.IntegerExtract
                    or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag or OpCode.Int32ToFloatSingle or OpCode.FloatToInteger
                    or OpCode.IntegerToFloat or OpCode.FloatConvert or OpCode.FloatArithmetic or OpCode.FloatSqrt or OpCode.PackFloat32Pair)
                && !IsFloatingDivision(instruction) && !IsFloatingBitwise(instruction))
            || !body.Any(instruction => instruction.OpCode == OpCode.Return)) return Unknown(size);
        var aliases = new HashSet<IOperand> { buffer };
        foreach (var operand in body.SelectMany(instruction => instruction.Operands).OfType<LocalVariable>())
            if (operand.Register.Number == buffer.Number && operand.Register.Version == -1) aliases.Add(operand);
        var written = new HashSet<int>(); var required = new HashSet<int>();
        foreach (var instruction in body)
        {
            if (instruction.OpCode is not (OpCode.Move or OpCode.Return or OpCode.Nop)
                && instruction.SourcesAndConstants.Any(aliases.Contains)) return Unknown(size);
            var instructionWrites = new List<int>();
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                (int Offset, int Width)? access = instruction.Operands[index] switch
                {
                    MemoryOperand { Base: { } owner, Index: null, Scale: 0 } memory when aliases.Contains(owner)
                        => (checked((int)memory.Addend), memory.WidthBits / 8),
                    FieldReference field when aliases.Contains(field.Local) => (field.Offset, FieldSize(field)),
                    _ => null,
                };
                if (access is not { } range)
                {
                    // Bound private scalar storage has its own address and
                    // byte-initialization proof. It cannot alias the caller's
                    // output buffer. Opaque pointers still need its seed.
                    if (instruction.Operands[index] is MemoryOperand memory && IsPrivateScalarStorage(memory)) continue;
                    // An untracked pointer can alias the return buffer. This
                    // also covers interior addresses produced by LEA.
                    if (instruction.Operands[index] is MemoryOperand { Base: not null }
                        or AddressOf { Target: MemoryOperand or FieldReference }
                        or FieldReference { Local.Type: null or ByRefTypeAnalysisContext or PointerTypeAnalysisContext }) return Unknown(size);
                    continue;
                }
                if (range.Width <= 0 || range.Offset < 0 || (long)range.Offset + range.Width > size) return Unknown(size);
                foreach (var offset in Enumerable.Range(range.Offset, range.Width))
                    if (index == 0 && instruction.OpCode == OpCode.Move) instructionWrites.Add(offset);
                    else if (!written.Contains(offset)) required.Add(offset);
            }
            written.UnionWith(instructionWrites);
            if (instruction.Destination is { } destination && destination is Register or LocalVariable)
            {
                var alias = instruction.OpCode == OpCode.Move && aliases.Contains(instruction.Operands[1]);
                aliases.Remove(destination);
                if (alias) aliases.Add(destination);
            }
        }
        var summary = new Summary(required, written); method.PutExtraData(Key, summary); return summary;
    }

    // Forward must-write / may-read dataflow over a recovered CFG for `returnBuffer`:
    // proves complete initialization across branches, loops, throws, and managed calls that do not touch `returnBuffer`.
    private static Summary? TrySummarizeManagedCfg(MethodAnalysisContext method, ISILControlFlowGraph graph, Register buffer, int size)
    {
        var aliases = new HashSet<IOperand> { buffer };
        foreach (var op in graph.Instructions.SelectMany(i => i.Operands).OfType<LocalVariable>())
            if (op.Name == "returnBuffer" || (op.Register.Number == buffer.Number && op.Register.Version == -1))
                aliases.Add(op);

        var grew = true;
        while (grew)
        {
            grew = false;
            foreach (var ins in graph.Instructions)
            {
                if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable dst, var src] } && aliases.Contains(src))
                    grew |= aliases.Add(dst);
                else if (ins is { OpCode: OpCode.Phi, Operands: [LocalVariable pDst, ..] }
                    && ins.Operands.Count > 1 && ins.Operands.Skip(1).All(aliases.Contains))
                    grew |= aliases.Add(pDst);
            }
        }

        // Verify `returnBuffer` never escapes via calls, indirect stores, or AddressOf,
        // and no unproven/integer-division instruction can fault or misbehave before completion.
        foreach (var ins in graph.Instructions)
        {
            if (ins.OpCode is OpCode.NotImplemented or OpCode.Invalid or OpCode.IndirectCall or OpCode.IndirectJump)
                return null;
            if (ins.OpCode == OpCode.Divide && !IsFloatingDivision(ins))
                return null;
            if (ins.OpCode is OpCode.Nop or OpCode.Return or OpCode.Jump or OpCode.ConditionalJump or OpCode.Phi)
                continue;
            if (ins.IsCall)
            {
                if (ins.Operands.Skip(ins.OpCode == OpCode.Call ? 2 : 1).Any(op =>
                    aliases.Contains(op) || op is AddressOf { Target: var t } && aliases.Contains(t)))
                    return null;
                continue;
            }
            if (ins.OpCode == OpCode.Move)
            {
                for (var oi = 0; oi < ins.Operands.Count; oi++)
                {
                    var op = ins.Operands[oi];
                    if (op is AddressOf { Target: var t } && (aliases.Contains(t)
                        || t is FieldReference fr && aliases.Contains(fr.Local)
                        || t is MemoryOperand mo && mo.Base != null && aliases.Contains(mo.Base)))
                        return null;
                    if (oi == 1 && aliases.Contains(op) && ins.Operands[0] is not LocalVariable)
                        return null;
                }
            }
            else if (ins.Operands.Any(op => aliases.Contains(op) || op is AddressOf { Target: var t } && aliases.Contains(t)))
                return null;

            // An untracked foreign memory access or ByRef/Pointer field access can alias the caller's return buffer.
            foreach (var op in ins.Operands)
            {
                if (op is MemoryOperand { Base: not null } foreignMem && !aliases.Contains(foreignMem.Base)
                    && !IsPrivateScalarStorage(foreignMem))
                    return null;
                if (op is FieldReference foreignField && !aliases.Contains(foreignField.Local)
                    && !foreignField.Field.IsStatic
                    && foreignField.Local.Type is null or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    && !(ReferenceEquals(op, ins.Operands.Count > 1 ? ins.Operands[1] : null)
                        && IsDisjointArrayElementByRef(foreignField.Local, method.ReturnType, graph)))
                    return null;
            }
        }

        var fullSet = new HashSet<int>(Enumerable.Range(0, size));
        var outWritten = new Dictionary<Block, HashSet<int>> { [graph.EntryBlock] = [] };
        var outRequired = new Dictionary<Block, HashSet<int>> { [graph.EntryBlock] = [] };
        var queue = new Queue<Block>();
        var queued = new HashSet<Block>();
        foreach (var s in graph.EntryBlock.Successors) if (queued.Add(s)) queue.Enqueue(s);
        var visits = 0;
        var sawReturn = false;

        while (queue.Count > 0)
        {
            if (++visits > 50000) return null;
            var block = queue.Dequeue(); queued.Remove(block);
            if (block == graph.ExitBlock) continue;

            HashSet<int>? written = null;
            var required = new HashSet<int>();
            foreach (var p in block.Predecessors)
            {
                if (!outWritten.TryGetValue(p, out var pw)) continue;
                if (written == null) written = new HashSet<int>(pw);
                else written.IntersectWith(pw);
                required.UnionWith(outRequired[p]);
            }
            if (written == null) continue;

            foreach (var ins in block.Instructions)
            {
                if (ins.OpCode == OpCode.Return) { sawReturn = true; continue; }
                if (ins.OpCode != OpCode.Move || ins.Operands.Count != 2) continue;

                if (ins.Operands[1] is FieldReference rf && aliases.Contains(rf.Local))
                {
                    var sz = FieldSize(rf);
                    if (sz <= 0 || rf.Offset < 0 || rf.Offset + sz > size) return null;
                    for (var b = rf.Offset; b < rf.Offset + sz; b++) if (!written.Contains(b)) required.Add(b);
                }
                else if (ins.Operands[1] is MemoryOperand { Base: { } rBase, Index: null, Scale: 0 } rm && aliases.Contains(rBase))
                {
                    var w = rm.WidthBits == 0 ? size : rm.WidthBits / 8;
                    var off = checked((int)rm.Addend);
                    if (w <= 0 || off < 0 || off + w > size) return null;
                    for (var b = off; b < off + w; b++) if (!written.Contains(b)) required.Add(b);
                }

                if (ins.Operands[0] is LocalVariable dstL && dstL.Name == "returnBuffer" && !aliases.Contains(ins.Operands[1]))
                {
                    written.UnionWith(fullSet);
                }
                else if (ins.Operands[0] is FieldReference wf && aliases.Contains(wf.Local))
                {
                    var sz = FieldSize(wf);
                    if (sz <= 0 || wf.Offset < 0 || wf.Offset + sz > size) return null;
                    for (var b = wf.Offset; b < wf.Offset + sz; b++) written.Add(b);
                }
                else if (ins.Operands[0] is MemoryOperand { Base: { } wBase, Index: null, Scale: 0 } wm && aliases.Contains(wBase))
                {
                    var w = wm.WidthBits == 0 ? size : wm.WidthBits / 8;
                    var off = checked((int)wm.Addend);
                    if (w <= 0 || off < 0 || off + w > size) return null;
                    for (var b = off; b < off + w; b++) written.Add(b);
                }
            }

            if (!outWritten.TryGetValue(block, out var prevW) || !prevW.SetEquals(written) || !outRequired[block].SetEquals(required))
            {
                outWritten[block] = written;
                outRequired[block] = required;
                foreach (var s in block.Successors) if (queued.Add(s)) queue.Enqueue(s);
            }
        }

        if (!sawReturn) return null;
        HashSet<int>? finalWritten = null;
        var finalRequired = new HashSet<int>();
        foreach (var block in graph.Blocks)
        {
            if (block.Instructions.Count == 0 || block.Instructions[^1].OpCode != OpCode.Return) continue;
            if (!outWritten.TryGetValue(block, out var bw)) return null;
            if (finalWritten == null) finalWritten = new HashSet<int>(bw);
            else finalWritten.IntersectWith(bw);
            finalRequired.UnionWith(outRequired[block]);
        }
        return finalWritten == null ? null : new Summary(finalRequired, finalWritten);
    }

    private static bool IsFloatingDivision(Instruction instruction) => instruction is
        { OpCode: OpCode.Divide, Operands: [LocalVariable { Type: { FullName: "System.Single" or "System.Double" } } result, var first, var second] }
        && FloatingPrecision(first) == result.Type!.FullName && FloatingPrecision(second) == result.Type.FullName;

    private static string? FloatingPrecision(IOperand operand) => operand switch
    {
        FloatLiteral => "System.Single",
        DoubleLiteral => "System.Double",
        LocalVariable local => local.Type?.FullName,
        FieldReference field => field.Field.FieldType.FullName,
        MemoryOperand { IsFloatingPoint: true, SignExtend: false, WidthBits: 32 } => "System.Single",
        MemoryOperand { IsFloatingPoint: true, SignExtend: false, WidthBits: 64 } => "System.Double",
        _ => null,
    };

    private static bool IsFloatingBitwise(Instruction instruction) => instruction is
        { OpCode: OpCode.FloatBitwise, Operands: [LocalVariable result, var first, var second, Immediate { Value: >= 0 and <= 2 }, Immediate precision] }
        && (precision.Value == 32 && result.Type?.FullName == "System.Single" || precision.Value == 64 && result.Type?.FullName == "System.Double")
        && (first is VectorZeroLiteral || FloatingPrecision(first) == result.Type!.FullName)
        && (second is VectorZeroLiteral || FloatingPrecision(second) == result.Type!.FullName);

    private static bool IsDisjointArrayElementByRef(LocalVariable lv, TypeAnalysisContext returnType, ISILControlFlowGraph cfg)
    {
        if (lv.Type is not ByRefTypeAnalysisContext { ElementType: { IsValueType: true } elemType })
            return false;
        var defs = cfg.Instructions.Where(i => ReferenceEquals(i.Destination, lv)).ToList();
        if (defs.Count != 1 || defs[0] is not { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: ArrayAccess }] })
            return false;
        return !StructMayContain(elemType, returnType, new HashSet<string>());
    }

    private static bool StructMayContain(TypeAnalysisContext container, TypeAnalysisContext target, HashSet<string> seen)
    {
        if (NativeMethodInfoDispatchRecovery.SameType(container, target)) return true;
        if (!container.IsValueType || container.IsEnumType || !seen.Add(container.FullName)) return false;
        foreach (var f in container.Fields)
        {
            if (f.IsStatic || !f.FieldType.IsValueType) continue;
            if (StructMayContain(f.FieldType, target, seen)) return true;
        }
        return false;
    }

    private static bool IsPrivateScalarStorage(MemoryOperand memory)
    {
        if (!memory.IsLocalStorage || memory.Index != null || memory.Scale != 0 || memory.WidthBits is not (8 or 16 or 32 or 64)) return false;
        var register = memory.Base switch
        {
            Register storage => storage,
            LocalVariable local => local.Register,
            _ => default,
        };
        return register.IsStorage && register.LocalStorageSizeBytes > 0 && memory.Addend >= 0
            && memory.Addend <= register.LocalStorageSizeBytes - memory.WidthBits / 8;
    }

    private static NativeRegister? NativeRegisterOf(Register register) => register.Name switch
    {
        "rcx" => NativeRegister.RCX,
        "rdx" => NativeRegister.RDX,
        "r8" => NativeRegister.R8,
        "r9" => NativeRegister.R9,
        _ => null,
    };

    private static int FieldSize(FieldReference field) => field.Field.FieldType.FullName switch
    {
        "System.Boolean" or "System.Byte" or "System.SByte" => 1,
        "System.Char" or "System.Int16" or "System.UInt16" => 2,
        "System.Int32" or "System.UInt32" or "System.Single" => 4,
        "System.Int64" or "System.UInt64" or "System.Double" => 8,
        _ => checked((int)TypeSizes.UnboxedSize(field.Field.FieldType, field.Field.AppContext.Binary.PointerSizeBytes)),
    };
}
