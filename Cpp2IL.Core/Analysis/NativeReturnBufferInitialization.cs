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

    internal static void Verify(MethodAnalysisContext method, IReadOnlyDictionary<string, TypeAnalysisContext> storageTypes)
    {
        var graph = method.ControlFlowGraph!;
        var sizes = storageTypes.ToDictionary(pair => pair.Key, pair => checked((int)TypeSizes.UnboxedSize(pair.Value, method.AppContext.Binary.PointerSizeBytes)));
        var valueArguments = method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackValueArguments.TypesKey);
        var escapedBuffers = FindEscapedBuffers(graph, sizes.Keys);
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
                    // The native callee owns this copy and may change it. A
                    // managed by-value call does not publish those changes.
                    // Require new native writes before any subsequent read.
                    foreach (var offset in Enumerable.Range(0, sizes[argument.Name])) initialized.Remove((argument.Name, offset));
                }
            }
            if (instruction.NativeReturnBuffer is not AddressOf { Target: Register { IsStorage: true } buffer }
                || !sizes.TryGetValue(buffer.Name, out var size)) return;
            var target = instruction.Operands[0] as MethodAnalysisContext;
            if (target == null && instruction.Operands[0] is Immediate address
                && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                && candidates.Count == 1) target = candidates[0];
            var summary = target != null && !instruction.IsVirtualCall
                ? GetSummary(target, size, allowEntryOverwrite: !escapedBuffers.Contains(buffer.Name) && !BufferAliasesOtherCallOperand(instruction, buffer))
                : Unknown(size);
            if (validate && summary.Required.Any(offset => !initialized.Contains((buffer.Name, offset))))
                throw new DecompilerException("Native callee may read an uninitialized return-buffer byte");
            foreach (var offset in summary.Written) initialized.Add((buffer.Name, offset));
        }
    }

    private static HashSet<string> FindEscapedBuffers(ISILControlFlowGraph graph, IEnumerable<string> bufferNames)
    {
        var known = new HashSet<string>(bufferNames);
        var escaped = new HashSet<string>();
        // Track registers that may ever hold an AddressOf a known return buffer.
        var aliasRegs = new Dictionary<int, HashSet<string>>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var instruction in graph.Instructions)
            {
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [Register dst, AddressOf { Target: Register { IsStorage: true } reg }]
                    && known.Contains(reg.Name))
                {
                    if (!aliasRegs.TryGetValue(dst.Number, out var set)) aliasRegs[dst.Number] = set = [];
                    changed |= set.Add(reg.Name);
                }
                else if (instruction.OpCode == OpCode.Move && instruction.Operands is [Register dst2, Register src]
                    && aliasRegs.TryGetValue(src.Number, out var srcSet))
                {
                    if (!aliasRegs.TryGetValue(dst2.Number, out var dstSet)) aliasRegs[dst2.Number] = dstSet = [];
                    foreach (var name in srcSet) changed |= dstSet.Add(name);
                }
            }
        }
        foreach (var instruction in graph.Instructions)
        {
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                if (operand is AddressOf { Target: Register { IsStorage: true } reg } && known.Contains(reg.Name))
                {
                    if (!(instruction.HasNativeReturnBuffer && index == instruction.Operands.Count - 1)
                        && !(instruction.OpCode == OpCode.Move && index == 1 && instruction.Destination is Register))
                        escaped.Add(reg.Name);
                    continue;
                }
                if (operand is Register maybeAlias && aliasRegs.TryGetValue(maybeAlias.Number, out var names))
                {
                    // Writing to the register itself, copying it to another register, or
                    // passing it in the dedicated return-buffer slot does not escape it.
                    if (index == 0 && instruction.Destination is Register) continue;
                    if (instruction.OpCode == OpCode.Move && index == 1 && instruction.Destination is Register) continue;
                    if (instruction.HasNativeReturnBuffer && index == instruction.Operands.Count - 1) continue;
                    // Using the alias as an indirect call or ordinary call argument or storing it to memory escapes it.
                    foreach (var name in names) escaped.Add(name);
                }
                else if (operand is MemoryOperand { Base: Register memBase } && aliasRegs.TryGetValue(memBase.Number, out var memNames))
                {
                    foreach (var name in memNames) escaped.Add(name);
                }
                else if (operand is MemoryOperand { Index: Register memIdx } && aliasRegs.TryGetValue(memIdx.Number, out var idxNames))
                {
                    foreach (var name in idxNames) escaped.Add(name);
                }
            }
        }
        return escaped;
    }

    private static bool BufferAliasesOtherCallOperand(Instruction call, Register buffer)
    {
        var last = call.Operands.Count - 1;
        for (var i = 0; i < last; i++)
        {
            if (call.Operands[i] is AddressOf { Target: Register r } && r.Name == buffer.Name)
                return true;
            if (call.Operands[i] is Register r2 && r2.Name == buffer.Name)
                return true;
        }
        return false;
    }

    private static Summary Unknown(int size) => new(new HashSet<int>(Enumerable.Range(0, size)), []);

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
                    or OpCode.IntegerToFloat or OpCode.FloatConvert or OpCode.FloatArithmetic or OpCode.PackFloat32Pair)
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
