using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// A complete private native copy can become a managed value copy. Its GC
// references must never pass through integers or an untracked byte buffer.
internal static class NativeReferenceValueCopies
{
    internal static bool IsReference(TypeAnalysisContext type) => !type.IsValueType
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext);

    internal static bool ContainsReferences(TypeAnalysisContext type)
        => ContainsReferences(type, new HashSet<TypeAnalysisContext>());

    private static bool ContainsReferences(TypeAnalysisContext type, HashSet<TypeAnalysisContext> visited)
    {
        if (IsReference(type)) return true;
        if (!type.IsValueType || !visited.Add(type)) return false;
        return type.Fields.Any(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0
            && ContainsReferences(field.FieldType, visited));
    }

    internal static int RequireCompleteLayout(TypeAnalysisContext type)
    {
        NativeStackValueArguments.RequireStorageLayout(type, true, true);
        var size = checked((int)TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes));
        var initialized = new bool[size];
        Visit(type, 0);
        if (initialized.Any(bit => !bit)) throw new DecompilerException("Native reference value copy observes unproven padding bytes");
        return size;

        void Visit(TypeAnalysisContext value, int start)
        {
            foreach (var field in value.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0))
            {
                var offset = checked(start + field.Offset);
                var width = IsReference(field.FieldType) ? value.AppContext.Binary.PointerSizeBytes : NativeScalarValueLayout.Width(field.FieldType);
                if (width is { } bytes)
                {
                    if (offset < 0 || offset + bytes > size) throw new DecompilerException("Native reference value fields exceed their storage");
                    for (var index = offset; index < offset + bytes; index++) initialized[index] = true;
                }
                else Visit(field.FieldType, offset);
            }
        }
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var changed = false;
        foreach (var block in graph.Blocks)
        {
            var body = block.Instructions.ToArray();
            for (var position = 0; position < body.Length; position++)
            {
                if (body[position] is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable destination } firstStore, _] }
                    || !(firstStore.IsLocalStorage || destination.Type is ByRefTypeAnalysisContext { ElementType.IsValueType: true })) continue;
                var type = destination.Type is ByRefTypeAnalysisContext byRefDest ? byRefDest.ElementType : destination.Type;
                if (type == null || !type.IsValueType || type.IsEnumType || (!firstStore.IsLocalStorage && !ContainsReferences(type))) continue;
                if (firstStore.IsLocalStorage && !ContainsReferences(type)) continue;
                var size = RequireCompleteLayout(type);
                var stores = new List<Instruction>(); var reads = new List<Instruction>();
                var covered = new bool[size];
                LocalVariable? sourceValue = null;
                var zero = false; var valid = true; var firstRead = position;
                for (var end = position; end < body.Length; end++)
                {
                    var instruction = body[end];
                    if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable written } store, var source] }
                        && store.IsLocalStorage == firstStore.IsLocalStorage && written == destination)
                    {
                        var widthBytes = store.WidthBits / 8;
                        if (store.Index != null || store.Scale != 0 || store.WidthBits is not (64 or 128) || store.Addend < 0 || store.Addend + widthBytes > size)
                        { valid = false; break; }
                        for (var offset = (int)store.Addend; offset < store.Addend + widthBytes; offset++)
                        {
                            if (covered[offset]) { valid = false; break; }
                            covered[offset] = true;
                        }
                        if (!valid) break;
                        var origin = Resolve(source);
                        if (origin is VectorZeroLiteral or Immediate { Value: 0 } or DoubleLiteral { Value: 0.0 })
                        {
                            if (sourceValue != null) { valid = false; break; }
                            zero = true;
                        }
                        else if (origin is LocalVariable vector && definitions.TryGetValue(vector, out var load)
                            && load is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0 } memory] }
                            && memory.WidthBits == store.WidthBits
                            && memory.Addend == store.Addend && memory.RequiredAlignment == 0
                            && Resolve(owner) is LocalVariable { Type: { } rawSourceType } value)
                        {
                            var sourceType = rawSourceType is ByRefTypeAnalysisContext byRefSrc ? byRefSrc.ElementType : rawSourceType;
                            if (sourceType.FullName != type.FullName || zero || sourceValue != null && sourceValue != owner || owner == destination || !SafeSource(value)) { valid = false; break; }
                            var atRead = System.Array.IndexOf(body, load);
                            if (atRead < 0 || atRead >= end) { valid = false; break; }
                            firstRead = System.Math.Min(firstRead, atRead);
                            owner.Type ??= rawSourceType;
                            sourceValue = owner; reads.Add(load);
                        }
                        else { valid = false; break; }
                        stores.Add(instruction);
                        if (covered.All(bit => bit))
                        {
                            // The source must stay stable and the partially
                            // written destination must remain unobserved.
                            var cluster = body.Skip(firstRead).Take(end - firstRead + 1).ToArray();
                            if (cluster.Any(i => !stores.Contains(i) && !reads.Contains(i) && !PrivateIndependent(i, destination, sourceValue)))
                            { valid = false; break; }
                            foreach (var read in reads)
                            {
                                var vector = (LocalVariable)read.Destination!;
                                if (graph.Instructions.Any(i => !stores.Contains(i) && !ReferenceEquals(i, read)
                                    && DeadCodeEliminator.UsedLocals(i).Contains(vector))) { valid = false; break; }
                            }
                            if (!valid) break;
                            foreach (var removed in stores.Concat(reads)) { removed.OpCode = OpCode.Nop; removed.SetOperands(); }
                            instruction.OpCode = OpCode.Move;
                            IOperand dstOp = destination.Type is ByRefTypeAnalysisContext
                                ? new MemoryOperand(destination, addend: 0) { WidthBits = 0 }
                                : destination;
                            instruction.SetOperands(dstOp, zero ? new VectorZeroLiteral() : sourceValue!);
                            changed = true; position = end;
                            break;
                        }
                    }
                    else if (!PrivateIndependent(instruction, destination, sourceValue)) { valid = false; break; }
                }
            }
        }
        return changed;

        IOperand Resolve(IOperand operand)
        {
            var visited = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable or VectorZeroLiteral] }) operand = definition.Operands[1];
            return operand;
        }

        bool SafeSource(LocalVariable value)
        {
            if (value.Register.IsStorage) return true; // its addresses/reads have already been bound and checked
            var aliases = new HashSet<LocalVariable> { value };
            for (var more = true; more;)
            {
                more = false;
                foreach (var instruction in graph.Instructions)
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copied, LocalVariable source] }
                        && aliases.Contains(source)) more |= aliases.Add(copied);
            }
            foreach (var instruction in graph.Instructions)
            {
                if (instruction.Destination is MemoryOperand { Base: LocalVariable owner } && aliases.Contains(owner)) return false;
                if (instruction.Operands.Any(operand => operand is AddressOf { Target: MemoryOperand { Base: LocalVariable owner } }
                    && aliases.Contains(owner))) return false;
                // A native value parameter owns writable storage. An opaque
                // callee or an aliased receiver can change it before the copy.
                if (instruction.IsCall && instruction.Operands.OfType<LocalVariable>().Any(aliases.Contains)) return false;
            }
            return true;
        }
    }

    private static bool PrivateIndependent(Instruction instruction, LocalVariable destination, LocalVariable? source)
    {
        if (instruction.OpCode == OpCode.Nop) return true;
        if (instruction.IsCall || !instruction.IsFallThrough || instruction.OpCode is OpCode.Invalid or OpCode.NotImplemented) return false;
        if (instruction.Destination is not LocalVariable written || written == destination || written == source) return false;
        if (instruction.Operands.Skip(1).OfType<LocalVariable>().Any(read => read == destination)) return false;
        // Keep register address calculations. Neither a storage address nor a
        // copied pointer reads the byte contents of the private value.
        return instruction.Operands.Skip(1).All(operand => operand is LocalVariable or Immediate or VectorZeroLiteral
            || operand is AddressOf { Target: LocalVariable { Register.IsStorage: true } });
    }
}
