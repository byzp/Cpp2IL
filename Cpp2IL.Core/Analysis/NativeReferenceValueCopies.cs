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
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var changed = false;
        foreach (var block in graph.Blocks)
        {
            var body = block.Instructions.ToArray();
            for (var position = 0; position < body.Length; position++)
            {
                if (body[position] is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable destination, Index: null, Scale: 0 } firstStore, _] })
                    continue;
                if (destination.Type == null) continue;

                // Determine destination target:
                //  (1) whole local value storage / ByRef<T> (baseOffset = 0, targetField = null)
                //  (2) >8B struct field inside a typed class/struct/ByRef owner (baseOffset = field.Offset, targetField != null)
                TypeAnalysisContext? type = null;
                long baseOffset = 0;
                FieldAnalysisContext? targetField = null;
                if (firstStore.IsLocalStorage || destination.Type is ByRefTypeAnalysisContext { ElementType.IsValueType: true })
                {
                    var candidate = destination.Type is ByRefTypeAnalysisContext byRefDest ? byRefDest.ElementType : destination.Type;
                    if (candidate.IsValueType && !candidate.IsEnumType)
                    {
                        var candidateSize = TypeSizes.UnboxedSize(candidate, ptrSize);
                        if (firstStore.IsLocalStorage && ContainsReferences(candidate)
                            || !firstStore.IsLocalStorage && candidateSize > 8 && candidateSize <= 4096
                            || firstStore.IsLocalStorage && candidateSize > 16 && candidateSize <= 4096)
                            type = candidate;
                    }
                }
                if (type == null && !firstStore.IsLocalStorage)
                {
                    // Check if firstStore writes into a >8B struct field of a class/struct/ByRef owner!
                    var ownerType = destination.Type is ByRefTypeAnalysisContext b ? b.ElementType : destination.Type;
                    if (ownerType != null && ownerType is not (GenericInstanceTypeAnalysisContext or ReferencedTypeAnalysisContext or PointerTypeAnalysisContext))
                    {
                        var matched = FindContainingStructField(ownerType, firstStore.Addend, ptrSize);
                        if (matched != null)
                        {
                            targetField = matched;
                            type = matched.FieldType;
                            baseOffset = matched.Offset;
                        }
                    }
                }
                if (type == null || !type.IsValueType || type.IsEnumType) continue;

                int size;
                if (ContainsReferences(type))
                {
                    size = RequireCompleteLayout(type);
                }
                else
                {
                    var rawSize = TypeSizes.UnboxedSize(type, ptrSize);
                    if (rawSize is <= 8 or > 4096) continue;
                    // For 16-byte reference-free structs on non-field destinations, let NativeAggregateFieldAnalysisContext handle
                    // single 128-bit moves; coalesce only multi-chunk (>16B or split 64+64) copies/zeros here.
                    if (rawSize == 16 && firstStore.WidthBits == 128 && targetField == null && !firstStore.IsLocalStorage) continue;
                    try { NativeStackValueArguments.RequireStorageLayout(type, emitted: false, allowReferences: false); }
                    catch (DecompilerException) { continue; }
                    size = (int)rawSize;
                }

                var stores = new List<Instruction>(); var reads = new List<Instruction>();
                var covered = new bool[size];
                LocalVariable? sourceValue = null;
                long sourceBaseOffset = 0;
                FieldAnalysisContext? sourceField = null;
                var zero = false; var valid = true; var firstRead = position;
                for (var end = position; end < body.Length; end++)
                {
                    var instruction = body[end];
                    if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable written, Index: null, Scale: 0 } store, var source] }
                        && store.IsLocalStorage == firstStore.IsLocalStorage && written == destination
                        && store.Addend >= baseOffset && store.Addend < baseOffset + size)
                    {
                        var relOff = store.Addend - baseOffset;
                        var widthBytes = store.WidthBits / 8;
                        if (store.WidthBits is not (8 or 16 or 32 or 64 or 128) || relOff < 0 || relOff + widthBytes > size)
                        { valid = false; break; }
                        for (var offset = (int)relOff; offset < relOff + widthBytes; offset++)
                        {
                            if (covered[offset]) { valid = false; break; }
                            covered[offset] = true;
                        }
                        if (!valid) break;
                        var origin = Resolve(source);
                        if (origin is VectorZeroLiteral or Immediate { Value: 0 } or DoubleLiteral { Value: 0.0 } or FloatLiteral { Value: 0.0f })
                        {
                            if (sourceValue != null) { valid = false; break; }
                            zero = true;
                        }
                        else if (origin is LocalVariable vector && definitions.TryGetValue(vector, out var load)
                            && load is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0 } memory] }
                            && memory.WidthBits == store.WidthBits
                            && memory.RequiredAlignment == 0
                            && Resolve(owner) is LocalVariable { Type: { } rawSourceType } value)
                        {
                            var srcType = rawSourceType is ByRefTypeAnalysisContext byRefSrc ? byRefSrc.ElementType : rawSourceType;
                            FieldAnalysisContext? curSrcField = null;
                            long curSrcBase = 0;
                            if (srcType.FullName == type.FullName)
                            {
                                if (memory.Addend != relOff) { valid = false; break; }
                            }
                            else if (!memory.IsLocalStorage && srcType is not (GenericInstanceTypeAnalysisContext or ReferencedTypeAnalysisContext or PointerTypeAnalysisContext))
                            {
                                curSrcField = FindContainingStructField(srcType, memory.Addend, ptrSize);
                                if (curSrcField == null || curSrcField.FieldType.FullName != type.FullName
                                    || memory.Addend - curSrcField.Offset != relOff)
                                { valid = false; break; }
                                curSrcBase = curSrcField.Offset;
                            }
                            else { valid = false; break; }

                            if (zero
                                || sourceValue != null && (sourceValue != owner || sourceBaseOffset != curSrcBase)
                                || (owner == destination && curSrcBase == baseOffset)
                                || !SafeSource(value))
                            { valid = false; break; }
                            var atRead = System.Array.IndexOf(body, load);
                            if (atRead < 0 || atRead >= end) { valid = false; break; }
                            firstRead = System.Math.Min(firstRead, atRead);
                            owner.Type ??= rawSourceType;
                            sourceValue = owner; sourceBaseOffset = curSrcBase; sourceField = curSrcField;
                            reads.Add(load);
                        }
                        else { valid = false; break; }
                        stores.Add(instruction);
                        if (covered.All(bit => bit))
                        {
                            // Require at least 2 chunks OR a >16B / local-storage / zero-init store so ordinary
                            // single-chunk 16B ByRef moves (including managed-ref DictionaryEntry) stay on their existing paths.
                            if (stores.Count == 1 && !firstStore.IsLocalStorage && !zero && size <= 16)
                            { valid = false; break; }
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
                            IOperand dstOp = targetField != null
                                ? new FieldReference(targetField, destination, targetField.Offset)
                                : destination.Type is ByRefTypeAnalysisContext
                                    ? new MemoryOperand(destination, addend: 0) { WidthBits = 0 }
                                    : destination;
                            IOperand srcOp = zero
                                ? new VectorZeroLiteral()
                                : sourceField != null
                                    ? new FieldReference(sourceField, sourceValue!, sourceField.Offset)
                                    : sourceValue!;
                            instruction.SetOperands(dstOp, srcOp);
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
            while (operand is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition))
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable or VectorZeroLiteral or Immediate or FloatLiteral or DoubleLiteral] })
                {
                    operand = definition.Operands[1];
                    continue;
                }
                if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, Immediate { Value: 0 }, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                {
                    operand = new Immediate(0);
                    break;
                }
                break;
            }
            return operand;
        }

        static FieldAnalysisContext? FindContainingStructField(TypeAnalysisContext ownerType, long offset, int ptrSize)
        {
            for (var cur = ownerType; cur != null; cur = cur.BaseType)
            {
                foreach (var f in cur.Fields)
                {
                    if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0 || f.Offset < 0) continue;
                    if (!f.FieldType.IsValueType || f.FieldType.IsEnumType) continue;
                    var sz = TypeSizes.UnboxedSize(f.FieldType, ptrSize);
                    if (sz is > 8 and <= 4096 && offset >= f.Offset && offset < f.Offset + sz)
                        return f;
                }
            }
            return null;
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
