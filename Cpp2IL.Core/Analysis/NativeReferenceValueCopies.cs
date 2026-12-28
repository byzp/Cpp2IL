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
        if (type is GenericInstanceTypeAnalysisContext git)
            return git.GenericType.Fields.Any(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0
                && ContainsReferences(GenericInstantiation.Instantiate(field.FieldType, git.GenericArguments, []), visited));
        return type.Fields.Any(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0
            && ContainsReferences(field.FieldType, visited));
    }

    internal static int RequireCompleteLayout(TypeAnalysisContext type)
    {
        NativeStackValueArguments.RequireStorageLayout(type, true, true);
        var size = checked((int)TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes));
        var occupied = new bool[size];
        Visit(type, 0);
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
                    for (var index = offset; index < offset + bytes; index++)
                    {
                        if (occupied[index]) throw new DecompilerException("Native reference value fields overlap in storage");
                        occupied[index] = true;
                    }
                }
                else Visit(field.FieldType, offset);
            }
        }
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = NativeStructChunkCoalescer.Run(method);
        var graph = method.ControlFlowGraph!;
        var definitions = graph.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count() == 1 ? g.Single() : null);
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        foreach (var block in graph.Blocks)
        {
            var body = block.Instructions.ToArray();
            for (var position = 0; position < body.Length; position++)
            {
                if (body[position] is not { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable destination, Index: null, Scale: 0 } firstStore, _] })
                    continue;
                var resolvedDest = destination.Register.IsStorage ? destination : Resolve(destination) as LocalVariable ?? destination;
                var isReturnBufferAlias = resolvedDest.Name == "returnBuffer";
                var destType = destination.Type ?? (isReturnBufferAlias ? resolvedDest.Type : null);
                LocalVariable? addFieldOwner = null;
                long addFieldBaseOffset = 0;
                if (destType == null && !firstStore.IsLocalStorage
                    && definitions.TryGetValue(destination, out var destDef)
                    && destDef is { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: { } addOwnerType } addOwner, Immediate addOff] }
                    && addOff.Value > 0)
                {
                    addFieldOwner = addOwner;
                    addFieldBaseOffset = addOff.Value;
                    destType = addOwnerType;
                }
                if (destType == null) continue;

                // Determine destination target:
                //  (1) whole local value storage / IsStorage / ByRef<T> / returnBuffer alias (baseOffset = 0, targetField = null)
                //  (2) >8B struct field inside a typed class/struct/ByRef owner (baseOffset = field.Offset, targetField != null)
                TypeAnalysisContext? type = null;
                long baseOffset = 0;
                FieldAnalysisContext? targetField = null;
                var isStorageLocal = addFieldOwner == null && (firstStore.IsLocalStorage || destination.Register.IsStorage || isReturnBufferAlias);
                if (addFieldOwner == null && (isStorageLocal || destType is ByRefTypeAnalysisContext { ElementType.IsValueType: true }))
                {
                    var candidate = destType is ByRefTypeAnalysisContext byRefDest ? byRefDest.ElementType : destType;
                    if (candidate.IsValueType && !candidate.IsEnumType)
                    {
                        var candidateSize = TypeSizes.UnboxedSizeInCaller(candidate, ptrSize, method);
                        if (isStorageLocal && (ContainsReferences(candidate) || candidate is GenericInstanceTypeAnalysisContext || candidateSize > 16)
                            || !isStorageLocal && candidateSize > 8 && candidateSize <= 4096)
                            type = candidate;
                    }
                }
                if (type == null && !firstStore.IsLocalStorage)
                {
                    // Check if firstStore writes into a >8B struct field of a class/struct/ByRef owner!
                    var ownerType = destType is ByRefTypeAnalysisContext b ? b.ElementType : destType;
                    if (ownerType != null && ownerType is not (ReferencedTypeAnalysisContext and not (GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext))
                        && ownerType is not PointerTypeAnalysisContext)
                    {
                        var matched = FindContainingStructField(ownerType, addFieldBaseOffset + firstStore.Addend, ptrSize);
                        if (matched != null)
                        {
                            targetField = matched;
                            type = matched.FieldType;
                            baseOffset = matched.Offset - addFieldBaseOffset;
                        }
                    }
                }
                else if (type != null && isStorageLocal && targetField == null && firstStore.Addend > 0)
                {
                    // If firstStore starts at a non-zero offset inside a >16B storage struct (e.g.
                    // `Enumerator._current` at offset +16 of a 48B List<Struct>.Enumerator), check
                    // whether it cleanly targets a nested >8B struct field when whole-struct coverage won't apply.
                    var subField = FindContainingStructField(type, firstStore.Addend, ptrSize);
                    if (subField != null && firstStore.Addend == subField.Offset)
                    {
                        // Check if any store in the same call-free run writes byte 0 of the outer struct;
                        // if not, target the nested struct field directly!
                        var writesOuterBase = false;
                        for (var probe = position; probe < body.Length; probe++)
                        {
                            var pi = body[probe];
                            if (pi.IsCall || !pi.IsFallThrough) break;
                            if (pi is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable pw, Index: null, Scale: 0 } ps, _] }
                                && pw == destination && ps.Addend == 0)
                            { writesOuterBase = true; break; }
                        }
                        if (!writesOuterBase)
                        {
                            targetField = subField;
                            type = subField.FieldType;
                            baseOffset = subField.Offset;
                            isStorageLocal = false;
                        }
                    }
                }
                if (type == null || !type.IsValueType || type.IsEnumType) continue;

                int size;
                var isClosedGenericOrAuto = type is GenericInstanceTypeAnalysisContext
                    || (NativeStackValueArguments.HasNestedAutoOrGenericLayout(type)
                        && (TypeSizes.UnboxedSizeInCaller(type, ptrSize, method) > 16 || ContainsReferences(type)));
                if (isClosedGenericOrAuto)
                {
                    var layoutType = method is OpenGenericSharedMethodAnalysisContext
                        && type is GenericInstanceTypeAnalysisContext
                        && TypeSizes.UnboxedSize(type, ptrSize) == 0
                        ? TypeSizes.SubstituteOpenParamsWithObject(type, method.AppContext.SystemTypes.SystemObjectType)
                        : type;
                    if (!NativeStackValueArguments.IsManagedWholeValueLayout(layoutType)) continue;
                    size = checked((int)TypeSizes.UnboxedSizeInCaller(type, ptrSize, method));
                    if (size <= 0) continue;
                }
                else if (ContainsReferences(type))
                {
                    size = RequireCompleteLayout(type);
                }
                else
                {
                    var rawSize = TypeSizes.UnboxedSize(type, ptrSize);
                    if (rawSize is <= 8 or > 4096) continue;
                    // For 16-byte reference-free structs on non-field destinations, let NativeAggregateFieldAnalysisContext handle
                    // single 128-bit moves; coalesce only multi-chunk (>16B or split 64+64) copies/zeros here.
                    if (rawSize == 16 && firstStore.WidthBits == 128 && targetField == null && !isStorageLocal) continue;
                    try { NativeStackValueArguments.RequireStorageLayout(type, emitted: false, allowReferences: false); }
                    catch (DecompilerException) { continue; }
                    size = (int)rawSize;
                }

                var stores = new List<Instruction>(); var reads = new List<(Instruction Load, Graphs.Block LoadBlock)>();
                var nonZeroFieldStores = new List<Instruction>();
                var postCopyOverrides = new List<Instruction>();
                var forwardedChunks = new List<(long RelOff, int WidthBytes, IOperand Value, int StoreIdx)>();
                var covered = new bool[size];
                LocalVariable? sourceValue = null;
                long sourceBaseOffset = 0;
                FieldAnalysisContext? sourceField = null;
                var untypedWideSource = false;
                var zero = false; var valid = true; var firstRead = position;
                Graphs.DominatorInfo? domInfo = null;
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
                        var allAlreadyCovered = true;
                        var anyAlreadyCovered = false;
                        for (var offset = (int)relOff; offset < relOff + widthBytes; offset++)
                        {
                            if (covered[offset]) anyAlreadyCovered = true;
                            else allAlreadyCovered = false;
                        }
                        if (anyAlreadyCovered)
                        {
                            // Allow an interleaved scalar/reference field overwrite of bytes already covered by an
                            // earlier source chunk (e.g. `movups [tmp], xmm0; mov [tmp], rdx; movups [tmp+10h], xmm1`),
                            // keeping the overwrite right after the coalesced whole-struct copy.
                            if (allAlreadyCovered && sourceValue != null && widthBytes <= 8
                                && !KeyFunctionRecovery.ReadLocals(source).Contains(destination)
                                && !KeyFunctionRecovery.ReadLocals(source).Contains(sourceValue))
                            {
                                postCopyOverrides.Add(instruction);
                                continue;
                            }
                            valid = false; break;
                        }
                        for (var offset = (int)relOff; offset < relOff + widthBytes; offset++)
                            covered[offset] = true;
                        var origin = Resolve(source);
                        if (origin is VectorZeroLiteral or Immediate { Value: 0 } or DoubleLiteral { Value: 0.0 } or FloatLiteral { Value: 0.0f })
                        {
                            if (sourceValue != null)
                            {
                                // Allow zero-forwarded chunk inside a source copy when the source struct's exact
                                // slice [sourceBaseOffset + relOff .. + widthBytes) was zero-initialized in the same block!
                                if (!SourceSliceZeroedInBlock(body, firstRead, sourceValue, sourceBaseOffset + relOff, widthBytes))
                                { valid = false; break; }
                            }
                            else
                            {
                                zero = true;
                            }
                        }
                        else if (nonZeroFieldStores.Count == 0 && origin is LocalVariable vector && definitions.TryGetValue(vector, out var load)
                            && load is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0 } memory] }
                            && memory.WidthBits == store.WidthBits
                            && memory.RequiredAlignment == 0
                            && (owner.Register.IsStorage ? owner : Resolve(owner)) is LocalVariable value
                            && (value.Type != null || (owner.Register.IsStorage && !memory.IsLocalStorage && owner.Register.Name.StartsWith("native_stack_wide_"))))
                        {
                            var isUntypedWide = value.Type == null;
                            if (isUntypedWide && (memory.Addend != relOff || !AllWideStorageAccessesWithinBounds(graph, owner, size)))
                            {
                                // Fall through to check if `origin` is a forwarded chunk stored into the source struct!
                                if (widthBytes >= 8 && !zero)
                                {
                                    forwardedChunks.Add((relOff, widthBytes, origin, end));
                                    goto chunkRecorded;
                                }
                                valid = false; break;
                            }
                            var rawSourceType = value.Type ?? type;
                            var srcType = rawSourceType is ByRefTypeAnalysisContext byRefSrc ? byRefSrc.ElementType : rawSourceType;
                            FieldAnalysisContext? curSrcField = null;
                            long curSrcBase = 0;
                            if (srcType.FullName == type.FullName)
                            {
                                if (memory.Addend != relOff) { valid = false; break; }
                            }
                            else if (!memory.IsLocalStorage && srcType is not (ReferencedTypeAnalysisContext and not (GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext))
                                && srcType is not PointerTypeAnalysisContext)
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
                            if (atRead < 0 || atRead >= end)
                            {
                                // Load happened in an earlier block — still eligible as a hoisted dominating read
                                // when `owner` is safe and source-stable along all paths to `block`.
                                if (atRead < 0 && !zero)
                                {
                                    var lb = graph.FindBlockByInstruction(load);
                                    if (lb != null && lb != block)
                                    {
                                        domInfo ??= new Graphs.DominatorInfo(graph);
                                        if (domInfo.Dominates(lb, block)
                                            && IsHoistedLoadSafeAndStable(lb, load, block, System.Math.Min(firstRead, position), owner, destination, isReturnBufferAlias, reads, definitions))
                                        {
                                            if (isUntypedWide) untypedWideSource = true;
                                            else owner.Type ??= rawSourceType;
                                            sourceValue = owner; sourceBaseOffset = curSrcBase; sourceField = curSrcField;
                                            reads.Add((load, lb));
                                            goto chunkRecorded;
                                        }
                                    }
                                }
                                // Load happened in an earlier block — still eligible as a forwarded chunk if stored into `sourceValue`!
                                if (widthBytes >= 8 && !zero)
                                {
                                    forwardedChunks.Add((relOff, widthBytes, origin, end));
                                    goto chunkRecorded;
                                }
                                valid = false; break;
                            }
                            firstRead = System.Math.Min(firstRead, atRead);
                            if (isUntypedWide) untypedWideSource = true;
                            else owner.Type ??= rawSourceType;
                            sourceValue = owner; sourceBaseOffset = curSrcBase; sourceField = curSrcField;
                            reads.Add((load, block));
                        }
                        else if (nonZeroFieldStores.Count == 0 && !zero && widthBytes >= 8 && origin is LocalVariable)
                        {
                            // Candidate store-to-load forwarded chunk (e.g. `movups [wide+10h], xmm1` earlier in block/guard
                            // followed by `movaps [dst+10h], xmm1; movaps [dst+0], [wide+0]`); verified once `sourceValue` is known.
                            forwardedChunks.Add((relOff, widthBytes, origin, end));
                        }
                        else if (isStorageLocal && targetField == null && sourceValue == null && widthBytes <= 8
                            && !KeyFunctionRecovery.ReadLocals(source).Contains(destination))
                        {
                            // Explicit scalar/reference field write combined with zero-initialization of all
                            // remaining bytes of the struct (e.g. MSVC `movdqu [enum+8], 0; mov [enum+0], list`).
                            nonZeroFieldStores.Add(instruction);
                        }
                        else { valid = false; break; }
                        chunkRecorded:
                        stores.Add(instruction);
                        if (covered.All(bit => bit))
                        {
                            if (nonZeroFieldStores.Count > 0 && !zero) { valid = false; break; }
                            if (forwardedChunks.Count > 0)
                            {
                                if (sourceValue == null || zero) { valid = false; break; }
                                foreach (var fc in forwardedChunks)
                                {
                                    if (!SourceSliceForwardedTo(graph, block, body, firstRead, sourceValue, sourceBaseOffset + fc.RelOff, fc.WidthBytes, fc.Value))
                                    { valid = false; break; }
                                }
                                if (!valid) break;
                            }
                            if (untypedWideSource && sourceValue != null && sourceValue.Type == null)
                                sourceValue.Type = type;
                            // Require at least 2 chunks OR a >16B / local-storage / zero-init / closed-generic-or-AutoLayout store
                            // so ordinary single-chunk 16B ByRef moves (including non-generic SequentialLayout DictionaryEntry)
                            // stay on their existing paths.
                            if (stores.Count == 1 && !isStorageLocal && !zero && size <= 16 && !isClosedGenericOrAuto)
                            { valid = false; break; }
                            // The source must stay stable and the partially
                            // written destination must remain unobserved.
                            var readSet = new HashSet<Instruction>(reads.Select(r => r.Load));
                            var cluster = body.Skip(firstRead).Take(end - firstRead + 1).ToArray();
                            if (cluster.Any(i => !stores.Contains(i) && !readSet.Contains(i) && !postCopyOverrides.Contains(i)
                                && !PrivateIndependent(i, destination, sourceValue, isReturnBufferAlias)))
                            { valid = false; break; }
                            var clobberedSpeculativeUses = new List<(Instruction Call, int OpIdx)>();
                            foreach (var (read, rBlock) in reads)
                            {
                                var vector = (LocalVariable)read.Destination!;
                                var isWin64VolatileXmm = method.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                                    && vector.Register.Name is "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5";
                                foreach (var other in graph.Instructions)
                                {
                                    if (stores.Contains(other) || ReferenceEquals(other, read)) continue;
                                    if (!DeadCodeEliminator.UsedLocals(other).Contains(vector)) continue;
                                    // A Win64 volatile XMM register (xmm0..xmm5) cannot survive an intervening call;
                                    // any speculative argument slot on a later unresolved/indirect call after an intervening
                                    // call is ABI-clobbered dead noise, not a live observation of this struct copy.
                                    if (isWin64VolatileXmm && IsSpeculativeClobberedCallUse(graph, rBlock, read, other, vector, out var opIndices, method.AppContext))
                                    {
                                        foreach (var idx in opIndices) clobberedSpeculativeUses.Add((other, idx));
                                        continue;
                                    }
                                    valid = false; break;
                                }
                                if (!valid) break;
                            }
                            if (!valid) break;
                            foreach (var (specCall, opIdx) in clobberedSpeculativeUses)
                                specCall.SetOperand(opIdx, DefaultClobberedArg(specCall, opIdx));

                            IOperand dstOp = targetField != null
                                ? new FieldReference(targetField, addFieldOwner ?? destination, targetField.Offset)
                                : isReturnBufferAlias || destination.Type is ByRefTypeAnalysisContext
                                    ? new MemoryOperand(destination, addend: 0) { IsWholeValue = true }
                                    : destination;

                            if (nonZeroFieldStores.Count > 0)
                            {
                                // Emit whole-struct `initobj` BEFORE stores[0], nop ONLY the zero-stores,
                                // and leave every non-zero scalar/reference field store in its original position
                                // so no store is ever hoisted above a definition of its source value.
                                var keptSet = new HashSet<Instruction>(nonZeroFieldStores);
                                var firstIdx = block.Instructions.IndexOf(stores[0]);
                                if (firstIdx < 0) { valid = false; break; }
                                foreach (var removed in stores)
                                {
                                    if (!keptSet.Contains(removed))
                                    {
                                        removed.OpCode = OpCode.Nop;
                                        removed.SetOperands();
                                    }
                                }
                                block.Instructions.Insert(firstIdx, new Instruction(stores[0].Index, OpCode.Move, dstOp, new VectorZeroLiteral()));
                                changed = true; position = end;
                                break;
                            }

                            foreach (var removed in stores.Concat(reads.Select(r => r.Load))) { removed.OpCode = OpCode.Nop; removed.SetOperands(); }
                            IOperand srcOp = zero
                                ? new VectorZeroLiteral()
                                : sourceField != null
                                    ? new FieldReference(sourceField, sourceValue!, sourceField.Offset)
                                    : sourceValue!.Type is ByRefTypeAnalysisContext
                                        ? new MemoryOperand(sourceValue!, addend: 0) { IsWholeValue = true }
                                        : sourceValue!;
                            // If post-copy field overrides were interleaved mid-copy, emit the whole-struct copy
                            // at stores[0] (BEFORE the overrides) so the overrides win in exact native order.
                            var copySlot = postCopyOverrides.Count > 0 ? stores[0] : instruction;
                            copySlot.OpCode = OpCode.Move;
                            copySlot.SetOperands(dstOp, srcOp);
                            changed = true; position = end;
                            break;
                        }
                    }
                    else if (!PrivateIndependent(instruction, destination, sourceValue, isReturnBufferAlias)) { valid = false; break; }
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

        bool SourceSliceZeroedInBlock(Instruction[] blkBody, int beforeIdx, LocalVariable srcOwner, long sliceOff, int sliceWidth)
        {
            var zeroCov = new bool[sliceWidth];
            for (var k = beforeIdx - 1; k >= 0; k--)
            {
                var p = blkBody[k];
                if (p.IsCall || p.OpCode is OpCode.IndirectCall) return false;
                if (p is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable mb, Index: null, Scale: 0 } mm, var mv] }
                    && ReferenceEquals(mb, srcOwner) && mm.Addend < sliceOff + sliceWidth && mm.Addend + System.Math.Max(1, mm.WidthBits / 8) > sliceOff)
                {
                    var r = Resolve(mv);
                    if (r is not (VectorZeroLiteral or Immediate { Value: 0 } or DoubleLiteral { Value: 0.0 } or FloatLiteral { Value: 0.0f }))
                        return false;
                    var ovS = System.Math.Max(sliceOff, mm.Addend);
                    var ovE = System.Math.Min(sliceOff + sliceWidth, mm.Addend + mm.WidthBits / 8);
                    for (var b = (int)(ovS - sliceOff); b < (int)(ovE - sliceOff); b++) zeroCov[b] = true;
                    if (zeroCov.All(x => x)) return true;
                }
            }
            return zeroCov.All(x => x);
        }

        bool SourceSliceForwardedTo(Graphs.ISILControlFlowGraph cfgGraph, Graphs.Block curBlock, Instruction[] blkBody, int beforeIdx,
            LocalVariable srcOwner, long sliceOff, int sliceWidth, IOperand expectedVal)
        {
            // Verify `[srcOwner + sliceOff .. + sliceWidth)` was last written with `expectedVal` (no intervening clobber)
            // in `curBlock` before `beforeIdx`, or in every immediate single-step dominating predecessor (e.g. guard block).
            if (FindLastStoreInSegment(blkBody, beforeIdx, srcOwner, sliceOff, sliceWidth, expectedVal, out var matched, out var clobbered))
                return matched;
            if (clobbered || curBlock.Predecessors.Count == 0) return false;
            var allPredsMatch = true;
            foreach (var pred in curBlock.Predecessors)
            {
                if (!FindLastStoreInSegment(pred.Instructions.ToArray(), pred.Instructions.Count, srcOwner, sliceOff, sliceWidth, expectedVal, out var pMatched, out _) || !pMatched)
                { allPredsMatch = false; break; }
            }
            return allPredsMatch;
        }

        bool FindLastStoreInSegment(Instruction[] segBody, int beforeIdx, LocalVariable srcOwner, long sliceOff, int sliceWidth,
            IOperand expectedVal, out bool matched, out bool clobbered)
        {
            matched = false;
            clobbered = false;
            for (var k = beforeIdx - 1; k >= 0; k--)
            {
                var p = segBody[k];
                if (p.IsCall || p.OpCode is OpCode.IndirectCall) { clobbered = true; return false; }
                if (p is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable mb, Index: null, Scale: 0 } mm, var mv] }
                    && ReferenceEquals(mb, srcOwner) && mm.Addend < sliceOff + sliceWidth && mm.Addend + System.Math.Max(1, mm.WidthBits / 8) > sliceOff)
                {
                    if (mm.Addend == sliceOff && mm.WidthBits == sliceWidth * 8
                        && ReferenceEquals(Resolve(mv), expectedVal))
                    {
                        matched = true;
                        return true;
                    }
                    clobbered = true;
                    return false;
                }
            }
            return false;
        }

        static bool AllWideStorageAccessesWithinBounds(Graphs.ISILControlFlowGraph cfgGraph, LocalVariable wideLocal, int structSize)
        {
            foreach (var ins in cfgGraph.Instructions)
                foreach (var op in ins.Operands)
                    if (op is MemoryOperand m && ReferenceEquals(m.Base, wideLocal))
                    {
                        if (m.Index != null || m.Scale != 0) return false;
                        var w = System.Math.Max(1, m.WidthBits / 8);
                        if (m.Addend < 0 || m.Addend + w > structSize) return false;
                    }
            return true;
        }

        bool SafeSource(LocalVariable value) => IsSafeSource(graph, value, method.AppContext);
    }

    internal static FieldAnalysisContext? FindContainingStructField(TypeAnalysisContext ownerType, long offset, int ptrSize)
    {
        if (ownerType is GenericParameterTypeAnalysisContext gp)
        {
            foreach (var constraint in gp.ConstraintTypes)
            {
                if (constraint.IsInterface || constraint.IsValueType) continue;
                if (FindContainingStructField(constraint, offset, ptrSize) is { } matched)
                    return matched;
            }
            return null;
        }
        if (ownerType is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)
                || !GenericInstanceFieldLayout.TryCollectFieldsInRange(git, offset, offset + 1, out var rangeFields))
                return null;
            foreach (var (f, fOff, fSz) in rangeFields)
            {
                if (!f.FieldType.IsValueType || f.FieldType.IsEnumType) continue;
                if (fSz is > 8 and <= 4096 && offset >= fOff && offset < fOff + fSz)
                    return f;
            }
            return null;
        }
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

    internal static bool IsSafeSource(Graphs.ISILControlFlowGraph graph, LocalVariable value, ApplicationAnalysisContext? app = null)
    {
        if (value.Register.IsStorage) return true; // its addresses/reads have already been bound and checked
        var aliases = new HashSet<LocalVariable> { value };
        for (var more = true; more;)
        {
            more = false;
            foreach (var instruction in graph.Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copied, LocalVariable source] }
                    && !copied.Register.IsStorage && copied.Name != "returnBuffer"
                    && aliases.Contains(source)) more |= aliases.Add(copied);
        }
        foreach (var instruction in graph.Instructions)
        {
            if (instruction.Destination is MemoryOperand { Base: LocalVariable owner } && aliases.Contains(owner)) return false;
            if (instruction.Operands.Any(operand => operand is AddressOf { Target: MemoryOperand { Base: LocalVariable owner } }
                && aliases.Contains(owner))) return false;
            // A native value parameter owns writable storage. An opaque
            // callee or an aliased receiver can change it before the copy.
            // Exclude the call's own return destination (Operands[1]) and provably unread
            // speculative native argument registers (e.g. rdx on il2cpp_codegen_initialize_runtime_metadata).
            if (instruction.IsCall)
            {
                var argStart = instruction.OpCode == OpCode.Call ? 2 : 1;
                for (var oi = 0; oi < instruction.Operands.Count; oi++)
                {
                    if (instruction.OpCode == OpCode.Call && oi == 1) continue; // call's own return destination
                    var op = instruction.Operands[oi];
                    if (op is LocalVariable lv && aliases.Contains(lv))
                    {
                        if (oi >= argStart && app != null && CalleeDoesNotReadAnyRegArg(app, instruction, oi))
                            continue;
                        return false;
                    }
                    if (oi != 0 && KeyFunctionRecovery.ReadLocals(op).Any(aliases.Contains))
                        return false;
                }
            }
        }
        return true;
    }

    private static ulong ResolveNativeCallVa(ApplicationAnalysisContext app, IOperand target) => target switch
    {
        Immediate { UnsignedValue: var va } => va,
        StringLiteral { Value: var name } => app.GetOrCreateKeyFunctionAddresses().Pairs.FirstOrDefault(p => p.Key == name).Value,
        _ => 0ul,
    };

    private static bool IsVolatileXmmClobberingOp(Instruction ins) =>
        ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.Box or OpCode.Newobj or OpCode.NewArr
            or OpCode.RunClassConstructor or OpCode.GetType or OpCode.NewException;

    private static bool CalleeDoesNotReadAnyRegArg(ApplicationAnalysisContext app, Instruction call, int opIdx)
    {
        if (!call.IsCall || call.Operands.Count == 0 || call.NativeArgumentRegisters is not { } nativeRegs)
            return false;
        var startArg = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var regSlotIdx = opIdx - startArg;
        if (regSlotIdx < 0 || regSlotIdx >= nativeRegs.Count) return false;
        var regName = nativeRegs[regSlotIdx];
        if (call.Operands[0] is StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata" or "il2cpp_codegen_initialize_runtime_metadata_inline" })
            return regName != "rcx";
        var nativeReg = regName switch
        {
            "rcx" => Iced.Intel.Register.RCX,
            "rdx" => Iced.Intel.Register.RDX,
            "r8" => Iced.Intel.Register.R8,
            "r9" => Iced.Intel.Register.R9,
            "xmm0" => Iced.Intel.Register.XMM0,
            "xmm1" => Iced.Intel.Register.XMM1,
            "xmm2" => Iced.Intel.Register.XMM2,
            "xmm3" => Iced.Intel.Register.XMM3,
            "xmm4" => Iced.Intel.Register.XMM4,
            "xmm5" => Iced.Intel.Register.XMM5,
            _ => Iced.Intel.Register.None,
        };
        if (nativeReg == Iced.Intel.Register.None) return false;
        var targetVa = ResolveNativeCallVa(app, call.Operands[0]);
        if (targetVa != 0)
            return InstructionSets.X86RegisterInputs.ForApplication(app)?.DoesNotRead(targetVa, nativeReg) == true
                || InstructionSets.X86RegisterInputs.SemanticCallDoesNotRead(app, targetVa, nativeReg);
        if (call.Operands[0] is MethodAnalysisContext resolvedCallee)
        {
            var conv = app.InstructionSet.CallingConventionResolver;
            if (conv != null && !conv.ResolveForManaged(resolvedCallee)
                .Take((resolvedCallee.IsStatic ? 0 : 1) + resolvedCallee.Parameters.Count)
                .Any(a => a is Register r && r.Name == regName))
                return true;
            return resolvedCallee.UnderlyingPointer != 0
                && InstructionSets.X86RegisterInputs.ForApplication(app)?.DoesNotRead(resolvedCallee.UnderlyingPointer, nativeReg) == true;
        }
        return false;
    }

    internal static IOperand DefaultClobberedArg(Instruction call, int opIdx)
    {
        if (call.IsCall && call.Operands.Count > 0 && call.Operands[0] is MethodAnalysisContext callee)
        {
            var argStart = (call.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
            var paramIdx = opIdx - argStart;
            if (paramIdx >= 0 && paramIdx < callee.Parameters.Count)
            {
                var pType = callee.Parameters[paramIdx].ParameterType.FullName;
                if (pType == "System.Single") return new FloatLiteral(0f);
                if (pType == "System.Double") return new DoubleLiteral(0d);
            }
        }
        return new VectorZeroLiteral();
    }

    internal static bool CalleeDoesNotReadRegArg(ApplicationAnalysisContext app, Instruction call, int opIdx)
    {
        if (!call.IsCall || call.Operands.Count == 0 || call.NativeArgumentRegisters is not { } nativeRegs)
            return false;
        var startArg = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var regSlotIdx = opIdx - startArg;
        if (regSlotIdx < 0 || regSlotIdx >= nativeRegs.Count) return false;
        var regName = nativeRegs[regSlotIdx];
        var xmmReg = regName switch
        {
            "xmm0" => Iced.Intel.Register.XMM0,
            "xmm1" => Iced.Intel.Register.XMM1,
            "xmm2" => Iced.Intel.Register.XMM2,
            "xmm3" => Iced.Intel.Register.XMM3,
            "xmm4" => Iced.Intel.Register.XMM4,
            "xmm5" => Iced.Intel.Register.XMM5,
            _ => Iced.Intel.Register.None,
        };
        if (xmmReg == Iced.Intel.Register.None) return false;
        var targetVa = ResolveNativeCallVa(app, call.Operands[0]);
        if (targetVa != 0)
            return InstructionSets.X86RegisterInputs.ForApplication(app)?.DoesNotRead(targetVa, xmmReg) == true
                || InstructionSets.X86RegisterInputs.SemanticCallDoesNotRead(app, targetVa, xmmReg);
        if (call.Operands[0] is MethodAnalysisContext resolvedCallee)
        {
            var conv = app.InstructionSet.CallingConventionResolver;
            if (conv != null && !conv.ResolveForManaged(resolvedCallee)
                .Take((resolvedCallee.IsStatic ? 0 : 1) + resolvedCallee.Parameters.Count)
                .Any(a => a is Register r && r.Name == regName))
                return true;
            return resolvedCallee.UnderlyingPointer != 0
                && InstructionSets.X86RegisterInputs.ForApplication(app)?.DoesNotRead(resolvedCallee.UnderlyingPointer, xmmReg) == true;
        }
        return false;
    }

    private static bool IsHoistedLoadSafeAndStable(Graphs.Block loadBlock, Instruction load, Graphs.Block useBlock, int useStopIdx,
        LocalVariable owner, LocalVariable destination, bool isReturnBufferAlias, List<(Instruction Load, Graphs.Block LoadBlock)> recordedReads,
        Dictionary<LocalVariable, Instruction?> definitions)
    {
        var loadIdx = loadBlock.Instructions.IndexOf(load);
        if (loadIdx < 0) return false;
        // Prove removing `load` cannot eliminate a NullReferenceException on paths skipping `useBlock`:
        // either `owner` is private local storage or was already dereferenced in `loadBlock` before `load`.
        var safeToRemove = owner.Register.IsStorage;
        if (!safeToRemove)
        {
            for (var i = 0; i < loadIdx; i++)
            {
                var prev = loadBlock.Instructions[i];
                if (prev.Operands.Any(o => o is MemoryOperand { Base: LocalVariable b } && ReferenceEquals(b, owner)
                    || o is FieldReference { Local: LocalVariable fl } && ReferenceEquals(fl, owner)))
                {
                    safeToRemove = true;
                    break;
                }
            }
        }
        if (!safeToRemove) return false;

        // Every instruction after `load` in `loadBlock` must be read-only / source-stable before the copy starts.
        for (var i = loadIdx + 1; i < loadBlock.Instructions.Count; i++)
        {
            if (!IsSourceStableBeforeCopy(loadBlock.Instructions[i], destination, owner, isReturnBufferAlias))
                return false;
        }

        // Prefix of `useBlock` before the copy starts must likewise contain no calls or aliasing writes.
        var recordedSet = new HashSet<Instruction>(recordedReads.Select(r => r.Load));
        for (var i = 0; i < useStopIdx && i < useBlock.Instructions.Count; i++)
        {
            var ins = useBlock.Instructions[i];
            if (recordedSet.Contains(ins)) continue;
            if (!IsSourceStableBeforeCopy(ins, destination, owner, isReturnBufferAlias))
                return false;
        }

        // Backward BFS from `useBlock` stopping at `loadBlock`: every intermediate block on paths
        // from `loadBlock` to `useBlock` must contain only read-only / source-stable instructions.
        var visited = new HashSet<Graphs.Block> { loadBlock, useBlock };
        var queue = new Queue<Graphs.Block>();
        foreach (var pred in useBlock.Predecessors)
            if (visited.Add(pred)) queue.Enqueue(pred);

        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            foreach (var ins in cur.Instructions)
            {
                if (!IsSourceStableBeforeCopy(ins, destination, owner, isReturnBufferAlias))
                    return false;
            }
            if (cur.Predecessors.Count == 0) return false;
            foreach (var pred in cur.Predecessors)
                if (visited.Add(pred)) queue.Enqueue(pred);
        }
        return true;

        static bool IsSourceStableBeforeCopy(Instruction ins, LocalVariable dest, LocalVariable srcOwner, bool isRetBufAlias)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump or OpCode.Phi)
                return true;
            if (ins.IsCall || !ins.IsFallThrough
                || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.AtomicOr or OpCode.CompareExchange or OpCode.MemoryBarrier or OpCode.Invalid or OpCode.NotImplemented)
                return false;
            // Must write only to a register/local (rejects ALL memory/field/array stores!).
            if (ins.Destination is not LocalVariable written || ReferenceEquals(written, dest) || ReferenceEquals(written, srcOwner))
                return false;
            // Reject reading or taking the address of `dest` (except pure ByRef pointer copy).
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable copiedRef] }
                && ReferenceEquals(copiedRef, dest)
                && (dest.Type is ByRefTypeAnalysisContext || dest.Name == "returnBuffer" || isRetBufAlias))
                return true;
            foreach (var op in ins.Operands.Skip(1))
            {
                if (KeyFunctionRecovery.ReadLocals(op).Contains(dest))
                    return false;
            }
            return true;
        }
    }

    internal static bool IsSpeculativeClobberedCallUse(Graphs.ISILControlFlowGraph graph, Graphs.Block readBlock,
        Instruction read, Instruction use, LocalVariable vector, out List<int> matchingOpIndices, ApplicationAnalysisContext? app = null)
    {
        matchingOpIndices = [];
        // Only unresolved calls / indirect calls / key-function calls — OR resolved COMDAT calls whose
        // actual native body provably does not read this Win64 volatile XMM register.
        if (!use.IsCall && use.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
            return false;

        var startArg = use.OpCode == OpCode.CallVoid ? 1 : 2;
        for (var i = 0; i < use.Operands.Count; i++)
        {
            if (i < startArg)
            {
                if (DeadCodeEliminator.UsedLocals(use).Contains(vector) && KeyFunctionRecovery.ReadLocals(use.Operands[i]).Contains(vector))
                    return false;
                continue;
            }
            if (ReferenceEquals(use.Operands[i], vector))
                matchingOpIndices.Add(i);
            else if (KeyFunctionRecovery.ReadLocals(use.Operands[i]).Contains(vector))
                return false;
        }
        if (matchingOpIndices.Count == 0) return false;

        // If `use` itself provably does NOT read the Win64 XMM slot(s) holding `vector`
        // (e.g. `il2cpp_value_box`, `il2cpp_array_new_specific`, a resolved managed callee,
        // or a `RuntimeMethodInfoAnalysisContext` indirect call whose ABI signature does not
        // use that XMM register), then `vector` is provably unread even without an intervening call!
        if (app != null && (use.IsCall || use.OpCode == OpCode.IndirectCall) && use.Operands.Count > 0 && use.NativeArgumentRegisters is { } nativeRegs)
        {
            MethodAnalysisContext? resolvedTargetMethod = use.Operands[0] as MethodAnalysisContext;
            if (resolvedTargetMethod == null && use.OpCode == OpCode.IndirectCall
                && use.Operands[0] is MemoryOperand { Base: LocalVariable indBase, Index: null, Scale: 0, Addend: 0 or 8 }
                && indBase.Type is RuntimeMethodInfoAnalysisContext rmi && !rmi.RepresentedMethod.IsAbstract)
                resolvedTargetMethod = rmi.RepresentedMethod;

            var allUnusedAtCallee = true;
            foreach (var opIdx in matchingOpIndices)
            {
                var regSlotIdx = opIdx - startArg;
                if (regSlotIdx < 0 || regSlotIdx >= nativeRegs.Count) { allUnusedAtCallee = false; break; }
                var xmmReg = nativeRegs[regSlotIdx] switch
                {
                    "xmm0" => Iced.Intel.Register.XMM0,
                    "xmm1" => Iced.Intel.Register.XMM1,
                    "xmm2" => Iced.Intel.Register.XMM2,
                    "xmm3" => Iced.Intel.Register.XMM3,
                    "xmm4" => Iced.Intel.Register.XMM4,
                    "xmm5" => Iced.Intel.Register.XMM5,
                    _ => Iced.Intel.Register.None,
                };
                if (xmmReg == Iced.Intel.Register.None) { allUnusedAtCallee = false; break; }
                var targetVa = use.IsCall ? ResolveNativeCallVa(app, use.Operands[0]) : 0ul;
                if (targetVa != 0)
                {
                    if (InstructionSets.X86RegisterInputs.ForApplication(app)?.DoesNotRead(targetVa, xmmReg) != true
                        && !InstructionSets.X86RegisterInputs.SemanticCallDoesNotRead(app, targetVa, xmmReg))
                    { allUnusedAtCallee = false; break; }
                }
                else if (resolvedTargetMethod != null)
                {
                    var conv = app.InstructionSet.CallingConventionResolver;
                    var regName = nativeRegs[regSlotIdx];
                    var unusedBySig = conv != null && !conv.ResolveForManaged(resolvedTargetMethod)
                        .Take((resolvedTargetMethod.IsStatic ? 0 : 1) + resolvedTargetMethod.Parameters.Count)
                        .Any(a => a is Register r && r.Name == regName);
                    if (!unusedBySig && (resolvedTargetMethod.UnderlyingPointer == 0
                        || InstructionSets.X86RegisterInputs.ForApplication(app)?.DoesNotRead(resolvedTargetMethod.UnderlyingPointer, xmmReg) != true))
                    { allUnusedAtCallee = false; break; }
                }
                else
                {
                    allUnusedAtCallee = false;
                    break;
                }
            }
            if (allUnusedAtCallee) return true;
        }

        if (use.IsCall && use.Operands.Count > 0 && use.Operands[0] is MethodAnalysisContext resolvedTarget)
        {
            var xmmReg = vector.Register.Name switch
            {
                "xmm0" => Iced.Intel.Register.XMM0,
                "xmm1" => Iced.Intel.Register.XMM1,
                "xmm2" => Iced.Intel.Register.XMM2,
                "xmm3" => Iced.Intel.Register.XMM3,
                "xmm4" => Iced.Intel.Register.XMM4,
                "xmm5" => Iced.Intel.Register.XMM5,
                _ => Iced.Intel.Register.None,
            };
            if (app == null || resolvedTarget.UnderlyingPointer == 0 || xmmReg == Iced.Intel.Register.None
                || InstructionSets.X86RegisterInputs.ForApplication(app)?.DoesNotRead(resolvedTarget.UnderlyingPointer, xmmReg) != true)
                return false;
        }

        // Verify that EVERY path from `read` to `use` passes through at least one intervening call
        // (or native-call-lowered runtime helper op such as Box/Newobj) which clobbers Win64 volatile xmm0..xmm5.
        var readIdx = readBlock.Instructions.IndexOf(read);
        var useBlock = graph.FindBlockByInstruction(use);
        if (readIdx < 0 || useBlock == null) return false;
        var useIdx = useBlock.Instructions.IndexOf(use);

        if (readBlock == useBlock && useIdx > readIdx)
        {
            for (var k = readIdx + 1; k < useIdx; k++)
            {
                if (IsVolatileXmmClobberingOp(readBlock.Instructions[k])) return true;
            }
            return false;
        }

        // Check if there is any call-free path from (readBlock, readIdx+1) to (useBlock, useIdx).
        for (var k = readIdx + 1; k < readBlock.Instructions.Count; k++)
        {
            if (IsVolatileXmmClobberingOp(readBlock.Instructions[k])) return true; // all paths exiting readBlock hit a call!
        }

        var visited = new HashSet<Graphs.Block> { readBlock };
        var stack = new Stack<Graphs.Block>();
        foreach (var succ in readBlock.Successors) stack.Push(succ);
        while (stack.Count > 0)
        {
            var cur = stack.Pop();
            if (cur == useBlock)
            {
                var hitCallBeforeUse = false;
                for (var k = 0; k < useIdx; k++)
                {
                    if (IsVolatileXmmClobberingOp(cur.Instructions[k]))
                    { hitCallBeforeUse = true; break; }
                }
                if (!hitCallBeforeUse) return false; // found a call-free path!
                continue;
            }
            if (!visited.Add(cur)) continue;
            var hasCall = cur.Instructions.Any(IsVolatileXmmClobberingOp);
            if (hasCall) continue;
            foreach (var succ in cur.Successors) stack.Push(succ);
        }
        return true;
    }

    private static bool PrivateIndependent(Instruction instruction, LocalVariable destination, LocalVariable? source, bool isReturnBufferAlias = false)
    {
        if (instruction.OpCode == OpCode.Nop) return true;
        if (instruction.IsCall || !instruction.IsFallThrough || instruction.OpCode is OpCode.Invalid or OpCode.NotImplemented) return false;
        if (instruction.Destination is not LocalVariable written || written == destination || written == source) return false;
        // Copying a ByRef pointer itself (e.g. Win64 `mov rax, rcx` returning the hidden return buffer
        // pointer between load and store) does not read any byte contents of `destination`.
        if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable copiedRef] }
            && ReferenceEquals(copiedRef, destination)
            && (destination.Type is ByRefTypeAnalysisContext || destination.Name == "returnBuffer" || isReturnBufferAlias))
            return true;
        if (instruction.Operands.Skip(1).OfType<LocalVariable>().Any(read => read == destination)) return false;
        // Keep pure register/literal/address calculations (including format StringLiterals loaded
        // while copying a ParamsArray argument, or read-only runtime-metadata pointer dereferences
        // such as `MethodInfo->klass->rgctx_data` interleaved during a struct copy).
        return instruction.Operands.Skip(1).All(operand => operand is LocalVariable or Immediate or VectorZeroLiteral
            or StringLiteral or FloatLiteral or DoubleLiteral or TypeAnalysisContext
            || operand is AddressOf { Target: LocalVariable { Register.IsStorage: true } }
            || operand is MemoryOperand
            {
                Base: LocalVariable { Type: RuntimeMethodInfoAnalysisContext or RuntimeClassTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext },
                Index: null, Scale: 0
            });
    }
}
