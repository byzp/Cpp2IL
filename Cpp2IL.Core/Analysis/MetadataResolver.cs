using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL;

namespace Cpp2IL.Core.Analysis;

public static class MetadataResolver
{
    public static void ResolveAll(MethodAnalysisContext method)
    {
        ReadOnlyIntegerRecovery.Run(method);
        ResolveCalls(method);
        ResolveGetter(method);
        NativeEmptyStringInitializationRecovery.Run(method);
        ResolveMetadataUsages(method);
        MetadataInitializationFlagRecovery.Resolve(method);
    }

    /// <summary>
    /// Resolves <c>Move local, [absoluteAddress]</c> loads of IL2CPP metadata-usage globals into a
    /// strongly-typed operand: a string literal, a class token (<see cref="TypeAnalysisContext"/>),
    /// an Il2CppType* (<see cref="RuntimeTypeMetadataAnalysisContext"/>), or a MethodInfo* usage
    /// (<see cref="RuntimeMethodInfoAnalysisContext"/>)
    /// naming the method it refers to (also used to type the local - see <see cref="LocalVariables"/>),
    /// or likewise a <see cref="RuntimeFieldInfoAnalysisContext"/> for a FieldInfo* usage.
    /// </summary>
    private static void ResolveMetadataUsages(MethodAnalysisContext method)
    {
        var libContext = method.AppContext.LibCpp2IlContext;
        var instructions = method.ControlFlowGraph!.Instructions;

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode != OpCode.Move)
                continue;

            if (instruction.Operands[0] is not LocalVariable)
                continue;

            var address = instruction.Operands[1] switch
            {
                MemoryOperand { Base: null, Index: null, Scale: 0, IsFloatingPoint: false } memory
                    when memory.WidthBits == method.AppContext.Binary.PointerSizeBytes * 8 => (ulong)memory.Addend,
                _ => 0ul,
            };

            if (address == 0)
                continue;

            // Its shared cache/storage protocol must be kept, including reads
            // for which initialization has not been proven on every path.
            if (NativeEmptyStringInitializationRecovery.IsSlot(method.AppContext, address))
                continue;

            // String literal.
            var stringLiteral = libContext.GetLiteralByAddress(address);
            if (stringLiteral != null)
            {
                instruction.SetOperand(1, new StringLiteral(stringLiteral));
                continue;
            }

            // TypeInfo names an Il2CppClass*, while Type names an Il2CppType*.
            // Only the former can serve as a class/status/static-storage receiver.
            if (method.DeclaringType is { } declaringType)
            {
                var typeGlobal = libContext.GetRawTypeGlobalByAddress(address);
                if (typeGlobal?.Type is MetadataUsageType.Type or MetadataUsageType.TypeInfo)
                {
                    var represented = declaringType.AppContext.ResolveIl2CppType(typeGlobal.AsType());
                    instruction.SetOperand(1, typeGlobal.Type == MetadataUsageType.TypeInfo ? represented
                        : new RuntimeTypeMetadataAnalysisContext(represented, represented.DeclaringAssembly));
                    continue;
                }
            }

            // Method metadata usage (MethodInfo*). On metadata v27+ GetMethodGlobalByAddress can return
            // any global, so confirm it is actually a method before resolving - the resolver's switch
            // throws on other usage kinds.
            var methodUsage = libContext.GetMethodGlobalByAddress(address);
            if (methodUsage?.Type is MetadataUsageType.MethodDef or MetadataUsageType.MethodRef
                && method.AppContext.ResolveContextForMethod(methodUsage) is { DeclaringType: { } methodDeclaringType } methodContext)
            {
                instruction.SetOperand(1, new RuntimeMethodInfoAnalysisContext(methodContext, methodDeclaringType.DeclaringAssembly));
                continue;
            }

            // Field metadata usage (FieldInfo*), e.g. the RuntimeFieldHandle passed to InitializeArray.
            if (libContext.GetRawFieldGlobalByAddress(address) is { Type: MetadataUsageType.FieldInfo } fieldUsage
                && method.AppContext.ResolveContextForField(fieldUsage.AsField()) is { DeclaringType.DeclaringAssembly: { } fieldAssembly } fieldContext)
                instruction.SetOperand(1, new RuntimeFieldInfoAnalysisContext(fieldContext, fieldAssembly));
        }
    }

    /// <summary>
    /// Replaces every <c>[base + addend]</c> memory operand whose base is a typed local with a
    /// <see cref="FieldReference"/> to the field at that offset. Returns whether any operand was
    /// resolved this pass, so the type/field fixpoint can detect convergence: as more bases become
    /// typed (a field load types its result, which is the base of the next load), more offsets
    /// resolve, so this is re-run until it stops finding new fields.
    /// </summary>
    public static bool ResolveFieldOffsets(MethodAnalysisContext method, bool deferWideStructChunks = false)
    {
        var changed = NativeWideValueSpills.Run(method);

        // A static field at offset 0 of static_fields has no `Add` instruction when its address
        // is passed directly to a ByRef or value-type `this` parameter (e.g. `Int32.ToString(ref StaticInt)`).
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands.Count < 2 || instruction.Operands[0] is not MethodAnalysisContext callee)
                continue;
            var argBase = instruction.OpCode == OpCode.Call ? 2 : 1;
            var totalExpected = (callee.IsStatic ? 0 : 1) + callee.Parameters.Count;
            for (var paramPos = 0; paramPos < totalExpected && argBase + paramPos < instruction.Operands.Count; paramPos++)
            {
                if (instruction.Operands[argBase + paramPos] is not LocalVariable { Type: StaticFieldStorageTypeAnalysisContext } storageLocal)
                    continue;
                TypeAnalysisContext expectedParamType;
                if (!callee.IsStatic && paramPos == 0)
                {
                    if (callee.DeclaringType == null || !callee.DeclaringType.IsValueType) continue;
                    expectedParamType = new ByRefTypeAnalysisContext(callee.DeclaringType);
                }
                else
                {
                    var pIdx = paramPos - (callee.IsStatic ? 0 : 1);
                    if (pIdx < 0 || pIdx >= callee.Parameters.Count) continue;
                    expectedParamType = callee.Parameters[pIdx].ParameterType;
                }
                if (expectedParamType is not ByRefTypeAnalysisContext { ElementType: var elemType })
                    continue;
                if (FindFieldReference(storageLocal, 0, allowInterior: true) is not { Field.IsStatic: true } staticFieldRef)
                    continue;
                if (NativeMethodInfoDispatchRecovery.SameType(staticFieldRef.Field.FieldType, elemType))
                {
                    instruction.SetOperand(argBase + paramPos, new AddressOf(staticFieldRef));
                    changed = true;
                }
                else if (staticFieldRef.Field.FieldType.IsValueType && NativeScalarValueLayout.Width(staticFieldRef.Field.FieldType) == null)
                {
                    try
                    {
                        var nested = NativeScalarFieldAccessAnalysisContext.CreateInteriorAddress(staticFieldRef.Field, 0);
                        if (NativeMethodInfoDispatchRecovery.SameType(nested.FieldType, elemType))
                        {
                            instruction.SetOperand(argBase + paramPos, new AddressOf(new FieldReference(nested, storageLocal, 0)));
                            changed = true;
                        }
                    }
                    catch (DecompilerException) { }
                }
            }
        }

        // lea of a field is a managed field address, not arithmetic on an object.
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract)
                || instruction.Operands is not [LocalVariable address, LocalVariable owner, Immediate offset])
                continue;
            var displacement = instruction.OpCode == OpCode.Add ? (long)offset.Value : -(long)offset.Value;
            if (displacement == 0)
                continue;
            if (FindFieldReference(owner, displacement, true) is not { } field)
                continue;
            if (field.Offset != field.Field.Offset)
                field = new FieldReference(NativeScalarFieldAccessAnalysisContext.CreateInteriorAddress(field.Field,
                    checked(field.Offset - field.Field.Offset)), field.Local, field.Offset);
            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(address, new AddressOf(field));
            address.Type = new ByRefTypeAnalysisContext(field.Field.FieldType);
            changed = true;
        }

        var addresses = method.ControlFlowGraph.Instructions
            .Where(i => i.OpCode == OpCode.Move && i.Operands is [LocalVariable, AddressOf { Target: FieldReference }])
            .GroupBy(i => (LocalVariable)i.Operands[0]).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => (FieldReference)((AddressOf)g.Single().Operands[1]).Target);

        // A copied SSA address still refers to the same storage. Do not infer
        // an address through a join or a local with multiple definitions.
        if (addresses.Count != 0)
        {
            var copies = method.ControlFlowGraph.Instructions
                .Where(instruction => instruction.Destination is LocalVariable)
                .GroupBy(instruction => (LocalVariable)instruction.Destination!)
                .Where(group => group.Count() == 1)
                .Select(group => group.Single())
                .Where(instruction => instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable] })
                .ToArray();
            bool copied;
            do
            {
                copied = false;
                foreach (var copy in copies)
                    if (!addresses.ContainsKey((LocalVariable)copy.Operands[0])
                        && addresses.TryGetValue((LocalVariable)copy.Operands[1], out var address))
                    {
                        addresses.Add((LocalVariable)copy.Operands[0], address);
                        copied = true;
                    }
            } while (copied);
        }

        var definitions = MetadataValueProof.Definitions(method.ControlFlowGraph!.Instructions);

        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            // Pass 1 (pre-pass on raw MemoryOperands): split coalesced wide constant stores,
            // trailing-padding zero stores, and coalesced 128-bit load->store field-span transfers
            // BEFORE Pass 2 resolves individual loads/stores (otherwise the preceding wide load
            // throws before its consuming store is visited).
            for (var instIdx = 0; instIdx < block.Instructions.Count; instIdx++)
            {
                var instruction = block.Instructions[instIdx];
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [MemoryOperand { Base: LocalVariable padLocal, Index: null, Scale: 0 } padMem, var padSrc]
                    && padMem.WidthBits is 8 or 16 or 32 or 64 && padMem.RequiredAlignment == 0
                    && IsManagedWholeValueLocal(padLocal)
                    && TryDropPurePaddingZeroStore(instruction, padLocal, padMem, padSrc, definitions, method))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move
                    && ((instruction.Operands is [MemoryOperand { Base: LocalVariable spanLocal, Index: null, Scale: 0 } spanMem, _]
                            && IsManagedWholeValueLocal(spanLocal)
                            && spanMem.IsLocalStorage == spanLocal.Register.IsNativeValueStorage
                            && spanLocal.Type?.FullName == "System.ReadOnlySpan`1<System.Char>")
                        || (instruction.Operands is [FieldReference { Local: { } spanFieldLocal }, _]
                            && IsManagedWholeValueLocal(spanFieldLocal)
                            && spanFieldLocal.Type?.FullName == "System.ReadOnlySpan`1<System.Char>"
                            && (spanLocal = spanFieldLocal) != null))
                    && TryRecoverInlinedStringAsSpan(block, instIdx, spanLocal, definitions, method))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [MemoryOperand { Base: LocalVariable autoDst, Index: null, Scale: 0, IsLocalStorage: true, WidthBits: 64 } autoMem, LocalVariable packedSrc]
                    && IsManagedWholeValueLocal(autoDst)
                    && TrySplitScalarStackPackIntoManagedFields(block, ref instIdx, instruction, autoDst, autoMem, packedSrc, definitions, method))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [MemoryOperand { Base: LocalVariable constValDst, Index: null, Scale: 0, IsLocalStorage: true, WidthBits: 128, Addend: 0 } constValMem, var constValSrc]
                    && constValDst.Register.IsNativeValueStorage && constValDst.Type is { IsValueType: true, IsEnumType: false }
                    && TryLowerConstant128IntoValueStorage(block, ref instIdx, instruction, constValDst, constValSrc, definitions, method))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [MemoryOperand { Base: LocalVariable storeBase, Index: null, Scale: 0, IsLocalStorage: false } storeMem, var storeSrc]
                    && storeMem.WidthBits is 16 or 32 or 64 or 128 && storeMem.RequiredAlignment == 0
                    && (TryCoalesceAdjacentZeroFieldStores(block, ref instIdx, instruction, storeBase, storeMem, storeSrc, definitions, method)
                        || TrySplitCoalescedConstantFieldStore(block, instIdx, instruction, storeBase, storeMem, storeSrc, definitions, method)
                        || TryNarrowConstantZeroOverTrailingPadding(instruction, storeBase, storeMem, storeSrc, definitions, method)
                        || TryNarrowTrailingPadding64BitStore(block, instruction, storeBase, storeMem, storeSrc, definitions, method)))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [MemoryOperand { Base: LocalVariable localPadBase, Index: null, Scale: 0, IsLocalStorage: true } localPadMem, var localPadSrc]
                    && localPadMem.WidthBits is 16 or 32 or 64 or 128 && localPadMem.RequiredAlignment == 0
                    && IsManagedWholeValueLocal(localPadBase)
                    && (TrySplitCoalescedConstantFieldStore(block, instIdx, instruction, localPadBase, localPadMem, localPadSrc, definitions, method)
                        || TryNarrowConstantZeroOverTrailingPadding(instruction, localPadBase, localPadMem, localPadSrc, definitions, method)
                        || (localPadMem.WidthBits == 64 && TryNarrowTrailingPadding64BitStore(block, instruction, localPadBase, localPadMem, localPadSrc, definitions, method))))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [MemoryOperand { Base: LocalVariable wideAggDst, Index: null, Scale: 0, RequiredAlignment: 0 } wideAggMem, LocalVariable packedStackSrc]
                    && wideAggMem.WidthBits is 64 or 128 && wideAggDst.Type != null
                    && TryUnpackUntypedStackPackStore(block, ref instIdx, instruction, wideAggDst, wideAggMem, packedStackSrc, definitions, method))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [MemoryOperand { Base: LocalVariable wideDstBase, Index: null, Scale: 0, IsLocalStorage: false, WidthBits: 128, RequiredAlignment: 0 } wideDstMem, LocalVariable wideVecSrc]
                    && TrySplitCoalescedWideFieldSpanTransfer(block, ref instIdx, instruction, wideDstBase, wideDstMem.Addend, wideVecSrc, definitions, method))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move && instruction.Operands is [FieldReference { Field: NativeAggregateFieldAnalysisContext, Local: LocalVariable wideAggBase, Offset: var wideAggOff }, LocalVariable wideAggSrc]
                    && TrySplitCoalescedWideFieldSpanTransfer(block, ref instIdx, instruction, wideAggBase, wideAggOff, wideAggSrc, definitions, method))
                {
                    changed = true;
                    continue;
                }
                if (instruction.OpCode == OpCode.Move
                    && instruction.Operands is [LocalVariable vecLoadDst, MemoryOperand { Base: LocalVariable vecLoadBase, IsLocalStorage: false, WidthBits: 128, RequiredAlignment: 0 } vecLoadMem]
                    && vecLoadBase.Type != null
                    && TryPeelNarrowVectorLoadSlices(block, ref instIdx, instruction, vecLoadDst, vecLoadBase, vecLoadMem, method))
                {
                    changed = true;
                    continue;
                }
            }

            // When `deferWideStructChunks` is active (during the LocalVariables fixpoint), collect any
            // (local, [spanStart..spanEnd)) for >16B value types that currently have a 128-bit chunk access
            // in this block so sibling narrower stores into the same struct stay MemoryOperands until
            // NativeStructChunkCoalescer / NativeReferenceValueCopies can coalesce the complete copy.
            List<(LocalVariable Base, long Start, long End)>? deferredSpans = null;
            if (deferWideStructChunks)
            {
                var ptrSz = method.AppContext.Binary.PointerSizeBytes;
                foreach (var ins in block.Instructions)
                {
                    foreach (var op in ins.Operands)
                    {
                        if (op is not MemoryOperand { Base: LocalVariable loc, Index: null, Scale: 0, WidthBits: 128 } wm || loc.Type == null)
                            continue;
                        var owner = loc.Type is ByRefTypeAnalysisContext br ? br.ElementType : loc.Type;
                        if (owner.IsValueType && !owner.IsEnumType)
                        {
                            var ownSz = TypeSizes.UnboxedSizeInCaller(owner, ptrSz, method);
                            if (ownSz > 16)
                            {
                                (deferredSpans ??= []).Add((loc, 0, ownSz));
                                continue;
                            }
                        }
                        if (!wm.IsLocalStorage && NativeReferenceValueCopies.FindContainingStructField(owner, wm.Addend, ptrSz) is { } cf)
                        {
                            var cfSz = TypeSizes.UnboxedSizeInCaller(cf.FieldType, ptrSz, method);
                            if (cfSz > 16)
                                (deferredSpans ??= []).Add((loc, cf.Offset, cf.Offset + cfSz));
                        }
                    }
                }
            }

            // Pass 2: resolve individual MemoryOperands to FieldReferences.
            for (var instIdx = 0; instIdx < block.Instructions.Count; instIdx++)
            {
                var instruction = block.Instructions[instIdx];
                // Normalize all-zero 128-bit stores to a 16-byte struct field into a plain FieldReference + VectorZeroLiteral
                // so IlGenerator emits clean initobj for any 16B value type (including closed generics / reference-bearing structs).
                if (instruction.OpCode == OpCode.Move
                    && instruction.Operands is [MemoryOperand { Base: LocalVariable zBase, Index: null, Scale: 0, IsLocalStorage: false, WidthBits: 128, RequiredAlignment: 0 } zMem, var zSrc]
                    && zBase.Type != null
                    && TryResolveConstantBits(zSrc, 128, definitions, out var zLow, out var zHigh) && zLow == 0 && zHigh == 0
                    && FindFieldReference(zBase, zMem.Addend, allowInterior: false) is { } zField
                    && zField.Offset == zField.Field.Offset
                    && zField.Field.FieldType.IsValueType
                    && TypeSizes.UnboxedSize(zField.Field.FieldType, method.AppContext.Binary.PointerSizeBytes) == 16)
                {
                    instruction.SetOperand(0, zField);
                    instruction.SetOperand(1, new VectorZeroLiteral());
                    changed = true;
                    continue;
                }
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    var operand = instruction.Operands[i];

                    if (operand is not MemoryOperand memory)
                        continue;

                    if (memory.IsWholeValue)
                        continue;

                    if (memory.IsLocalStorage)
                    {
                        if (!(memory.WidthBits is 8 or 16 or 32 or 64
                            && memory.Index == null && memory.Scale == 0
                            && memory.Base is LocalVariable storageLocal && IsManagedWholeValueLocal(storageLocal)))
                            continue;
                    }

                    // x64 SIB can place the reference in the index slot. For
                    // scale one, exchanging two pure locals preserves the byte
                    // address and exposes the tracked reference to typed loads.
                    if (!memory.IsLocalStorage && memory.WidthBits is 8 or 16 or 32 or 64 && memory.RequiredAlignment == 0
                        && memory.Scale is 0 or 1 && memory.Base is LocalVariable { Type: { } offsetType } integer
                        && (offsetType.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"
                            || method.AppContext.Binary.is32Bit && offsetType.FullName is "System.Int32" or "System.UInt32")
                        && memory.Index is LocalVariable { Type: ByRefTypeAnalysisContext or PointerTypeAnalysisContext } reference
                        && reference.Type is WrappedTypeAnalysisContext { ElementType: { } element }
                        && element is not (GenericParameterTypeAnalysisContext or GenericInstanceTypeAnalysisContext) && element.GenericParameters.Count == 0
                        && !NativeReferenceValueCopies.ContainsReferences(element))
                    {
                        memory.Base = reference; memory.Index = integer; memory.Scale = 1;
                        instruction.SetOperand(i, memory);
                        changed = true;
                    }

                    // Has to be [base (local) + addend (field offset)]
                    if (memory.Index != null || memory.Scale != 0)
                        continue;

                    if (memory.Base is not LocalVariable local || local?.Type == null)
                        continue;

                    if (memory.WidthBits == 128 && memory.RequiredAlignment != 0)
                        throw new DecompilerException("Cannot prove the native alignment of a vector memory access");

                    if (memory.WidthBits == 128 && memory.Addend == 0 && local.Type is PointerTypeAnalysisContext { ElementType.IsValueType: true } aggregatePointer
                        && TypeSizes.UnboxedSize(aggregatePointer.ElementType, local.Type.AppContext.Binary.PointerSizeBytes) == 16)
                    {
                        instruction.SetOperand(i, new FieldReference(NativeAggregateFieldAnalysisContext.Create(aggregatePointer.ElementType), local, 0));
                        changed = true;
                        continue;
                    }

                    if (memory.WidthBits == 128 && memory.Addend == 0 && local.Type is PointerTypeAnalysisContext pointer
                        && pointer.ElementType.FullName is "System.Byte" or "System.SByte" or "System.Void" && instruction.OpCode == OpCode.Move
                        && instruction.Operands[1 - i] is LocalVariable { Type: { IsValueType: true } } value)
                    {
                        instruction.SetOperand(i, new FieldReference(NativeAggregateFieldAnalysisContext.Create(value.Type), local, 0));
                        changed = true;
                        continue;
                    }

                    if (addresses.TryGetValue(local, out var addressedField))
                    {
                        var storage = addressedField.Field is NativeScalarFieldAccessAnalysisContext access ? access.Storage : addressedField.Field;
                        var offset = checked((int)(addressedField.Offset + memory.Addend));
                        if (memory.Addend < 0 && offset == 0 && addressedField.Offset == storage.Offset
                            && TryResolveScalarHeader(addressedField.Local, memory) is { } header)
                        {
                            instruction.SetOperand(i, ResolveFieldAccess(header, memory, i == 0 && instruction.OpCode == OpCode.Move, method)!);
                            changed = true;
                            continue;
                        }
                        if (offset != storage.Offset && NativeScalarValueLayout.Width(storage.FieldType) != null)
                            throw new DecompilerException("Cannot recover an interior native address as a complete scalar field");
                        if (ResolveFieldAccess(new FieldReference(storage, addressedField.Local, offset),
                            memory, i == 0 && instruction.OpCode == OpCode.Move, method) is { } addressedAccess)
                        {
                            instruction.SetOperand(i, addressedAccess);
                            changed = true;
                        }
                        continue;
                    }

                    if (FindFieldReference(local, memory.Addend, memory.WidthBits is 8 or 16 or 32 or 64) is { } resolved)
                    {
                        if (deferWideStructChunks && ShouldDeferWideStructChunk(local, memory, resolved, deferredSpans, method))
                            continue;
                        if (ResolveFieldAccess(resolved, memory, i == 0 && instruction.OpCode == OpCode.Move, method) is { } access)
                        {
                            instruction.SetOperand(i, access);
                            changed = true;
                        }
                    }
                }
            }
        }

        return changed;
    }

    // A negative displacement from an exact field address can reach the
    // owner's declared scalar header. Resolve that storage through the same
    // byref owner, without extending the addressed field's byte range.
    private static FieldReference? TryResolveScalarHeader(LocalVariable local, MemoryOperand memory)
    {
        if (memory.WidthBits is not (8 or 16 or 32 or 64) || memory.RequiredAlignment != 0
            || local.Type is not ByRefTypeAnalysisContext { ElementType: { IsValueType: true } owner }
            || (owner.Attributes & System.Reflection.TypeAttributes.LayoutMask) != System.Reflection.TypeAttributes.SequentialLayout
            || owner.BaseType?.FullName != "System.ValueType" || NativeReferenceValueCopies.ContainsReferences(owner)
            || owner.Fields.FirstOrDefault(field => !field.IsStatic && (field.Attributes & System.Reflection.FieldAttributes.Literal) == 0) is not
                { Offset: 0 } header || NativeScalarValueLayout.Width(header.FieldType) is not { } width || memory.WidthBits / 8 > width
            || owner.GetExtraData<AsmResolver.DotNet.TypeDefinition>("AsmResolverType") is not
                { IsSequentialLayout: true } managed || managed.BaseType?.FullName != "System.ValueType"
            || header.GetExtraData<AsmResolver.DotNet.FieldDefinition>("AsmResolverField") is not { } emitted
            || emitted.DeclaringType != managed || managed.Fields.FirstOrDefault(field => !field.IsStatic) != emitted
            || emitted.Signature?.FieldType.FullName != header.FieldType.ToTypeSignature().FullName)
            return null;
        return new FieldReference(header, local, 0);
    }

    private static bool ShouldDeferWideStructChunk(LocalVariable local, MemoryOperand memory, FieldReference resolved,
        List<(LocalVariable Base, long Start, long End)>? deferredSpans, MethodAnalysisContext method)
    {
        if (deferredSpans != null)
        {
            var w = System.Math.Max(1, memory.WidthBits / 8);
            foreach (var (dBase, dStart, dEnd) in deferredSpans)
                if (ReferenceEquals(dBase, local) && memory.Addend >= dStart && memory.Addend + w <= dEnd)
                    return true;
        }
        if (memory.WidthBits != 128) return false;
        var ptrSize = resolved.Field.AppContext.Binary.PointerSizeBytes;
        if (resolved.Field.FieldType.IsValueType && TypeSizes.UnboxedSizeInCaller(resolved.Field.FieldType, ptrSize, method) > 16)
            return true;
        if (resolved.Field.DeclaringType.IsValueType && TypeSizes.UnboxedSizeInCaller(resolved.Field.DeclaringType, ptrSize, method) > 16)
            return true;
        return false;
    }

    // Peels narrow sub-128-bit consumers (64-bit store of low qword, IntegerExtract of byte-aligned slice,
    // FloatExtract of 32-bit lane) off a 128-bit load `Move vec, [srcBase + srcOff]` by inserting exact
    // aliasing-safe narrow loads at `loadIdx`. Handles both pure 128-bit over-reads (e.g. 16B load of 44B
    // RaycastHit sliced into 12B m_Point) and dual-use loads (e.g. 24B Ray copy + in-register 12B m_Origin slice).
    private static bool TryPeelNarrowVectorLoadSlices(Block block, ref int loadIdx, Instruction loadIns,
        LocalVariable vecLocal, LocalVariable srcBase, MemoryOperand srcMem, MethodAnalysisContext method)
    {
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var srcOwner = srcBase.Type is ByRefTypeAnalysisContext br ? br.ElementType : srcBase.Type!;
        var isArrayElem = srcOwner is SzArrayTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } arrElem }
            && TypeSizes.UnboxedSize(arrElem, ptrSize) > 16
            && srcMem.Addend >= 4 * ptrSize;
        var isWideStruct = !isArrayElem && srcMem.Index == null && srcMem.Scale == 0
            && ((srcOwner.IsValueType && !srcOwner.IsEnumType && TypeSizes.UnboxedSize(srcOwner, ptrSize) > 16)
                || (NativeReferenceValueCopies.FindContainingStructField(srcOwner, srcMem.Addend, ptrSize) is { } cf
                    && TypeSizes.UnboxedSize(cf.FieldType, ptrSize) > 16));
        if (!isArrayElem && !isWideStruct) return false;

        // Collect all narrow consumers of `vecLocal` in the same call-free segment after `loadIdx`.
        var narrowConsumers = new List<(Instruction Ins, int Kind, int RelByte, int WidthBits, bool IsFp, bool Signed)>();
        var aliases = new HashSet<LocalVariable> { vecLocal };
        var aliasCopies = new List<Instruction>();
        for (var k = loadIdx + 1; k < block.Instructions.Count; k++)
        {
            var cur = block.Instructions[k];
            if (cur.OpCode == OpCode.Nop) continue;
            if (cur.IsCall || !cur.IsFallThrough || cur.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier or OpCode.NotImplemented)
                break;
            if (ReferenceEquals(cur.Destination, vecLocal))
                break;
            // The byte-shift lifter snapshots the full vector before its
            // narrow consumers. Ordinary MOVs may copy fewer register bits,
            // so only this proven full-vector snapshot is an alias here.
            if (cur is { OpCode: OpCode.Move, Operands: [LocalVariable alias, LocalVariable copied] }
                && alias.Register.Name.StartsWith("TEMP_PSRLDQ_SRC_", System.StringComparison.Ordinal)
                && aliases.Contains(copied))
            {
                aliases.Add(alias);
                aliasCopies.Add(cur);
                continue;
            }

            if (cur is { OpCode: OpCode.Move, Operands: [MemoryOperand { WidthBits: 8 or 16 or 32 or 64 } dstMem, LocalVariable srcV] }
                && aliases.Contains(srcV))
            {
                narrowConsumers.Add((cur, 0, 0, dstMem.WidthBits, dstMem.IsFloatingPoint, false));
            }
            else if (cur is { OpCode: OpCode.Move, Operands: [FieldReference dstFr, LocalVariable srcFv] }
                && aliases.Contains(srcFv))
            {
                var fWidth = dstFr.Field is NativeFieldSpanAnalysisContext ? 8
                    : NativeScalarValueLayout.Width(dstFr.Field.FieldType)
                        ?? (!dstFr.Field.FieldType.IsValueType ? (int?)ptrSize : null);
                if (fWidth is 1 or 2 or 4 or 8)
                {
                    var isFpField = dstFr.Field is NativeFieldSpanAnalysisContext spanF
                        ? spanF.FieldType.FullName == "System.Double"
                        : dstFr.Field.FieldType.FullName is "System.Single" or "System.Double";
                    narrowConsumers.Add((cur, 0, 0, fWidth.Value * 8, isFpField, false));
                }
            }
            else if (cur is { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable, LocalVariable extSrc, Immediate wImm, Immediate offImm, Immediate signImm] }
                && aliases.Contains(extSrc)
                && wImm.Value is 8 or 16 or 32 or 64 && offImm.Value is >= 0 and <= 120 && offImm.Value % 8 == 0
                && offImm.Value + wImm.Value <= 128)
            {
                narrowConsumers.Add((cur, 1, (int)(offImm.Value / 8), (int)wImm.Value, false, signImm.Value != 0));
            }
            else if (cur is { OpCode: OpCode.FloatExtract, Operands: [LocalVariable, LocalVariable fSrc, Immediate fOff] }
                && aliases.Contains(fSrc)
                && fOff.Value is 0 or 4 or 8 or 12)
            {
                narrowConsumers.Add((cur, 2, (int)fOff.Value, 32, true, false));
            }
        }
        if (narrowConsumers.Count == 0) return false;

        // Validate every narrow slice lies within the wide struct / array element bounds.
        long structMaxEnd;
        if (isArrayElem)
        {
            var elemSz = TypeSizes.UnboxedSize(((SzArrayTypeAnalysisContext)srcOwner).ElementType, ptrSize);
            var elemRel = (srcMem.Addend - 4 * ptrSize) % elemSz;
            structMaxEnd = elemSz - elemRel;
        }
        else if (srcOwner.IsValueType && !srcOwner.IsEnumType)
        {
            structMaxEnd = TypeSizes.UnboxedSize(srcOwner, ptrSize) - srcMem.Addend;
        }
        else
        {
            var cf2 = NativeReferenceValueCopies.FindContainingStructField(srcOwner, srcMem.Addend, ptrSize)!;
            structMaxEnd = cf2.Offset + TypeSizes.UnboxedSize(cf2.FieldType, ptrSize) - srcMem.Addend;
        }
        foreach (var nc in narrowConsumers)
            if (nc.RelByte < 0 || nc.RelByte + nc.WidthBits / 8 > structMaxEnd)
                return false;
        if (srcOwner.IsValueType && NativeReferenceValueCopies.ContainsReferences(srcOwner))
            NativeReferenceValueCopies.RequireCompleteLayout(srcOwner);

        // Insert exact narrow snapshot loads AT `loadIdx` (before any intervening stores) and rewrite consumers!
        var inserted = 0;
        var cacheBySlice = new Dictionary<(int RelByte, int WidthBits, bool IsFp, bool Signed), LocalVariable>();
        var referenceSlices = new Dictionary<LocalVariable, TypeAnalysisContext>();
        foreach (var (cIns, kind, relByte, widthBits, isFp, signed) in narrowConsumers)
        {
            var key = (relByte, widthBits, isFp, signed);
            if (!cacheBySlice.TryGetValue(key, out var snap))
            {
                // The snapshot is explicitly assigned here. Its register is
                // available even when this recovery runs after SSA construction.
                snap = new LocalVariable($"vecSlice_{block.ID}_{loadIdx}_{relByte}_{widthBits}",
                    new Register(null, $"TEMP_VEC_SLICE_{block.ID}_{loadIdx}_{relByte}_{widthBits}", 0), null);
                method.Locals.Add(snap);
                var referenceField = widthBits == ptrSize * 8 && !isFp && !signed && !isArrayElem && srcOwner.IsValueType
                    ? FindFieldReference(srcBase, srcMem.Addend + relByte, false) : null;
                var wholeReference = referenceField != null && referenceField.Offset == referenceField.Field.Offset
                    && NativeReferenceValueCopies.IsReference(referenceField.Field.FieldType);
                var sliceMem = new MemoryOperand(srcBase, srcMem.Index, srcMem.Addend + relByte, srcMem.Scale)
                {
                    IsLocalStorage = false,
                    WidthBits = widthBits,
                    IsFloatingPoint = isFp,
                    SignExtend = signed,
                    ClearUpper32 = !isFp && !signed && widthBits == 32,
                };
                if (wholeReference)
                {
                    NativeReferenceValueCopies.RequireCompleteLayout(srcOwner);
                    snap.Type = referenceField!.Field.FieldType;
                    referenceSlices.Add(snap, snap.Type);
                }
                block.Instructions.Insert(loadIdx + inserted, new Instruction(loadIns.Index, OpCode.Move, snap,
                    wholeReference ? referenceField! : sliceMem));
                inserted++;
                cacheBySlice[key] = snap;
            }
            if (kind == 0)
            {
                cIns.SetOperand(1, snap);
            }
            else if (kind == 1)
            {
                if (referenceSlices.TryGetValue(snap, out var referenceType))
                {
                    cIns.OpCode = OpCode.Move;
                    cIns.SetOperands(cIns.Operands[0], snap);
                    if (cIns.Destination is LocalVariable destination) destination.Type = referenceType;
                }
                else
                {
                    cIns.SetOperand(1, snap);
                    cIns.SetOperand(3, new Immediate(0));
                }
            }
            else if (kind == 2)
            {
                cIns.OpCode = OpCode.Move;
                cIns.SetOperands(cIns.Operands[0], snap);
            }
        }
        loadIdx += inserted;

        // If `vecLocal` has zero remaining uses across the entire CFG, drop the 128-bit over-read.
        var cfg = method.ControlFlowGraph!;
        foreach (var copy in aliasCopies.AsEnumerable().Reverse())
            if (copy.Destination is LocalVariable alias
                && !cfg.Instructions.Any(other => !ReferenceEquals(other, copy) && DeadCodeEliminator.UsedLocals(other).Contains(alias)))
            {
                copy.OpCode = OpCode.Nop;
                copy.SetOperands();
            }
        if (!cfg.Instructions.Any(other => !ReferenceEquals(other, loadIns) && DeadCodeEliminator.UsedLocals(other).Contains(vecLocal)))
        {
            loadIns.OpCode = OpCode.Nop;
            loadIns.SetOperands();
        }
        return true;
    }

    private sealed record ConstantLeafField(FieldAnalysisContext RootField, int ByteOffsetInRoot, long AbsoluteOffset,
        int WidthBytes, TypeAnalysisContext LeafType);

    // Splits a coalesced 128-bit non-constant transfer between two contiguous, gap-free, reference-free
    // scalar leaf field spans (e.g., `movups xmm0, [serializableColor+10h]` reading R/G/B/A followed by
    // `movups [minMaxGradient+28h], xmm0` writing Color.r/g/b/a) into aliasing-safe field-by-field managed moves.
    private static bool TrySplitCoalescedWideFieldSpanTransfer(Block block, ref int storeIdx, Instruction storeIns,
        LocalVariable dstBase, long dstAddend, LocalVariable vecReg,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (dstBase.Type == null) return false;
        if (!definitions.TryGetValue(vecReg, out var loadIns)) return false;
        if (loadIns is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable srcBase, Index: null, Scale: 0, IsLocalStorage: false, WidthBits: 128, RequiredAlignment: 0 } srcMem] })
            return false;
        if (srcBase.Type == null) return false;

        var loadIdx = block.Instructions.IndexOf(loadIns);
        if (loadIdx < 0 || loadIdx >= storeIdx) return false;

        // Require `vecReg` to be consumed ONLY by this store (or transitively dead local stores,
        // Phi merges feeding only dead/clobbered speculative uses, and speculative unused call arguments).
        var cfg = method.ControlFlowGraph!;
        var deadUses = new List<Instruction>();
        var speculativeCallArgs = new List<(Instruction Call, int OpIdx)>();
        var isWin64VolXmm = method.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
            && vecReg.Register.Name is "xmm0" or "xmm1" or "xmm2" or "xmm3" or "xmm4" or "xmm5";

        var work = new Queue<LocalVariable>();
        var visitedLocals = new HashSet<LocalVariable> { vecReg };
        work.Enqueue(vecReg);
        while (work.Count > 0)
        {
            var cur = work.Dequeue();
            var isRoot = ReferenceEquals(cur, vecReg);
            foreach (var ins in cfg.Instructions)
            {
                if (ReferenceEquals(ins, storeIns) || ReferenceEquals(ins, loadIns)) continue;
                if (!DeadCodeEliminator.UsedLocals(ins).Contains(cur)) continue;
                // Dead Move `deadLocal = cur`: trace deadLocal transitively.
                if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable deadLocal, var uSrc] } && ReferenceEquals(uSrc, cur))
                {
                    if (isRoot) deadUses.Add(ins);
                    if (visitedLocals.Add(deadLocal)) work.Enqueue(deadLocal);
                    continue;
                }
                // SSA Phi merging `cur`: allowed if `phiDst` has ONLY dead/speculative clobbered uses;
                // record direct `(ins, opIdx)` on root `vecReg` so we can substitute VectorZeroLiteral.
                if (ins.OpCode == OpCode.Phi && ins.Destination is LocalVariable phiDst)
                {
                    if (isRoot)
                    {
                        for (var opI = 1; opI < ins.Operands.Count; opI++)
                            if (ReferenceEquals(ins.Operands[opI], cur))
                                speculativeCallArgs.Add((ins, opI));
                    }
                    if (visitedLocals.Add(phiDst)) work.Enqueue(phiDst);
                    continue;
                }
                // Speculative extra Win64 XMM argument slots on a resolved Call beyond formal parameter count.
                if (ins.IsCall && ins.Operands.Count > 0 && ins.Operands[0] is MethodAnalysisContext callee)
                {
                    var argStart = ins.OpCode == OpCode.Call ? 2 : 1;
                    var expectedCount = (callee.IsStatic ? 0 : 1) + callee.Parameters.Count;
                    var allSpeculative = true;
                    var indices = new List<int>();
                    for (var opI = 0; opI < ins.Operands.Count; opI++)
                    {
                        if (!ReferenceEquals(ins.Operands[opI], cur))
                        {
                            if (KeyFunctionRecovery.ReadLocals(ins.Operands[opI]).Contains(cur)) { allSpeculative = false; break; }
                            continue;
                        }
                        if (opI < argStart + expectedCount) { allSpeculative = false; break; }
                        indices.Add(opI);
                    }
                    if (allSpeculative && indices.Count > 0)
                    {
                        if (isRoot) foreach (var idx in indices) speculativeCallArgs.Add((ins, idx));
                        continue;
                    }
                }
                // Win64 volatile XMM register reaching an unresolved Call / IndirectCall after an intervening call (ABI-clobbered).
                if (isWin64VolXmm && NativeReferenceValueCopies.IsSpeculativeClobberedCallUse(cfg, block, loadIns, ins, cur, out var clobIdxs, method.AppContext))
                {
                    if (isRoot) foreach (var idx in clobIdxs) speculativeCallArgs.Add((ins, idx));
                    continue;
                }
                return false;
            }
        }

        for (var k = loadIdx + 1; k < storeIdx; k++)
        {
            var mid = block.Instructions[k];
            if (mid.IsCall || mid.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                return false;
        }

        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        // If BOTH source and destination are already complete 16-byte value-type aggregates
        // (either whole ByRef/Pointer to a 16B struct at offset 0, or a 16B struct field at its exact offset),
        // leave them for NativeAggregateFieldAnalysisContext so full emitted layout proofs still run.
        if (IsWhole16ByteAggregateAccess(srcBase, srcMem.Addend, ptrSize)
            && IsWhole16ByteAggregateAccess(dstBase, dstAddend, ptrSize))
            return false;

        if (!TryCollectContiguousScalarLeaves(srcBase.Type, srcMem.Addend, 16, ptrSize, out var srcLeaves)) return false;
        if (!TryCollectContiguousScalarLeaves(dstBase.Type, dstAddend, 16, ptrSize, out var dstLeaves)) return false;

        // Require matching relative offsets, widths, and field types (skipping unoccupied alignment padding).
        if (srcLeaves.Count != dstLeaves.Count || srcLeaves.Count < 1) return false;
        if (srcLeaves.Count == 1 && srcLeaves[0].WidthBytes >= 16) return false;
        for (var i = 0; i < srcLeaves.Count; i++)
        {
            var sRel = srcLeaves[i].AbsoluteOffset - srcMem.Addend;
            var dRel = dstLeaves[i].AbsoluteOffset - dstAddend;
            if (sRel != dRel || srcLeaves[i].WidthBytes != dstLeaves[i].WidthBytes
                || srcLeaves[i].LeafType.FullName != dstLeaves[i].LeafType.FullName)
                return false;
            if ((dstLeaves[i].RootField.Attributes & FieldAttributes.InitOnly) != 0
                && !((method.Name is ".ctor" or ".cctor") && ReferenceEquals(method.DeclaringType, dstLeaves[i].RootField.DeclaringType)))
                return false;
        }

        // Snapshot all source leaves at loadIdx into fresh locals (aliasing-safe), then store into destination leaves at storeIdx!
        var temps = new List<LocalVariable>(srcLeaves.Count);
        var loadInsns = new List<Instruction>(srcLeaves.Count);
        var storeInsns = new List<Instruction>(dstLeaves.Count);

        for (var i = 0; i < srcLeaves.Count; i++)
        {
            var sl = srcLeaves[i];
            var dl = dstLeaves[i];
            var tmp = new LocalVariable($"wideSpanTmp_{loadIns.Index}_{i}",
                new Register(null, $"WIDE_SPAN_TMP_{block.ID}_{loadIns.Index}_{i}"), sl.LeafType);
            method.Locals.Add(tmp);
            temps.Add(tmp);

            var srcFieldRef = BuildLeafFieldReference(srcBase, sl);
            var dstFieldRef = BuildLeafFieldReference(dstBase, dl);
            loadInsns.Add(new Instruction(loadIns.Index, OpCode.Move, tmp, srcFieldRef));
            storeInsns.Add(new Instruction(storeIns.Index, OpCode.Move, dstFieldRef, tmp));
        }

        foreach (var (specCall, opIdx) in speculativeCallArgs) specCall.SetOperand(opIdx, new VectorZeroLiteral());
        foreach (var dead in deadUses) { dead.OpCode = OpCode.Nop; dead.SetOperands(); }
        loadIns.OpCode = OpCode.Nop; loadIns.SetOperands();
        storeIns.OpCode = OpCode.Nop; storeIns.SetOperands();

        block.Instructions.InsertRange(loadIdx + 1, loadInsns);
        storeIdx += loadInsns.Count;
        block.Instructions.InsertRange(storeIdx + 1, storeInsns);
        storeIdx += storeInsns.Count;
        return true;

        static FieldReference BuildLeafFieldReference(LocalVariable owner, ConstantLeafField leaf)
        {
            if (leaf.ByteOffsetInRoot == 0 && ReferenceEquals(leaf.RootField.FieldType, leaf.LeafType))
                return new FieldReference(leaf.RootField, owner, (int)leaf.AbsoluteOffset);
            var mem = new MemoryOperand
            {
                WidthBits = leaf.WidthBytes * 8,
                IsFloatingPoint = leaf.LeafType.FullName is "System.Single" or "System.Double",
                SignExtend = leaf.LeafType.FullName is "System.SByte" or "System.Int16" or "System.Int32",
            };
            var slice = NativeScalarFieldAccessAnalysisContext.CreateSlice(leaf.RootField, mem, leaf.ByteOffsetInRoot);
            return new FieldReference(slice, owner, (int)leaf.AbsoluteOffset);
        }
    }

    private static bool IsWhole16ByteAggregateAccess(LocalVariable baseLocal, long addend, int ptrSize)
    {
        if (baseLocal.Type == null) return false;
        var raw = baseLocal.Type is ByRefTypeAnalysisContext br ? br.ElementType
            : baseLocal.Type is PointerTypeAnalysisContext ptr ? ptr.ElementType
            : baseLocal.Type;
        if (addend == 0 && raw.IsValueType && TypeSizes.UnboxedSize(raw, ptrSize) == 16)
            return true;
        if (FindFieldReference(baseLocal, addend, allowInterior: false) is { } f
            && f.Offset == f.Field.Offset && f.Field.FieldType.IsValueType
            && TypeSizes.UnboxedSize(f.Field.FieldType, ptrSize) == 16)
            return true;
        return false;
    }

    private static bool TryCollectContiguousScalarLeaves(TypeAnalysisContext rawOwner, long start, int widthBytes, int ptrSize,
        out List<ConstantLeafField> leaves)
    {
        leaves = [];
        var staticOwner = (rawOwner as StaticFieldStorageTypeAnalysisContext)?.OwnerType;
        var owner = staticOwner ?? rawOwner;
        if (owner is ByRefTypeAnalysisContext byRef)
        {
            if (!byRef.ElementType.IsValueType) return false;
            owner = byRef.ElementType;
        }
        if (owner is GenericInstanceTypeAnalysisContext or ReferencedTypeAnalysisContext || owner.GenericParameters.Count != 0)
            return false;

        var end = start + widthBytes;
        for (var cur = owner; cur != null; cur = cur.BaseType)
        {
            foreach (var field in cur.Fields)
            {
                if (field.IsStatic != (staticOwner != null) || (field.Attributes & FieldAttributes.Literal) != 0 || field.Offset < 0)
                    continue;
                var fSize = NativeFieldSpanAnalysisContext.Width(field.FieldType)
                    ?? (field.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(field.FieldType, ptrSize) : ptrSize);
                if (fSize is null or <= 0)
                {
                    if (field.Offset >= start && field.Offset < end) return false;
                    continue;
                }
                if (field.Offset >= end || field.Offset + fSize.Value <= start) continue;
                if (!CollectConstantLeaves(field, field.FieldType, 0, field.Offset, start, end, ptrSize, leaves))
                    return false;
            }
            if (staticOwner != null) break;
        }

        if (leaves.Count < 1) return false;
        leaves.Sort((a, b) => a.AbsoluteOffset.CompareTo(b.AbsoluteOffset));
        long cursor = start;
        foreach (var leaf in leaves)
        {
            // Allow unoccupied alignment-padding gaps (leaf.AbsoluteOffset > cursor) since every field
            // overlapping [start .. end) was collected; reject any overlapping or out-of-range fields.
            if (leaf.AbsoluteOffset < cursor || leaf.AbsoluteOffset + leaf.WidthBytes > end) return false;
            var isScalar = leaf.LeafType.IsValueType && NativeScalarValueLayout.Width(leaf.LeafType) == leaf.WidthBytes;
            var isRef = !leaf.LeafType.IsValueType && leaf.WidthBytes == ptrSize && NativeReferenceValueCopies.IsReference(leaf.LeafType);
            if (!isScalar && !isRef) return false;
            cursor = leaf.AbsoluteOffset + leaf.WidthBytes;
        }
        return cursor <= end;
    }

    private static bool IsManagedWholeValueLocal(LocalVariable local) =>
        local.Type is { IsValueType: true, IsEnumType: false } t
        && (local.Register.IsNativeValueStorage || local.Register.Name.StartsWith("native_stack_wide_", System.StringComparison.Ordinal))
        && (t is GenericInstanceTypeAnalysisContext || NativeStackValueArguments.HasNestedAutoOrGenericLayout(t))
        && NativeStackValueArguments.IsManagedWholeValueLayout(t);

    private static bool TryDropPurePaddingZeroStore(Instruction instruction, LocalVariable local, MemoryOperand mem,
        IOperand rawSrc, Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (local.Type == null) return false;
        if (!TryResolveConstantBits(rawSrc, mem.WidthBits, definitions, out var low, out var high) || low != 0 || high != 0)
            return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var ownerSize = TypeSizes.UnboxedSize(local.Type, ptrSize);
        var widthBytes = mem.WidthBits / 8;
        if (ownerSize <= 0 || mem.Addend < 0 || mem.Addend + widthBytes > ownerSize) return false;

        var start = mem.Addend;
        var end = start + widthBytes;
        if (local.Type is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)
                || !GenericInstanceFieldLayout.TryCollectFieldsInRange(git, start, end, out var overlapping))
                return false;
            if (overlapping.Count != 0) return false;
        }
        else
        {
            foreach (var f in local.Type.Fields)
            {
                if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0 || f.Offset < 0) continue;
                var fSz = NativeFieldSpanAnalysisContext.Width(f.FieldType)
                    ?? (f.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(f.FieldType, ptrSize) : ptrSize);
                if (fSz is null or <= 0) return false;
                if (f.Offset < end && f.Offset + fSz.Value > start) return false;
            }
        }

        instruction.OpCode = OpCode.Nop;
        instruction.SetOperands();
        return true;
    }

    private static bool TryRecoverInlinedStringAsSpan(Block block, int startIdx, LocalVariable spanLocal,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        // Recognize inlined `System.MemoryExtensions.AsSpan(string)`:
        //   Move [spanLocal + 0] (64b), &str._firstChar
        //   Move [spanLocal + 8] (32b), str._stringLength  (in either order, within one call-free segment)
        Instruction? ptrStore = null;
        Instruction? lenStore = null;
        Instruction? padStore = null;
        LocalVariable? strFromPtr = null;
        LocalVariable? strFromLen = null;

        for (var i = startIdx; i < block.Instructions.Count; i++)
        {
            var ins = block.Instructions[i];
            if (ins.IsCall || !ins.IsFallThrough || ins.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier) break;
            if (ins is { OpCode: OpCode.Move, Operands: [var dstOp, var src] }
                && TryGetSpanStoreSlot(dstOp, spanLocal, out var slotAddend, out var slotWidth))
            {
                if (slotAddend == 0 && slotWidth == 64 && ptrStore == null
                    && TryMatchStringFirstCharAddress(src, definitions, out var s1))
                {
                    ptrStore = ins;
                    strFromPtr = s1;
                }
                else if (slotAddend == 8 && slotWidth == 32 && lenStore == null
                    && TryMatchStringLength(src, definitions, out var s2))
                {
                    lenStore = ins;
                    strFromLen = s2;
                }
                else if (slotAddend == 12 && slotWidth == 32
                    && TryResolveConstantBits(src, 32, definitions, out var padLo, out _) && padLo == 0)
                {
                    padStore = ins;
                    continue;
                }
                else break;

                if (ptrStore != null && lenStore != null) break;
            }
            else if (DeadCodeEliminator.UsedLocals(ins).Contains(spanLocal) || ReferenceEquals(ins.Destination, spanLocal))
            {
                break;
            }
        }

        if (ptrStore == null || lenStore == null || strFromPtr == null || strFromLen == null
            || !ReferenceEquals(strFromPtr, strFromLen))
            return false;

        var memExtType = method.AppContext.LibCpp2IlContext.ReflectionCache.GetType("MemoryExtensions", "System");
        var memExtCtx = memExtType != null ? method.AppContext.ResolveContextForType(memExtType) : null;
        var asSpan = memExtCtx?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "AsSpan"
            && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.String"
            && m.ReturnType.FullName == "System.ReadOnlySpan`1<System.Char>");
        if (asSpan == null) return false;

        ptrStore.OpCode = OpCode.Nop;
        ptrStore.SetOperands();
        if (padStore != null)
        {
            padStore.OpCode = OpCode.Nop;
            padStore.SetOperands();
        }
        if (method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(asSpan) == true)
        {
            lenStore.OpCode = OpCode.CallVoid;
            lenStore.SetOperands(asSpan, strFromPtr, new AddressOf(spanLocal));
            lenStore.HasNativeReturnBuffer = true;
        }
        else
        {
            lenStore.OpCode = OpCode.Call;
            lenStore.SetOperands(asSpan, spanLocal, strFromPtr);
            lenStore.HasNativeReturnBuffer = false;
        }
        lenStore.NativeArgumentRegisters = null;
        lenStore.NativeStackArgumentOffsets = null;
        return true;

        static bool TryGetSpanStoreSlot(IOperand dstOp, LocalVariable spanLocal, out long addend, out int widthBits)
        {
            addend = 0;
            widthBits = 0;
            if (dstOp is MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0 } m
                && m.IsLocalStorage == spanLocal.Register.IsNativeValueStorage
                && ReferenceEquals(b, spanLocal))
            {
                addend = m.Addend;
                widthBits = m.WidthBits;
                return true;
            }
            if (dstOp is FieldReference { Local: { } fb } fRef && ReferenceEquals(fb, spanLocal))
            {
                addend = fRef.Offset;
                widthBits = fRef.Offset == 0 ? 64 : fRef.Offset == 8 ? 32 : 0;
                return widthBits != 0;
            }
            return false;
        }

        static bool TryMatchStringFirstCharAddress(IOperand op, Dictionary<LocalVariable, Instruction> defs, out LocalVariable strLocal)
        {
            strLocal = null!;
            var cur = op;
            var seen = new HashSet<LocalVariable>();
            while (cur is LocalVariable lv && seen.Add(lv) && defs.TryGetValue(lv, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var inner] })
                cur = inner;
            if (cur is AddressOf { Target: FieldReference { Local: { } owner, Field: { Name: "_firstChar" or "m_firstChar", DeclaringType.FullName: "System.String" } } })
            {
                strLocal = owner;
                return true;
            }
            return false;
        }

        static bool TryMatchStringLength(IOperand op, Dictionary<LocalVariable, Instruction> defs, out LocalVariable strLocal)
        {
            strLocal = null!;
            var cur = op;
            var seen = new HashSet<LocalVariable>();
            while (cur is LocalVariable lv && seen.Add(lv) && defs.TryGetValue(lv, out var def))
            {
                if (def is { OpCode: OpCode.Move, Operands: [_, var inner] }) { cur = inner; continue; }
                if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, var eSrc, Immediate { Value: 32 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] })
                { cur = eSrc; continue; }
                if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var iSrc, Immediate { Value: 32 }, Immediate { Value: 0 }] })
                { cur = iSrc; continue; }
                break;
            }
            if (cur is FieldReference { Local: { } owner, Field: { Name: "_stringLength" or "m_stringLength", DeclaringType.FullName: "System.String" } })
            {
                strLocal = owner;
                return true;
            }
            if (cur is MemoryOperand { Base: LocalVariable memOwner, Index: null, Scale: 0, WidthBits: 32 } mem
                && FindFieldReference(memOwner, mem.Addend, allowInterior: false) is { Field: { Name: "_stringLength" or "m_stringLength", DeclaringType.FullName: "System.String" } })
            {
                strLocal = memOwner;
                return true;
            }
            return false;
        }
    }

    private static bool TrySplitScalarStackPackIntoManagedFields(Block block, ref int storeIdx, Instruction storeIns,
        LocalVariable dstLocal, MemoryOperand dstMem, LocalVariable packedSrc,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (dstLocal.Type == null || !definitions.TryGetValue(packedSrc, out var loadIns)) return false;
        if (loadIns is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { IsLocalStorage: true, Base: LocalVariable scalarLocal, Index: null, Scale: 0, WidthBits: 64 } scalarMem] })
            return false;
        if (!scalarLocal.Register.Name.StartsWith("native_scalar_stack_", System.StringComparison.Ordinal)) return false;

        var loadIdx = block.Instructions.IndexOf(loadIns);
        if (loadIdx < 0 || loadIdx >= storeIdx) return false;
        for (var k = loadIdx + 1; k < storeIdx; k++)
        {
            var mid = block.Instructions[k];
            if (mid.IsCall || mid.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                return false;
        }
        var cfg = method.ControlFlowGraph!;
        var hasOtherPackedUses = cfg.Instructions.Any(other => !ReferenceEquals(other, storeIns) && !ReferenceEquals(other, loadIns)
            && DeadCodeEliminator.UsedLocals(other).Contains(packedSrc));

        // Collect non-overlapping scalar writes covering [scalarMem.Addend .. scalarMem.Addend + 8),
        // scanning backward through `block` and across a bounded unique-predecessor chain (e.g. across
        // a null-check split scheduled between the scalar writes and the 64-bit `movsd` load).
        var srcStart = scalarMem.Addend;
        var srcEnd = srcStart + 8;
        var covered = new bool[8];
        var scalarWrites = new List<(Instruction Ins, long RelOff, int WidthBytes, IOperand Value)>();
        var scanBlock = block;
        var scanStartIdx = loadIdx - 1;
        var visitedScan = new HashSet<Block> { block };
        var stopScan = false;
        for (var hops = 0; hops < 4 && !stopScan && !covered.All(x => x); hops++)
        {
            for (var k = scanStartIdx; k >= 0; k--)
            {
                var prev = scanBlock.Instructions[k];
                if (prev.IsCall || prev.OpCode is OpCode.IndirectCall) { stopScan = true; break; }
                if (prev is { OpCode: OpCode.Move, Operands: [MemoryOperand { IsLocalStorage: true, Base: LocalVariable wb, Index: null, Scale: 0 } wm, var wv] }
                    && ReferenceEquals(wb, scalarLocal) && wm.Addend >= srcStart && wm.Addend < srcEnd)
                {
                    var w = wm.WidthBits / 8;
                    var rel = wm.Addend - srcStart;
                    if (wm.WidthBits is not (8 or 16 or 32) || rel + w > 8) { stopScan = true; break; }
                    var already = false;
                    for (var b = (int)rel; b < rel + w; b++) if (covered[b]) { already = true; break; }
                    if (already) continue;
                    for (var b = (int)rel; b < rel + w; b++) covered[b] = true;
                    scalarWrites.Add((prev, rel, w, wv));
                    if (covered.All(x => x)) break;
                }
                else if (prev.Operands.Any(o => o is MemoryOperand { IsLocalStorage: true, Base: LocalVariable ob } om
                    && ReferenceEquals(ob, scalarLocal) && om.Addend < srcEnd && om.Addend + System.Math.Max(1, om.WidthBits / 8) > srcStart))
                {
                    stopScan = true;
                    break;
                }
            }
            if (stopScan || covered.All(x => x)) break;
            if (scanBlock.Predecessors is not [var solePred] || !visitedScan.Add(solePred)) break;
            scanBlock = solePred;
            scanStartIdx = scanBlock.Instructions.Count - 1;
        }
        if (scalarWrites.Count < 2 || !covered.All(x => x)) return false;

        // Match each scalar write 1-to-1 to an exact managed scalar field of dstLocal.Type.
        scalarWrites.Sort((a, b) => a.RelOff.CompareTo(b.RelOff));
        var fieldStores = new List<Instruction>(scalarWrites.Count);
        foreach (var sw in scalarWrites)
        {
            var targetOff = dstMem.Addend + sw.RelOff;
            var fieldRef = FindFieldReference(dstLocal, targetOff, allowInterior: false);
            if (fieldRef == null || fieldRef.Offset != fieldRef.Field.Offset
                || NativeScalarValueLayout.Width(fieldRef.Field.FieldType) != sw.WidthBytes)
                return false;
            fieldStores.Add(new Instruction(storeIns.Index, OpCode.Move, fieldRef, sw.Value));
        }

        // Only delete `loadIns` / `scalarWrites` when `packedSrc` has no other uses (e.g. a dummy ABI slot
        // on a not-yet-trimmed call still holds `packedSrc` until CallArgumentTrimmer runs).
        if (!hasOtherPackedUses)
        {
            var hasOtherScalarReads = cfg.Instructions.Any(other => !ReferenceEquals(other, loadIns)
                && !scalarWrites.Any(w => ReferenceEquals(w.Ins, other))
                && DeadCodeEliminator.UsedLocals(other).Contains(scalarLocal));
            loadIns.OpCode = OpCode.Nop;
            loadIns.SetOperands();
            if (!hasOtherScalarReads)
            {
                foreach (var sw in scalarWrites)
                {
                    sw.Ins.OpCode = OpCode.Nop;
                    sw.Ins.SetOperands();
                }
            }
        }
        storeIns.OpCode = OpCode.Nop;
        storeIns.SetOperands();
        block.Instructions.InsertRange(storeIdx + 1, fieldStores);
        storeIdx += fieldStores.Count;
        return true;
    }

    // Unpacks a 64-bit or 128-bit store `Move [dstLocal+dstOff], packReg` whose source `packReg` was loaded
    // from an untyped private stack pack (`native_stack_wide_*` / `native_scalar_stack_*`, `srcLocal.Type == null`)
    // built from narrower non-overlapping constituent stores (e.g. MSVC assembling a 24B `FilteringSettings` field
    // via a 16B stack temp + 8B stack temp). Replaces the wide store with the constituent narrower stores onto
    // `dstLocal` so existing field/constant-split passes resolve each member cleanly.
    private static bool TryUnpackUntypedStackPackStore(Block block, ref int storeIdx, Instruction storeIns,
        LocalVariable dstLocal, MemoryOperand dstMem, LocalVariable packedSrc,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (dstLocal.Type == null || !definitions.TryGetValue(packedSrc, out var loadIns)) return false;
        var widthBits = dstMem.WidthBits;
        var widthBytes = widthBits / 8;
        if (widthBits is not (64 or 128)) return false;
        if (loadIns is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable srcLocal, Index: null, Scale: 0 } srcMem] }
            || srcMem.WidthBits != widthBits || !srcLocal.Register.IsStorage || srcLocal.Type != null)
            return false;
        if (!srcLocal.Register.Name.StartsWith("native_stack_wide_", System.StringComparison.Ordinal)
            && !srcLocal.Register.Name.StartsWith("native_scalar_stack_", System.StringComparison.Ordinal))
            return false;

        // Avoid unpacking a single whole 16-byte aggregate store when the destination itself is a single 16B struct.
        if (widthBytes == 16 && dstMem.Addend == 0)
        {
            var dstElem = dstLocal.Type is ByRefTypeAnalysisContext br ? br.ElementType : dstLocal.Type;
            if (dstElem.IsValueType && TypeSizes.UnboxedSize(dstElem, method.AppContext.Binary.PointerSizeBytes) == 16)
                return false;
        }

        var loadIdx = block.Instructions.IndexOf(loadIns);
        if (loadIdx < 0 || loadIdx >= storeIdx) return false;
        for (var k = loadIdx + 1; k < storeIdx; k++)
        {
            var mid = block.Instructions[k];
            if (mid.IsCall || mid.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                return false;
            if (mid.Destination is MemoryOperand { Base: LocalVariable mb } && ReferenceEquals(mb, dstLocal))
                return false;
        }

        var srcStart = srcMem.Addend;
        var srcEnd = srcStart + widthBytes;
        var covered = new bool[widthBytes];
        var subWrites = new List<(Instruction Ins, long RelOff, int WidthBytes, int WidthBits, bool IsFp, IOperand Value)>();
        for (var k = loadIdx - 1; k >= 0; k--)
        {
            var prev = block.Instructions[k];
            if (prev.IsCall || prev.OpCode is OpCode.IndirectCall) break;
            if (prev is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable wb, Index: null, Scale: 0 } wm, var wv] }
                && ReferenceEquals(wb, srcLocal) && wm.Addend >= srcStart && wm.Addend < srcEnd)
            {
                var w = wm.WidthBits / 8;
                var rel = wm.Addend - srcStart;
                if (wm.WidthBits is not (8 or 16 or 32 or 64) || w >= widthBytes || rel + w > widthBytes) return false;
                var already = false;
                for (var b = (int)rel; b < rel + w; b++) if (covered[b]) { already = true; break; }
                if (already) continue;
                for (var b = (int)rel; b < rel + w; b++) covered[b] = true;
                subWrites.Add((prev, rel, w, wm.WidthBits, wm.IsFloatingPoint, wv));
                if (covered.All(x => x)) break;
            }
            else if (prev.Operands.Any(o => o is MemoryOperand { Base: LocalVariable ob } om
                && ReferenceEquals(ob, srcLocal) && om.Addend < srcEnd && om.Addend + System.Math.Max(1, om.WidthBits / 8) > srcStart))
            {
                return false;
            }
        }
        if (subWrites.Count < 2 || !covered.All(x => x)) return false;

        // Verify that every sub-write maps cleanly onto non-reference managed field boundaries (or reference field with ref/null value)
        // on `dstLocal.Type` so we never split a field or forge reference bits.
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var staticOwner = (dstLocal.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;
        var dstOwner = staticOwner ?? (dstLocal.Type is ByRefTypeAnalysisContext brDst ? brDst.ElementType : dstLocal.Type);
        if (staticOwner != null || dstOwner is GenericInstanceTypeAnalysisContext or ReferencedTypeAnalysisContext or PointerTypeAnalysisContext)
            return false;

        subWrites.Sort((a, b) => a.RelOff.CompareTo(b.RelOff));
        foreach (var sw in subWrites)
        {
            var absStart = dstMem.Addend + sw.RelOff;
            var absEnd = absStart + sw.WidthBytes;
            var matched = false;
            foreach (var root in WalkTypeHierarchyFields(dstOwner))
            {
                if (root.IsStatic || (root.Attributes & FieldAttributes.Literal) != 0 || root.Offset < 0) continue;
                var rSz = NativeFieldSpanAnalysisContext.Width(root.FieldType)
                    ?? (root.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(root.FieldType, ptrSize) : ptrSize);
                if (rSz is null or <= 0) continue;
                if (absStart >= root.Offset && absEnd <= root.Offset + rSz.Value)
                {
                    if ((root.Attributes & FieldAttributes.InitOnly) != 0
                        && !((method.Name is ".ctor" or ".cctor") && method.DeclaringType != null
                            && NativeMethodInfoDispatchRecovery.SameType(method.DeclaringType, root.DeclaringType)))
                        return false;
                    var leaves = new List<ConstantLeafField>();
                    if (!CollectConstantLeaves(root, root.FieldType, 0, root.Offset, absStart, absEnd, ptrSize, leaves, allowReferences: false))
                        return false;
                    if (leaves.Count == 0) return false;
                    leaves.Sort((a, b) => a.AbsoluteOffset.CompareTo(b.AbsoluteOffset));
                    if (leaves[0].AbsoluteOffset != absStart || leaves[^1].AbsoluteOffset + leaves[^1].WidthBytes != absEnd)
                        return false;
                    matched = true;
                    break;
                }
            }
            if (!matched) return false;
        }

        var cfg = method.ControlFlowGraph!;
        var hasOtherPackedUses = cfg.Instructions.Any(other => !ReferenceEquals(other, storeIns) && !ReferenceEquals(other, loadIns)
            && DeadCodeEliminator.UsedLocals(other).Contains(packedSrc));
        if (!hasOtherPackedUses)
        {
            var hasOtherSrcReads = cfg.Instructions.Any(other => !ReferenceEquals(other, loadIns)
                && !subWrites.Any(w => ReferenceEquals(w.Ins, other))
                && DeadCodeEliminator.UsedLocals(other).Contains(srcLocal));
            loadIns.OpCode = OpCode.Nop;
            loadIns.SetOperands();
            if (!hasOtherSrcReads)
            {
                foreach (var sw in subWrites)
                {
                    sw.Ins.OpCode = OpCode.Nop;
                    sw.Ins.SetOperands();
                }
            }
        }

        var unpacked = new List<Instruction>(subWrites.Count);
        foreach (var sw in subWrites)
        {
            var subMem = new MemoryOperand(dstLocal, addend: dstMem.Addend + sw.RelOff)
            {
                WidthBits = sw.WidthBits,
                IsFloatingPoint = sw.IsFp,
                IsLocalStorage = dstMem.IsLocalStorage,
            };
            unpacked.Add(new Instruction(storeIns.Index, OpCode.Move, subMem, sw.Value));
        }
        storeIns.OpCode = OpCode.Nop;
        storeIns.SetOperands();
        block.Instructions.InsertRange(storeIdx + 1, unpacked);
        // Leave storeIdx pointing at the Nop so the loop immediately visits every unpacked sub-store in Pass 1!
        return true;
    }

    private static IEnumerable<FieldAnalysisContext> WalkTypeHierarchyFields(TypeAnalysisContext type)
    {
        for (var cur = type; cur != null; cur = cur.BaseType)
        {
            foreach (var f in cur.Fields)
                yield return f;
        }
    }

    // Narrows a 64-bit store covering a 4-byte scalar struct field + 4 bytes of trailing struct
    // alignment padding (e.g. `movsd xmm0, [enum1+0x20]; movsd [enum2+0x20], xmm0` copying
    // 4-byte `Dictionary.Enumerator._getEnumeratorRetType` + 4B padding) to exact 32-bit accesses.
    private static bool TryNarrowTrailingPadding64BitStore(Block block, Instruction instruction, LocalVariable storeBase,
        MemoryOperand storeMem, IOperand rawSource, Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (storeBase.Type == null || storeMem.WidthBits != 64) return false;
        var owner = storeBase.Type is ByRefTypeAnalysisContext br ? br.ElementType : storeBase.Type;
        if (!owner.IsValueType || owner.IsEnumType) return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var ownerSize = TypeSizes.UnboxedSize(owner, ptrSize);
        if (ownerSize <= 0 || storeMem.Addend < 0 || storeMem.Addend + 8 > ownerSize) return false;

        var start = storeMem.Addend;
        var end = start + 8;
        var fieldRef = FindFieldReference(storeBase, start, allowInterior: false);
        if (fieldRef == null || fieldRef.Offset != fieldRef.Field.Offset) return false;
        if (NativeScalarValueLayout.Width(fieldRef.Field.FieldType) != 4) return false;

        var checkStart = start + 4;
        if (owner is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)
                || !GenericInstanceFieldLayout.TryCollectFieldsInRange(git, checkStart, end, out var trailing)
                || trailing.Count != 0)
                return false;
        }
        else
        {
            foreach (var f in owner.Fields)
            {
                if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0 || f.Offset < 0) continue;
                var fSz = NativeFieldSpanAnalysisContext.Width(f.FieldType)
                    ?? (f.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(f.FieldType, ptrSize) : ptrSize);
                if (fSz is null or <= 0) return false;
                if (f.Offset < end && f.Offset + fSz.Value > checkStart) return false;
            }
        }

        // Case 1: single-use 64-bit load in the same block -> narrow both load and store to 32-bit.
        if (rawSource is LocalVariable srcLocal && definitions.TryGetValue(srcLocal, out var srcDef)
            && srcDef is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { WidthBits: 64, Index: null, Scale: 0 } srcMem] }
            && block.Instructions.IndexOf(srcDef) >= 0)
        {
            var cfg = method.ControlFlowGraph!;
            if (!cfg.Instructions.Any(other => !ReferenceEquals(other, instruction) && !ReferenceEquals(other, srcDef)
                && DeadCodeEliminator.UsedLocals(other).Contains(srcLocal)))
            {
                var isFloatField = fieldRef.Field.FieldType.FullName == "System.Single";
                srcMem.WidthBits = 32;
                srcMem.IsFloatingPoint = isFloatField;
                srcMem.SignExtend = false;
                srcMem.ClearUpper32 = !isFloatField;
                srcDef.SetOperand(1, srcMem);
                srcLocal.Type = fieldRef.Field.FieldType;

                instruction.SetOperand(0, fieldRef);
                return true;
            }
        }

        // Case 2: non-FP 64-bit integer register store covering a 4B non-InitOnly integer/enum field
        // + 4B strictly trailing struct alignment padding (end == ownerSize, never an interior gap).
        if (!storeMem.IsFloatingPoint && end == ownerSize
            && (fieldRef.Field.Attributes & FieldAttributes.InitOnly) == 0
            && fieldRef.Field.FieldType.FullName != "System.Single"
            && rawSource is LocalVariable regSrc
            && regSrc.Type?.FullName is not ("System.Single" or "System.Double"))
        {
            var insPos = block.Instructions.IndexOf(instruction);
            if (insPos < 0) return false;
            var low32 = new LocalVariable($"narrowTail_{block.ID}_{insPos}",
                new Register(null, $"TEMP_NARROW_TAIL_{block.ID}_{insPos}"), method.AppContext.SystemTypes.SystemInt64Type);
            method.Locals.Add(low32);
            block.Instructions.Insert(insPos, new Instruction(instruction.Index, OpCode.IntegerExtract,
                low32, regSrc, new Immediate(32), new Immediate(0), new Immediate(0)));
            instruction.SetOperand(0, fieldRef);
            instruction.SetOperand(1, low32);
            return true;
        }
        return false;
    }

    // When MSVC writes a scalar struct field plus adjacent trailing alignment padding in one
    // wider constant store (e.g. `mov qword ptr [valueTuple+8], 0` or `movsd [enum+20h], xmm0`
    // covering 4B `_getEnumeratorRetType = 2` + 4B trailing padding), narrow the constant store
    // to the exact field so managed field resolution succeeds without fabricating a span.
    private static bool TryNarrowConstantZeroOverTrailingPadding(Instruction instruction, LocalVariable storeBase,
        MemoryOperand storeMem, IOperand rawSource, Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (storeBase.Type == null || storeMem.WidthBits is not (16 or 32 or 64)) return false;
        if (!TryResolveConstantBits(rawSource, storeMem.WidthBits, definitions, out var low, out _))
            return false;

        var owner = storeBase.Type is ByRefTypeAnalysisContext br ? br.ElementType : storeBase.Type;
        if (!owner.IsValueType || owner.IsEnumType) return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var ownerSize = TypeSizes.UnboxedSize(owner, ptrSize);
        var widthBytes = storeMem.WidthBits / 8;
        if (ownerSize <= 0 || storeMem.Addend < 0 || storeMem.Addend + widthBytes > ownerSize) return false;

        var start = storeMem.Addend;
        var end = start + widthBytes;
        var fieldRef = FindFieldReference(storeBase, start, allowInterior: false);
        if (fieldRef == null) return false;
        if ((fieldRef.Field.Attributes & FieldAttributes.InitOnly) != 0 && (method.Name is not (".ctor" or ".cctor")
            || method.DeclaringType == null
            || !NativeMethodInfoDispatchRecovery.SameType(method.DeclaringType, fieldRef.Field.DeclaringType)))
            return false;
        var fieldWidth = NativeScalarValueLayout.Width(fieldRef.Field.FieldType);
        if (fieldWidth is null || fieldWidth.Value >= widthBytes) return false;

        // Verify NO other instance field of `owner` overlaps `(start + fieldWidth .. end)`.
        var checkStart = start + fieldWidth.Value;
        if (owner is GenericInstanceTypeAnalysisContext git)
        {
            var packing = git.GenericType.Definition is { PackingSizeIsDefault: false } rawDef ? rawDef.PackingSize : 0;
            var off = 0L;
            foreach (var f in git.GenericType.Fields)
            {
                if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0) continue;
                var instType = GenericInstantiation.Instantiate(f.FieldType, git.GenericArguments, []);
                long fSz, fAl;
                if (NativeScalarValueLayout.Width(instType) is { } sw) { fSz = sw; fAl = sw; }
                else if (!instType.IsValueType) { fSz = ptrSize; fAl = ptrSize; }
                else if (GenericInstanceFieldLayout.ComputeUnboxedLayout(instType, ptrSize) is { } sub) { fSz = sub.Size; fAl = sub.Alignment; }
                else return false;
                var effAl = packing == 0 ? fAl : System.Math.Min(fAl, packing);
                off = (off + System.Math.Max(1, effAl) - 1) & ~(System.Math.Max(1, effAl) - 1);
                if (off < end && off + fSz > checkStart) return false;
                off += fSz;
            }
        }
        else
        {
            foreach (var f in owner.Fields)
            {
                if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0 || f.Offset < 0) continue;
                var fSz = NativeScalarValueLayout.Width(f.FieldType)
                    ?? (f.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(f.FieldType, ptrSize) : ptrSize);
                if (fSz is null or <= 0) return false;
                if (f.Offset < end && f.Offset + fSz.Value > checkStart) return false;
            }
        }

        // All trailing bytes in [start + fieldWidth .. end) are pure unobserved padding: narrow the constant store!
        var bits = ExtractConstantBits(low, 0, 0, fieldWidth.Value);
        IOperand narrowedValue;
        if (fieldRef.Field.FieldType.FullName == "System.Boolean")
        {
            if (bits > 1) return false;
            narrowedValue = new Immediate((long)bits);
        }
        else if (fieldRef.Field.FieldType.FullName == "System.Single")
        {
            narrowedValue = new FloatLiteral(System.BitConverter.ToSingle(System.BitConverter.GetBytes(unchecked((int)(uint)bits)), 0));
        }
        else
        {
            narrowedValue = new Immediate(unchecked((long)bits));
        }
        instruction.SetOperand(0, fieldRef);
        instruction.SetOperand(1, narrowedValue);
        return true;
    }

    // Coalesces adjacent same-block all-zero stores on the same `storeBase` (e.g. `movdqu [sm+18h], xmm0; mov [sm+28h], 0`
    // zeroing `<>4__this` [8B] + `<>u__1` [16B UniTask.Awaiter]) into whole-field zero stores (`null` / `initobj`),
    // avoiding slicing into private nested fields of `<>u__1`.
    private static bool TryCoalesceAdjacentZeroFieldStores(Block block, ref int startIdx, Instruction firstIns,
        LocalVariable storeBase, MemoryOperand firstMem, IOperand firstSrc,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (storeBase.Type == null) return false;
        if (!TryResolveConstantBits(firstSrc, firstMem.WidthBits, definitions, out var lo0, out var hi0) || lo0 != 0 || hi0 != 0)
            return false;

        var staticOwner = (storeBase.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;
        var owner = staticOwner ?? (storeBase.Type is ByRefTypeAnalysisContext br ? br.ElementType : storeBase.Type);
        if (staticOwner != null || !owner.IsValueType || owner.IsEnumType || owner is GenericInstanceTypeAnalysisContext)
            return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var ownerSize = TypeSizes.UnboxedSize(owner, ptrSize);
        if (ownerSize <= 0) return false;

        var firstW = firstMem.WidthBits / 8;
        if (firstMem.Addend < 0 || firstMem.Addend + firstW > ownerSize) return false;

        var group = new List<(Instruction Ins, long Start, long End)> { (firstIns, firstMem.Addend, firstMem.Addend + firstW) };
        var spanStart = firstMem.Addend;
        var spanEnd = firstMem.Addend + firstW;

        for (var k = startIdx + 1; k < block.Instructions.Count && k <= startIdx + 12; k++)
        {
            var cur = block.Instructions[k];
            if (cur.OpCode == OpCode.Nop) continue;
            if (cur.IsCall || !cur.IsFallThrough || cur.OpCode is OpCode.IndirectCall or OpCode.MemoryBarrier) break;
            if (cur is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable cb, Index: null, Scale: 0, IsLocalStorage: false, RequiredAlignment: 0 } cm, var cs] }
                && ReferenceEquals(cb, storeBase) && cm.WidthBits is 8 or 16 or 32 or 64 or 128
                && TryResolveConstantBits(cs, cm.WidthBits, definitions, out var lo, out var hi) && lo == 0 && hi == 0)
            {
                var cw = cm.WidthBits / 8;
                if (cm.Addend >= 0 && cm.Addend + cw <= ownerSize
                    && (cm.Addend == spanEnd || cm.Addend + cw == spanStart))
                {
                    group.Add((cur, cm.Addend, cm.Addend + cw));
                    spanStart = System.Math.Min(spanStart, cm.Addend);
                    spanEnd = System.Math.Max(spanEnd, cm.Addend + cw);
                    continue;
                }
                break;
            }
            if (DeadCodeEliminator.UsedLocals(cur).Contains(storeBase)) break;
            if (cur.Destination is MemoryOperand) break;
        }
        if (group.Count < 2) return false;

        // Every instance field overlapping [spanStart..spanEnd) must be COMPLETELY contained in [spanStart..spanEnd)
        // AND at least one contained field must be a composite struct (otherwise single-store splitting suffices).
        var matchedFields = new List<(FieldAnalysisContext Field, long Size)>();
        var hasComposite = false;
        foreach (var f in owner.Fields)
        {
            if (f.IsStatic || (f.Attributes & FieldAttributes.Literal) != 0 || f.Offset < 0) continue;
            var fSz = NativeScalarValueLayout.Width(f.FieldType)
                ?? (f.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(f.FieldType, ptrSize) : ptrSize);
            if (fSz is null or <= 0)
            {
                if (f.Offset >= spanStart && f.Offset < spanEnd) return false;
                continue;
            }
            if (f.Offset >= spanEnd || f.Offset + fSz.Value <= spanStart) continue;
            if (f.Offset < spanStart || f.Offset + fSz.Value > spanEnd) return false;
            if ((f.Attributes & FieldAttributes.InitOnly) != 0
                && !((method.Name is ".ctor" or ".cctor") && method.DeclaringType != null && NativeMethodInfoDispatchRecovery.SameType(method.DeclaringType, f.DeclaringType)))
                return false;
            if (f.FieldType.IsValueType && NativeScalarValueLayout.Width(f.FieldType) == null)
                hasComposite = true;
            matchedFields.Add((f, fSz.Value));
        }
        if (matchedFields.Count == 0 || !hasComposite) return false;

        matchedFields.Sort((a, b) => a.Field.Offset.CompareTo(b.Field.Offset));
        var replacements = new List<Instruction>(matchedFields.Count);
        foreach (var (f, _) in matchedFields)
        {
            var isComposite = f.FieldType.IsValueType && NativeScalarValueLayout.Width(f.FieldType) == null;
            IOperand zVal = isComposite ? new VectorZeroLiteral()
                : f.FieldType.FullName == "System.Single" ? new FloatLiteral(0f)
                : f.FieldType.FullName == "System.Double" ? new DoubleLiteral(0d)
                : new Immediate(0);
            replacements.Add(new Instruction(firstIns.Index, OpCode.Move, new FieldReference(f, storeBase, f.Offset), zVal));
        }

        foreach (var (gIns, _, _) in group)
        {
            gIns.OpCode = OpCode.Nop;
            gIns.SetOperands();
        }
        block.Instructions.InsertRange(startIdx + 1, replacements);
        startIdx += replacements.Count;
        return true;
    }

    private static bool TrySplitCoalescedConstantFieldStore(Block block, int instIdx, Instruction instruction,
        LocalVariable storeBase, MemoryOperand memory, IOperand rawSource,
        Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (storeBase.Type == null) return false;
        var staticOwner = (storeBase.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;
        var owner = staticOwner ?? storeBase.Type;
        if (owner is ByRefTypeAnalysisContext byRef)
        {
            if (!byRef.ElementType.IsValueType) return false;
            owner = byRef.ElementType;
        }
        if (owner is ReferencedTypeAnalysisContext and not GenericInstanceTypeAnalysisContext) return false;
        if (owner.GenericParameters.Count != 0) return false;
        if (staticOwner == null && (owner.IsEnumType || owner.FullName is "System.IntPtr" or "System.UIntPtr"
            || owner.Type is >= Il2CppTypeEnum.IL2CPP_TYPE_BOOLEAN and <= Il2CppTypeEnum.IL2CPP_TYPE_R8))
            return false;

        if (!TryResolveConstantBits(rawSource, memory.WidthBits, definitions, out var lowBits, out var highBits))
            return false;

        var isAllZero = lowBits == 0 && highBits == 0;
        if (owner is GenericInstanceTypeAnalysisContext && (!isAllZero || staticOwner != null))
            return false;

        var start = memory.Addend;
        var widthBytes = memory.WidthBits / 8;
        var end = start + widthBytes;

        var directField = FindFieldReference(storeBase, start, allowInterior: true);
        if (directField != null)
        {
            var directWidth = NativeFieldSpanAnalysisContext.Width(directField.Field.FieldType)
                ?? (!directField.Field.FieldType.IsValueType ? (int?)method.AppContext.Binary.PointerSizeBytes
                    : TypeSizes.UnboxedSize(directField.Field.FieldType, method.AppContext.Binary.PointerSizeBytes) is var u && u > 0 ? (int?)u : null);
            if (directWidth != null && directField.Offset == directField.Field.Offset && directWidth >= widthBytes)
                return false;
            if (owner.IsValueType && staticOwner == null && widthBytes == 8
                && NativeFieldSpanAnalysisContext.Width(directField.Field.FieldType) == 4)
                return false;
        }

        var leaves = new List<ConstantLeafField>();
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        if (owner is GenericInstanceTypeAnalysisContext gitOwner)
        {
            if (!GenericInstanceFieldLayout.TryCollectFieldsInRange(gitOwner, start, end, out var gitFields))
                return false;
            foreach (var (field, fOff, fSize) in gitFields)
            {
                if (fOff < start || fOff + fSize > end)
                {
                    if (!CollectConstantLeaves(field, field.FieldType, 0, fOff, start, end, ptrSize, leaves, allowReferences: true, allowWholeCompositeZero: true))
                        return false;
                }
                else if (NativeFieldSpanAnalysisContext.Width(field.FieldType) is { } sw)
                {
                    leaves.Add(new ConstantLeafField(field, 0, fOff, sw, field.FieldType));
                }
                else if (!field.FieldType.IsValueType && field.FieldType is not (ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext))
                {
                    leaves.Add(new ConstantLeafField(field, 0, fOff, ptrSize, field.FieldType));
                }
                else if (field.FieldType.IsValueType && fSize > 0)
                {
                    leaves.Add(new ConstantLeafField(field, 0, fOff, (int)fSize, field.FieldType));
                }
                else return false;
            }
        }
        else
        {
            for (var current = owner; current != null; current = current.BaseType)
            {
                foreach (var field in current.Fields)
                {
                    if (field.IsStatic != (staticOwner != null) || (field.Attributes & FieldAttributes.Literal) != 0 || field.Offset < 0)
                        continue;
                    var fieldSize = NativeFieldSpanAnalysisContext.Width(field.FieldType)
                        ?? (field.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(field.FieldType, ptrSize) : ptrSize);
                    if (fieldSize is null or <= 0)
                    {
                        if (field.Offset >= start && field.Offset < end) return false;
                        continue;
                    }
                    if (field.Offset >= end || field.Offset + fieldSize.Value <= start) continue;
                    if (isAllZero && field.Offset >= start && field.Offset + fieldSize.Value <= end
                        && field.FieldType.IsValueType && NativeFieldSpanAnalysisContext.Width(field.FieldType) == null)
                    {
                        leaves.Add(new ConstantLeafField(field, 0, field.Offset, fieldSize.Value, field.FieldType));
                        continue;
                    }
                    if (!CollectConstantLeaves(field, field.FieldType, 0, field.Offset, start, end, ptrSize, leaves, allowReferences: isAllZero, allowWholeCompositeZero: isAllZero))
                        return false;
                }
                if (staticOwner != null) break;
            }
        }

        if (leaves.Count == 0 || (!isAllZero && leaves.Count < 2)) return false;
        if (isAllZero && leaves.Count == 1 && widthBytes != 16)
        {
            // Allow standalone single-leaf interior all-zero store (e.g. 64-bit zero of 2B nested Int16
            // + 6B trailing padding inside a composite field) when [start..end) stays strictly inside RootField.
            var sole = leaves[0];
            var rootSize = sole.RootField.FieldType.IsValueType
                ? TypeSizes.UnboxedSize(sole.RootField.FieldType, ptrSize) : ptrSize;
            if (!(sole.WidthBytes < widthBytes
                && (sole.ByteOffsetInRoot > 0 || !ReferenceEquals(sole.RootField.FieldType, sole.LeafType))
                && rootSize > 0
                && start >= sole.RootField.Offset
                && end <= sole.RootField.Offset + rootSize))
                return false;
        }
        leaves.Sort((a, b) => a.AbsoluteOffset.CompareTo(b.AbsoluteOffset));

        if (!isAllZero && (leaves[0].AbsoluteOffset != start || leaves[^1].AbsoluteOffset + leaves[^1].WidthBytes != end))
            return false;

        var replacements = new List<Instruction>(leaves.Count);
        long prevEnd = start;
        foreach (var leaf in leaves)
        {
            if (leaf.AbsoluteOffset < prevEnd || leaf.AbsoluteOffset + leaf.WidthBytes > end) return false;
            if ((leaf.RootField.Attributes & FieldAttributes.InitOnly) != 0
                && !((method.Name is ".ctor" or ".cctor") && method.DeclaringType != null && NativeMethodInfoDispatchRecovery.SameType(method.DeclaringType, leaf.RootField.DeclaringType)))
                return false;

            var relByte = (int)(leaf.AbsoluteOffset - start);
            var isWholeCompositeZero = isAllZero && leaf.ByteOffsetInRoot == 0 && leaf.LeafType.IsValueType
                && NativeFieldSpanAnalysisContext.Width(leaf.LeafType) == null;
            IOperand valueOperand;
            if (isWholeCompositeZero)
            {
                valueOperand = new VectorZeroLiteral();
            }
            else
            {
                var leafBits = ExtractConstantBits(lowBits, highBits, relByte, leaf.WidthBytes);

                if (!leaf.LeafType.IsValueType && leaf.LeafType is not PointerTypeAnalysisContext)
                {
                    if (leafBits != 0) return false;
                }
                else if (leaf.LeafType.FullName == "System.Boolean" && leafBits is not (0 or 1))
                {
                    return false;
                }

                if (leaf.LeafType.FullName == "System.Single")
                    valueOperand = new FloatLiteral(System.BitConverter.ToSingle(System.BitConverter.GetBytes(unchecked((int)leafBits)), 0));
                else if (leaf.LeafType.FullName == "System.Double")
                    valueOperand = new DoubleLiteral(System.BitConverter.Int64BitsToDouble(unchecked((long)leafBits)));
                else
                    valueOperand = new Immediate(unchecked((long)leafBits));
            }

            FieldReference fieldRef;
            if (leaf.ByteOffsetInRoot == 0 && ReferenceEquals(leaf.LeafType, leaf.RootField.FieldType))
            {
                fieldRef = new FieldReference(leaf.RootField, storeBase, (int)leaf.AbsoluteOffset);
            }
            else
            {
                var sliceMem = new MemoryOperand
                {
                    WidthBits = leaf.WidthBytes * 8,
                    IsFloatingPoint = leaf.LeafType.FullName is "System.Single" or "System.Double",
                };
                fieldRef = new FieldReference(
                    NativeScalarFieldAccessAnalysisContext.CreateSlice(leaf.RootField, sliceMem, leaf.ByteOffsetInRoot),
                    storeBase, (int)leaf.AbsoluteOffset);
            }
            replacements.Add(new Instruction(instruction.Index, OpCode.Move, fieldRef, valueOperand));
            prevEnd = leaf.AbsoluteOffset + leaf.WidthBytes;
        }

        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(replacements[0].Operands.ToList());
        for (var r = 1; r < replacements.Count; r++)
            block.Instructions.Insert(instIdx + r, replacements[r]);
        return true;
    }

    private static bool CollectConstantLeaves(FieldAnalysisContext rootField, TypeAnalysisContext currentType,
        int offsetInRoot, long absOffset, long start, long end, int ptrSize, List<ConstantLeafField> leaves,
        bool allowReferences = false, bool allowWholeCompositeZero = false)
    {
        if (NativeFieldSpanAnalysisContext.Width(currentType) is { } scalarWidth)
        {
            if (absOffset < start || absOffset + scalarWidth > end) return false;
            leaves.Add(new ConstantLeafField(rootField, offsetInRoot, absOffset, scalarWidth, currentType));
            return true;
        }
        if (allowReferences && !currentType.IsValueType && currentType is not (ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext))
        {
            if (absOffset < start || absOffset + ptrSize > end) return false;
            leaves.Add(new ConstantLeafField(rootField, offsetInRoot, absOffset, ptrSize, currentType));
            return true;
        }
        if (allowWholeCompositeZero && offsetInRoot == 0 && currentType.IsValueType
            && TypeSizes.UnboxedSize(currentType, ptrSize) is var compSz && compSz > 0
            && absOffset >= start && absOffset + compSz <= end)
        {
            leaves.Add(new ConstantLeafField(rootField, 0, absOffset, (int)compSz, currentType));
            return true;
        }
        if (currentType is GenericInstanceTypeAnalysisContext gitSub && (allowReferences || allowWholeCompositeZero))
        {
            if (!GenericInstanceFieldLayout.TryCollectFieldsInRange(gitSub, start - absOffset, end - absOffset, out var subGitFields))
                return false;
            foreach (var (subF, subOff, subSz) in subGitFields)
            {
                var subAbs = absOffset + subOff;
                if (!CollectConstantLeaves(rootField, subF.FieldType, offsetInRoot + checked((int)subOff), subAbs, start, end, ptrSize, leaves, allowReferences, allowWholeCompositeZero))
                    return false;
            }
            return true;
        }
        if (!currentType.IsValueType || currentType is GenericInstanceTypeAnalysisContext or ReferencedTypeAnalysisContext
            || currentType.GenericParameters.Count != 0)
            return false;

        var subFields = currentType.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0).ToArray();
        if (subFields.Length == 0) return false;
        foreach (var sub in subFields)
        {
            var subSize = NativeFieldSpanAnalysisContext.Width(sub.FieldType)
                ?? (sub.FieldType.IsValueType ? (int?)TypeSizes.UnboxedSize(sub.FieldType, ptrSize) : ptrSize);
            if (subSize is null or <= 0) return false;
            var subAbs = absOffset + sub.Offset;
            if (subAbs >= end || subAbs + subSize.Value <= start) continue;
            if (!CollectConstantLeaves(rootField, sub.FieldType, offsetInRoot + sub.Offset, subAbs, start, end, ptrSize, leaves, allowReferences, allowWholeCompositeZero))
                return false;
        }
        return true;
    }

    private static bool TryLowerConstant128IntoValueStorage(Block block, ref int storeIdx, Instruction storeIns,
        LocalVariable dstLocal, IOperand rawSrc, Dictionary<LocalVariable, Instruction> definitions, MethodAnalysisContext method)
    {
        if (dstLocal.Type == null) return false;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        if (TypeSizes.UnboxedSize(dstLocal.Type, ptrSize) != 16) return false;
        var pe = method.AppContext.Binary as LibCpp2IL.PE.PE;
        if (!TryResolveConstantBits(rawSrc, 128, definitions, out var lowBits, out var highBits, pe))
            return false;
        if (lowBits == 0 && highBits == 0)
        {
            storeIns.SetOperands(dstLocal, new VectorZeroLiteral());
            return true;
        }
        // Only split non-zero 128-bit .rdata constants into dense reference-free scalar leaves (e.g. Color, Vector4, Quaternion, Rect, Guid).
        if (dstLocal.Type is GenericInstanceTypeAnalysisContext or ReferencedTypeAnalysisContext
            || dstLocal.Type.GenericParameters.Count != 0
            || NativeReferenceValueCopies.ContainsReferences(dstLocal.Type))
            return false;
        if (!TryCollectContiguousScalarLeaves(dstLocal.Type, 0, 16, ptrSize, out var leaves) || leaves.Count == 0)
            return false;
        var lowered = new List<Instruction>(leaves.Count);
        foreach (var leaf in leaves)
        {
            var bits = ExtractConstantBits(lowBits, highBits, (int)leaf.AbsoluteOffset, leaf.WidthBytes);
            IOperand literal;
            if (leaf.LeafType.FullName == "System.Single" && leaf.WidthBytes == 4)
                literal = new FloatLiteral(System.BitConverter.ToSingle(System.BitConverter.GetBytes((uint)bits), 0));
            else if (leaf.LeafType.FullName == "System.Double" && leaf.WidthBytes == 8)
                literal = new DoubleLiteral(System.BitConverter.Int64BitsToDouble(unchecked((long)bits)));
            else
                literal = new Immediate(unchecked((long)bits));
            var subMem = new MemoryOperand(dstLocal, addend: leaf.AbsoluteOffset)
            {
                IsLocalStorage = true,
                WidthBits = leaf.WidthBytes * 8,
                IsFloatingPoint = leaf.LeafType.FullName is "System.Single" or "System.Double",
            };
            lowered.Add(new Instruction(storeIns.Index, OpCode.Move, subMem, literal));
        }
        storeIns.OpCode = OpCode.Nop;
        storeIns.SetOperands();
        block.Instructions.InsertRange(storeIdx + 1, lowered);
        storeIdx += lowered.Count;
        return true;
    }

    private static bool TryResolveConstantBits(IOperand operand, int widthBits, Dictionary<LocalVariable, Instruction> definitions,
        out ulong lowBits, out ulong highBits, LibCpp2IL.PE.PE? pe = null)
    {
        lowBits = 0; highBits = 0;
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { operand = src; continue; }
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var insSrc, Immediate { Value: 32 or 64 } insW, Immediate { Value: 0 }] })
            {
                // On x64, 32-bit IntegerInsert (e.g. `xor eax, eax` -> `IntegerInsert rax, old, 0, 32, 0`)
                // ZERO-EXTENDS into the full 64-bit register! So if `insSrc` resolves to a 32-bit constant
                // (especially 0), the full 64-bit value is `(uint)insSrc`.
                if (insW.Value == 64 || widthBits <= 64)
                {
                    if (insW.Value == 32)
                    {
                        if (TryResolveConstantBits(insSrc, 32, definitions, out var subLow, out _, pe))
                        {
                            lowBits = subLow & 0xFFFFFFFFUL;
                            highBits = 0;
                            return true;
                        }
                        return false;
                    }
                    operand = insSrc;
                    continue;
                }
                return false;
            }
            if (def is { OpCode: OpCode.Xor, Operands: [_, var xLeft, var xRight] } && ReferenceEquals(xLeft, xRight))
            {
                lowBits = 0; highBits = 0; return true;
            }
            return false;
        }
        switch (operand)
        {
            case VectorZeroLiteral:
                lowBits = 0; highBits = 0; return true;
            case Immediate imm when widthBits <= 64:
                lowBits = unchecked((ulong)imm.Value); highBits = 0; return true;
            case DoubleLiteral dbl when widthBits == 64:
                lowBits = unchecked((ulong)System.BitConverter.DoubleToInt64Bits(dbl.Value)); highBits = 0; return true;
            case FloatLiteral flt when widthBits == 32:
                lowBits = unchecked((uint)System.BitConverter.ToInt32(System.BitConverter.GetBytes(flt.Value), 0)); highBits = 0; return true;
            case MemoryOperand { Base: null, Index: null, Scale: 0 } roMem
                when pe != null && roMem.WidthBits == widthBits && widthBits is 32 or 64 or 128
                && pe.TryReadReadOnlyUnrelocatedBytes(unchecked((ulong)roMem.Addend), widthBits / 8, out var roBytes):
                if (widthBits == 32)
                    lowBits = System.BitConverter.ToUInt32(roBytes, 0);
                else if (widthBits == 64)
                    lowBits = System.BitConverter.ToUInt64(roBytes, 0);
                else
                {
                    lowBits = System.BitConverter.ToUInt64(roBytes, 0);
                    highBits = System.BitConverter.ToUInt64(roBytes, 8);
                }
                return true;
            default:
                return false;
        }
    }

    private static ulong ExtractConstantBits(ulong lowBits, ulong highBits, int byteOffset, int widthBytes)
    {
        var raw = byteOffset >= 8 ? (highBits >> ((byteOffset - 8) * 8)) : (lowBits >> (byteOffset * 8));
        return widthBytes >= 8 ? raw : raw & ((1UL << (widthBytes * 8)) - 1UL);
    }

    private static FieldReference? ResolveFieldAccess(FieldReference field, MemoryOperand memory, bool store, MethodAnalysisContext method)
    {
        if (field.Field is NativeScalarFieldAccessAnalysisContext previous)
            field = new FieldReference(previous.Storage, field.Local, field.Offset);
        if (memory.WidthBits is 8 or 16 or 32 or 64 && field.Field.FieldType.IsValueType
            && NativeScalarValueLayout.Width(field.Field.FieldType) == null
            && (field.Offset != field.Field.Offset
                || TypeSizes.UnboxedSize(field.Field.FieldType, field.Field.AppContext.Binary.PointerSizeBytes) > 8
                || NativeReferenceValueCopies.ContainsReferences(field.Field.FieldType)))
            return new FieldReference(NativeScalarFieldAccessAnalysisContext.CreateSlice(field.Field, memory,
                checked(field.Offset - field.Field.Offset)), field.Local, field.Offset);
        if (memory.WidthBits == 128)
        {
            var ptrSize = field.Field.AppContext.Binary.PointerSizeBytes;
            if (field.Field.FieldType.IsValueType && TypeSizes.UnboxedSize(field.Field.FieldType, ptrSize) == 16)
            {
                var ft = field.Field.FieldType;
                if (ft is GenericInstanceTypeAnalysisContext
                    || NativeStackValueArguments.HasNestedAutoOrGenericLayout(ft)
                    || NativeReferenceValueCopies.ContainsReferences(ft))
                    return new FieldReference(NativeAggregateFieldAnalysisContext.CreateWholeValue(ft, field.Field), field.Local, field.Offset);
                try { return new FieldReference(NativeAggregateFieldAnalysisContext.Create(ft, field.Field), field.Local, field.Offset); }
                catch (DecompilerException)
                {
                    if (NativeStackValueArguments.IsManagedWholeValueLayout(ft))
                        return new FieldReference(NativeAggregateFieldAnalysisContext.CreateWholeValue(ft, field.Field), field.Local, field.Offset);
                    throw;
                }
            }
            if (field.Offset == 0 && field.Field.Offset == 0)
            {
                var dt = field.Field.DeclaringType;
                // Keep a native vector chunk of a larger value as its exact
                // memory access. Later copy/slice proofs can use that chunk;
                // it is not a complete 16-byte value of the owner's type.
                if (dt.IsValueType && TypeSizes.UnboxedSizeInCaller(dt, ptrSize, method) > 16)
                    return null;
                // Keep non-generic ByRef/Pointer *parameters* (ParameterIndex != null) on strict dense Create(dt)
                // so MixedAggregateLayoutTests invariants stay enforced; allow CreateWholeValue for value-type
                // `this` receivers (e.g. ReadHandle&) and non-parameter locals when IsManagedWholeValueLayout holds.
                if (dt is GenericInstanceTypeAnalysisContext || field.Local.Register.IsStorage
                    || (field.Local.ParameterIndex == null && NativeStackValueArguments.IsManagedWholeValueLayout(dt)))
                    return new FieldReference(NativeAggregateFieldAnalysisContext.CreateWholeValue(dt), field.Local, 0);
                return new FieldReference(NativeAggregateFieldAnalysisContext.Create(dt), field.Local, 0);
            }
            throw new DecompilerException("Cannot recover a native wide access as one scalar field");
        }
        if (memory.WidthBits == 64 && NativeFieldSpanAnalysisContext.Width(field.Field.FieldType) is < 8)
        {
            var span = NativeFieldSpanAnalysisContext.Create(field.Field, !store && memory.IsFloatingPoint);
            return new FieldReference(span, field.Local, field.Offset);
        }
        if (memory.WidthBits != 0 && NativeFieldSpanAnalysisContext.Width(field.Field.FieldType) is { } scalarWidth
            && scalarWidth <= 8 && (field.Field.FieldType.IsValueType || field.Field.FieldType is PointerTypeAnalysisContext)
            && (memory.WidthBits != scalarWidth * 8 || !store && memory.IsFloatingPoint != (field.Field.FieldType.FullName is "System.Single" or "System.Double")))
        {
            if (memory.WidthBits > scalarWidth * 8)
                throw new DecompilerException("Native scalar access exceeds its field storage");
            return new FieldReference(NativeScalarFieldAccessAnalysisContext.Create(field.Field, memory), field.Local, field.Offset);
        }
        if (memory.WidthBits is 8 or 16 or 32 or 64 && field.Field.FieldType.IsValueType
            && NativeScalarValueLayout.Width(field.Field.FieldType) == null
            && (TypeSizes.UnboxedSize(field.Field.FieldType, field.Field.AppContext.Binary.PointerSizeBytes) is 1 or 2 or 4 or 8
                || NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(field.Field.FieldType, false, out _)))
        {
            // Multi-field AutoLayout scalar structs (e.g. ValueTuple<bool, int>) must be accessed
            // as managed fields and marshaled field-by-field, NEVER via raw byte punning.
            if (NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(field.Field.FieldType, true, out var autoPlan)
                && memory.WidthBits == autoPlan.SizeBytes * 8 && field.Offset == field.Field.Offset)
                return field;
            // Whole-value access to a padded SequentialLayout/ExplicitLayout scalar struct (e.g. Nullable<Enum>)
            // preserves exact managed struct semantics via ldfld/stfld without observing padding bytes as integer bits.
            if (field.Offset == field.Field.Offset
                && NativeScalarValueLayout.MemoryWidth(field.Field.FieldType) == memory.WidthBits
                && NativeScalarValueLayout.RegisterWidth(field.Field.FieldType) == null)
                return field;
            // A small struct's native field access reads/writes its storage
            // bytes. Require the emitted sequential, reference-free layout;
            // treating the struct value as an integer would lose that proof.
            NativeScalarValueLayout.RequireCopy(field.Field.FieldType, memory.WidthBits / 8);
            return new FieldReference(NativeScalarFieldAccessAnalysisContext.Create(field.Field, memory), field.Local, field.Offset);
        }
        return field;
    }

    internal static FieldReference? FindFieldReference(LocalVariable local, long offset, bool allowInterior = false)
    {
        if (local.Type == null)
            return null;
        // check if static field access
        var staticOwner = (local.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;
        var owner = staticOwner ?? local.Type;
        if (owner is ByRefTypeAnalysisContext byRef)
        {
            if (!byRef.ElementType.IsValueType)
                return null;
            owner = byRef.ElementType;
        }
        // Primitive/pointer/enum types have no ordinary managed instance fields to resolve by offset,
        // but they DO have static fields (e.g. System.IntPtr.Zero, System.UIntPtr.Zero) accessed through
        // StaticFieldStorageTypeAnalysisContext.
        if (staticOwner == null && (owner.IsEnumType || owner.FullName is "System.IntPtr" or "System.UIntPtr"
            || owner.Type is >= Il2CppTypeEnum.IL2CPP_TYPE_BOOLEAN and <= Il2CppTypeEnum.IL2CPP_TYPE_R8))
            return null;
        if (staticOwner == null && owner is GenericParameterTypeAnalysisContext gpOwner)
        {
            // Follow non-interface base-class constraints on a generic parameter (e.g. T : MonoBehaviour -> UnityEngine.Object.m_CachedPtr).
            foreach (var constraint in gpOwner.ConstraintTypes)
            {
                if (constraint.IsInterface || constraint.IsValueType) continue;
                for (var candidate = constraint; candidate != null; candidate = candidate.BaseType)
                {
                    var found = candidate.Fields.FirstOrDefault(f => !f.IsStatic
                        && (f.Attributes & FieldAttributes.Literal) == 0 && f.Offset >= 0 && f.Offset == offset);
                    if (found != null)
                        return new FieldReference(found, local, (int)offset);
                }
            }
            return null;
        }
        var genericOwner = owner as GenericInstanceTypeAnalysisContext;

        FieldAnalysisContext? field;
        if (genericOwner != null && staticOwner == null)
        {
            // metadata has all-0 offsets for generic definitions, so recompute layout
            // (GenericInstanceFieldLayout safely bails if any field has an unsupported struct type).
            field = GenericInstanceFieldLayout.FindFieldAtOffset(genericOwner, offset);
        }
        else if (staticOwner == null && owner.GenericParameters.Count > 0)
        {
            field = GenericInstanceFieldLayout.FindFieldAtOffset(owner, offset);
        }
        else if (staticOwner != null && (genericOwner != null || staticOwner.GenericParameters.Count > 0))
        {
            var staticGit = genericOwner ?? new GenericInstanceTypeAnalysisContext(staticOwner, staticOwner.GenericParameters);
            field = GenericInstanceFieldLayout.FindStaticFieldAtOffset(staticGit, offset);
            return field == null ? null : new FieldReference(field, local, (int)offset);
        }
        else
        {
            // an inherited field exists on the base type but sits at the same offset in the
            // derived layout, so the whole chain is searched
            field = null;
            for (var candidateOwner = genericOwner?.GenericType ?? owner; candidateOwner != null && field == null; candidateOwner = candidateOwner.BaseType)
            {
                if (staticOwner == null && candidateOwner is GenericInstanceTypeAnalysisContext)
                {
                    field = GenericInstanceFieldLayout.FindFieldAtOffset(candidateOwner, offset);
                    break;
                }
                field = candidateOwner.Fields.FirstOrDefault(f => f.IsStatic == (staticOwner != null)
                    && (f.Attributes & FieldAttributes.Literal) == 0 // consts have no storage but their metadata offset is 0, which would match
                    && f.Offset >= 0 && f.Offset == offset);
            }
        }

        if (field == null && allowInterior && genericOwner == null && owner.GenericParameters.Count == 0)
        {
            var containing = new List<FieldAnalysisContext>();
            for (var candidate = owner; candidate != null; candidate = candidate.BaseType)
            {
                if (staticOwner == null && candidate is GenericInstanceTypeAnalysisContext genericBase)
                {
                    // A non-generic derived type can inherit its value storage
                    // from a closed generic base. Its context has no copied
                    // field list; use the complete instantiated native layout.
                    if (!MetadataValueProof.IsClosedClassToken(genericBase)
                        || !GenericInstanceFieldLayout.TryCollectFieldsInRange(genericBase, offset, offset + 1, out var inherited))
                        return null;
                    containing.AddRange(inherited.Where(entry => entry.Offset < offset
                        && entry.Field.FieldType.IsValueType && NativeScalarValueLayout.Width(entry.Field.FieldType) == null
                        && entry.Size is > 0 and <= 4096 && offset - entry.Offset < entry.Size).Select(entry => entry.Field));
                    break;
                }
                containing.AddRange(candidate.Fields.Where(member => member.IsStatic == (staticOwner != null)
                    && (member.Attributes & FieldAttributes.Literal) == 0 && member.Offset >= 0 && member.Offset < offset
                    && member.FieldType.IsValueType && NativeScalarValueLayout.Width(member.FieldType) == null
                    && TypeSizes.UnboxedSize(member.FieldType, owner.AppContext.Binary.PointerSizeBytes) is > 0 and <= 4096
                    && offset - member.Offset < TypeSizes.UnboxedSize(member.FieldType, owner.AppContext.Binary.PointerSizeBytes)));
            }
            if (containing.Count == 1) field = containing[0];
        }
        else if (field == null && allowInterior && staticOwner == null
            && genericOwner != null && MetadataValueProof.IsClosedClassToken(genericOwner)
            && GenericInstanceFieldLayout.TryCollectFieldsInRange(genericOwner, offset, offset + 1, out var rangeFields))
        {
            var containing = rangeFields.Where(entry => entry.Offset < offset
                && entry.Field.FieldType.IsValueType
                && NativeScalarValueLayout.Width(entry.Field.FieldType) == null
                && entry.Size is > 0 and <= 4096
                && offset - entry.Offset < entry.Size).ToList();
            if (containing.Count == 1)
                field = containing[0].Field;
        }
        if (field == null)
            return null;

        // make sure we have a full GIT for field access. open type is bad.
        if (genericOwner != null && staticOwner != null)
            field = new ConcreteGenericFieldAnalysisContext(field, genericOwner);

        return new FieldReference(field, local, (int)offset);
    }

    private static void ResolveCalls(MethodAnalysisContext method)
    {
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            if (block.BlockType != BlockType.Call && block.BlockType != BlockType.TailCall)
                continue;

            var callInstruction = block.Instructions[^1];
            if (callInstruction.Operands[0] is not Immediate dest)
                continue;

            var target = dest.UnsignedValue;

            var keyFunctionAddresses = method.AppContext.GetOrCreateKeyFunctionAddresses();

            if (keyFunctionAddresses.IsKeyFunctionAddress(target))
            {
                HandleKeyFunction(method.AppContext, callInstruction, target, keyFunctionAddresses);

                continue;
            }

            //Non-key function call. Try to find a single match
            if (!method.AppContext.MethodsByAddress.TryGetValue(target, out var targetMethods))
            {
                if (ThrowHelperRecovery.RecoverDefaultConstruction(method, callInstruction, target))
                {
                    if (callInstruction.OpCode == OpCode.Throw) EndAtThrow(block);
                    continue;
                }
                if (ThrowHelperRecovery.RecoverMessageFactory(method, callInstruction, target))
                {
                    continue;
                }
                if (X86ClassInitHelpers.IsClassInitializer(method.AppContext, target))
                {
                    callInstruction.SetOperand(0, new StringLiteral(nameof(BaseKeyFunctionAddresses.il2cpp_runtime_class_init_actual)));
                    continue;
                }
                // Other factories and wrappers remain unresolved. A pure
                // forwarding raiser can throw the caller's original exception.
                var raisedIndex = callInstruction.OpCode == OpCode.CallVoid ? 1 : 2;

                if (callInstruction.Operands.Count > raisedIndex && ThrowHelperRecovery.IsExceptionRaiser(method.AppContext, target))
                {
                    var raised = callInstruction.Operands[raisedIndex];

                    callInstruction.OpCode = OpCode.Throw;
                    callInstruction.SetOperands(raised);
                    EndAtThrow(block);
                }

                continue;
            }

            // Duplicated/Shared method bodies are resolved later in ResolveCallsViaMethodInfo/ResolveAmbiguousCalls.
            if (targetMethods is not [{ } singleTargetMethod])
                continue;

            // A shared generic registration alone names its native code. Keep
            // the actual metadata and raw ABI until its specialization is proven.
            if (NativeGenericMethodCallRecovery.IsSupported(method.AppContext) && singleTargetMethod is ConcreteGenericMethodAnalysisContext)
                continue;

            // An ICF-folded instance/parameterized target whose entire body is a proven 0-arg static
            // getter (e.g. Vector2.get_zero() folded into MousePositionDebug.GetMouseClickPosition(float))
            // must not bind bogus incoming registers as `this`/parameters.
            if ((!singleTargetMethod.IsStatic || singleTargetMethod.Parameters.Count > 0)
                && NativeOutlinedHelperRecovery.TryRecoverStaticGetterAt(method, callInstruction, target))
                continue;

            callInstruction.SetOperand(0, singleTargetMethod);
            singleTargetMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(callInstruction, singleTargetMethod);
        }

        // Factories may occur later in block-list order than their users. Wait
        // until all of them have been resolved before proving fresh exceptions.
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            if (block.Instructions.LastOrDefault() is not { IsCall: true } call
                || call.Operands[0] is not Immediate target || method.AppContext.MethodsByAddress.ContainsKey(target.UnsignedValue)) continue;
            if (ThrowHelperRecovery.RecoverStackResetRaiser(method, call, target.UnsignedValue)) EndAtThrow(block);
        }
        method.ControlFlowGraph.MergeCallBlocks();
        method.ControlFlowGraph.RemoveUnreachableBlocks();

        void EndAtThrow(Block block)
        {
            foreach (var successor in block.Successors) successor.Predecessors.Remove(block);
            block.Successors.Clear();
            block.Successors.Add(method.ControlFlowGraph.ExitBlock);
            if (!method.ControlFlowGraph.ExitBlock.Predecessors.Contains(block)) method.ControlFlowGraph.ExitBlock.Predecessors.Add(block);
            block.CalculateBlockType();
        }
    }

    /// <summary>
    /// Resolves calls whose address maps to more than one method by matching the receiver's known
    /// type against the candidates' declaring types. Runs inside the type/field fixpoint and so
    /// re-fires as receivers become typed - a resolved call types its return value, which can type
    /// the receiver of a further call. Returns whether any call was resolved this pass.
    ///
    /// Conservative by design: it commits only when exactly one non-static candidate's declaring
    /// type matches the receiver's type. Anything still untyped or ambiguous is left for a later
    /// pass, or left unresolved - it never guesses.
    /// </summary>
    public static bool ResolveAmbiguousCalls(MethodAnalysisContext method)
        => ResolveAmbiguousCalls(method, X86RegisterInputs.ForApplication(method.AppContext));

    internal static bool ResolveAmbiguousCalls(MethodAnalysisContext method, X86RegisterInputs? inputs)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions.ToArray())
        {
            if (!instruction.IsCall)
                continue;

            // A resolved call's target is a method/key-function name; only unresolved ones are still numeric.
            if (instruction.Operands[0] is not Immediate target)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates) || candidates.Count < 2)
                continue;

            if (NativeOutlinedHelperRecovery.TryRecoverInternalCallWrapperAt(method, instruction, target.UnsignedValue))
            {
                changed = true;
                continue;
            }

            if (NativeGenericMethodCallRecovery.IsSupported(method.AppContext) && candidates.Any(candidate => candidate is ConcreteGenericMethodAnalysisContext))
            {
                changed |= NativeOrdinarySharedCallRecovery.TryResolve(method, instruction, candidates, inputs);
                continue;
            }

            if (NativeSharedCallRecovery.Find(method, instruction, candidates, inputs) is { } canonical)
            {
                NativeSharedCallRecovery.Bind(instruction, canonical);
                NativeSharedCallRecovery.NormalizeProvenDwordReturn(method, instruction, candidates, canonical, inputs!);
                changed = true;
                continue;
            }

            // e.g. string.Equals and string.op_Equality, identical params, instance type, and bodies are shared
            // we can't differentiate which is being called but it doesn't matter
            if (AreInterchangeable(candidates)
                && (method.AppContext.Binary is not LibCpp2IL.PE.PE { is32Bit: false }
                    || NativeSharedCallRecovery.MethodInfoNotRead(candidates[0], inputs)))
            {
                var preferred = PreferredOf(candidates);
                if (NativeSharedCallRecovery.HasAllManagedOperands(instruction, preferred))
                {
                    NativeSharedCallRecovery.Bind(instruction, preferred);
                    changed = true;
                    continue;
                }
            }

            // A zero-argument static alias in this exact caller type does not
            // introduce another type initializer. All aliases must share the
            // same return signature and an independently unused MethodInfo.
            if (!instruction.IsVirtualCall && !instruction.HasNativeReturnBuffer && !instruction.IsNonReturning
                && BooleanResultUsedNarrowly(instruction)
                && candidates.All(candidate => candidate.IsStatic && candidate.Parameters.Count == 0
                    && candidate.GenericParameters.Count == 0 && candidate.DeclaringType?.GenericParameters.Count == 0
                    && !candidate.IsAbstract && candidate.Name is not (".ctor" or ".cctor")
                    && (candidate.Attributes & MethodAttributes.PinvokeImpl) == 0 && candidate.UnderlyingPointer == target.UnsignedValue
                    && ReferenceEquals(candidate.ReturnType, method.AppContext.SystemTypes.SystemBooleanType))
                && candidates.Where(candidate => ReferenceEquals(candidate.DeclaringType, method.DeclaringType)).ToArray() is [var ownAlias]
                && ownAlias.DeclaringType!.Definition?.HasCctor != true && !ownAlias.DeclaringType.Methods.Any(candidate => candidate.Name == ".cctor")
                && NativeSharedCallRecovery.MethodInfoNotRead(ownAlias, inputs)
                && NativeSharedCallRecovery.HasAllManagedOperands(instruction, ownAlias))
            {
                NativeSharedCallRecovery.Bind(instruction, ownAlias);
                changed = true;
                continue;
            }

            if (GetReceiver(instruction) is not { Type: { } receiverType } receiver)
                continue;

            // Windows value-type this is a managed address. Its element type
            // selects the exact owner among otherwise identical native bodies.
            var addressedValue = receiverType is ByRefTypeAnalysisContext { ElementType.IsValueType: true };
            if (addressedValue) receiverType = ((ByRefTypeAnalysisContext)receiverType).ElementType;

            // Prefer picking base ctor if we are a ctor
            var callerIsCtor = method.Name == ".ctor" && receiver.IsThis;

            // Handle methods with shared bodies
            var match = default(MethodAnalysisContext);

            for (var type = receiverType; type != null && match == null; type = NextBaseType(type, method.AppContext))
            {
                var matches = candidates.Where(c => !c.IsStatic && IsSameType(c.DeclaringType, type)).ToList();

                if (matches.Count > 1 && callerIsCtor)
                    matches = matches.Where(c => c.Name == ".ctor").ToList();

                if (matches.Count > 1)
                    break;

                match = matches.SingleOrDefault();
            }

            if (match == null || addressedValue && !NativeSharedCallRecovery.MethodInfoNotRead(match, inputs))
                continue;

            instruction.SetOperand(0, match);
            match.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, match);
            changed = true;
        }

        return changed;

        bool BooleanResultUsedNarrowly(Instruction call)
        {
            if (call.OpCode == OpCode.CallVoid) return true;
            if (call.Destination is not LocalVariable result) return false;
            var seen = new HashSet<LocalVariable>();
            return OnlyLowByte(result);
            bool OnlyLowByte(LocalVariable value)
            {
                if (!seen.Add(value)) return false;
                foreach (var use in method.ControlFlowGraph!.Instructions)
                {
                    if (ReferenceEquals(use, call) || !use.SourcesAndConstants.Any(operand => Instruction.EnumerateOperandLocals(operand).Contains(value))) continue;
                    if (use is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable source] } && ReferenceEquals(source, value))
                    { if (!OnlyLowByte(copy)) return false; }
                    else if (use is { OpCode: OpCode.IntegerExtract, Operands: [_, LocalVariable extractedSource, Immediate { Value: > 0 and <= 8 }, Immediate { Value: 0 }, Immediate] }
                        && ReferenceEquals(extractedSource, value)) { }
                    else if (use is { OpCode: OpCode.IntegerTestFlag or OpCode.IntegerCompareFlag,
                                 Operands: [_, _, _, Immediate { Value: 8 }, Immediate] }) { }
                    else return false;
                }
                return true;
            }
        }

        static TypeAnalysisContext? NextBaseType(TypeAnalysisContext type, ApplicationAnalysisContext app)
        {
            if (type.BaseType != null) return type.BaseType;
            if (type is SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext)
                return app.AssembliesByName.TryGetValue("mscorlib", out var corlib)
                    ? corlib.GetTypeByFullName("System.Array")
                    : null;
            return null;
        }
    }

    private static bool AreInterchangeable(List<MethodAnalysisContext> candidates)
    {
        var first = candidates[0];

        return candidates.All(c => c.IsStatic == first.IsStatic
            && ReferenceEquals(c.DeclaringType, first.DeclaringType)
            && ReferenceEquals(c.ReturnType, first.ReturnType)
            && c.Parameters.Count == first.Parameters.Count
            && SameParameterTypes(c, first));
    }

    private static bool SameParameterTypes(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        for (var i = 0; i < a.Parameters.Count; i++)
        {
            if (!ReferenceEquals(a.Parameters[i].ParameterType, b.Parameters[i].ParameterType))
                return false;
        }

        return true;
    }

    // Prefer operators if possible
    private static MethodAnalysisContext PreferredOf(List<MethodAnalysisContext> candidates) =>
        candidates.FirstOrDefault(c => c.Name.StartsWith("op_")) ?? candidates[0];

    // The receiver ('this') of a call is the first integer-slot argument: operand 1 for CallVoid
    // (after the target), operand 2 for Call (after the target and the return value).
    // A value type receiver is passed byref, so it arrives as an AddressOf over the local.
    private static LocalVariable? GetReceiver(Instruction call)
    {
        var index = call.OpCode == OpCode.CallVoid ? 1 : 2;

        return index < call.Operands.Count
            ? call.Operands[index] switch
            {
                LocalVariable local => local,
                AddressOf { Target: LocalVariable addressed } => addressed,
                _ => null
            }
            : null;
    }

    // Concrete generic method contexts build their declaring type fresh rather than via the
    // GetOrCreate cache, so generic instances also need comparing structurally.
    // TODO Fix this, concrete generic methods should use GetOrCreate
    internal static bool IsSameType(TypeAnalysisContext? a, TypeAnalysisContext? b)
    {
        if (ReferenceEquals(a, b))
            return true;

        if (a is not GenericInstanceTypeAnalysisContext leftInstance
            || b is not GenericInstanceTypeAnalysisContext rightInstance
            || !ReferenceEquals(leftInstance.GenericType, rightInstance.GenericType)
            || leftInstance.GenericArguments.Count != rightInstance.GenericArguments.Count)
            return false;

        for (var i = 0; i < leftInstance.GenericArguments.Count; i++)
        {
            if (!IsSameType(leftInstance.GenericArguments[i], rightInstance.GenericArguments[i]))
                return false;
        }

        return true;
    }

    /// <summary>
    /// Resolves any Call (theoretically should always be a CallVoid) target directly after a Newobj to a constructor call.
    /// </summary>
    public static bool ResolveConstructorCalls(MethodAnalysisContext method)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable definition)
                definitions[definition] = instruction;

        var changed = false;

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate callTarget)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(callTarget.UnsignedValue, out var candidates))
                continue;

            if (GetReceiver(instruction) is not { } receiver || AllocatedType(receiver, definitions) is not { } allocatedType)
                continue;

            var constructor = candidates.FirstOrDefault(c => !c.IsStatic && c.Name == ".ctor" && ReferenceEquals(c.DeclaringType, allocatedType))
                              ?? FindConstructorForSharedBody(allocatedType, candidates);
            if (constructor == null)
                continue;

            instruction.SetOperand(0, constructor);
            constructor.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, constructor);
            changed = true;
        }

        return changed;
    }

    private static MethodAnalysisContext? FindConstructorForSharedBody(TypeAnalysisContext allocatedType, List<MethodAnalysisContext> candidates)
    {
        var candidateParamCounts = new HashSet<int>(candidates
            .Where(c => c is { IsStatic: false, Name: ".ctor" })
            .Select(c => c.Parameters.Count));

        if (candidateParamCounts.Count == 0)
            return null;

        var definition = allocatedType is GenericInstanceTypeAnalysisContext genericInstance ? genericInstance.GenericType : allocatedType;
        var matches = definition.Methods
            .Where(m => m is { IsStatic: false, Name: ".ctor" } && candidateParamCounts.Contains(m.Parameters.Count))
            .ToList();

        if (matches is not [{ } match])
            return null;

        return allocatedType is GenericInstanceTypeAnalysisContext instance
            ? new ConcreteGenericMethodAnalysisContext(match, instance.GenericArguments, [])
            : match;
    }

    // Follow SSA copies from a local back to the Newobj that produced the value
    private static TypeAnalysisContext? AllocatedType(LocalVariable local, Dictionary<LocalVariable, Instruction> definitions)
    {
        var visited = new HashSet<LocalVariable>();

        while (visited.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            switch (definition.OpCode)
            {
                case OpCode.Newobj:
                    return (definition.Operands[0] as LocalVariable)?.Type;
                case OpCode.Move when definition.Operands[1] is LocalVariable source:
                    local = source;
                    continue;
            }

            break;
        }

        return null;
    }

    /// <summary>
    /// Resolves calls whose address maps to more than one method by reading the runtime
    /// <c>MethodInfo*</c> the caller passes in, if there is one.
    /// </summary>
    public static bool ResolveCallsViaMethodInfo(MethodAnalysisContext method)
    {
        var changed = NativeGenericMethodCallRecovery.Run(method);

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is not Immediate target || target.UnsignedValue == 0)
                //Already resolved
                continue;

            if (GetMethodInfoArgument(instruction) is not { RepresentedMethod: { } representedMethod })
                //No MethodInfo to work with
                continue;

            if (NativeGenericMethodCallRecovery.IsSupported(method.AppContext) && representedMethod is ConcreteGenericMethodAnalysisContext)
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            var hiddenParamIndex = firstArg
                + (representedMethod.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(representedMethod) == true ? 1 : 0)
                + (representedMethod.IsStatic ? 0 : 1) + representedMethod.Parameters.Count;

            if (hiddenParamIndex >= instruction.Operands.Count
                || AsMethodInfo(instruction.Operands[hiddenParamIndex]) is not { } hiddenMethodInfo
                || !ReferenceEquals(hiddenMethodInfo.RepresentedMethod, representedMethod))
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates))
            {
                // A MethodInfo argument can also be data for an unrelated native
                // helper. Its position establishes the ABI, not the callee.
                // A concrete specification's registered pointer is independent
                // evidence, even when the address map has no entry for it.
                if (representedMethod.UnderlyingPointer != target.UnsignedValue)
                    continue;

                instruction.SetOperand(0, representedMethod);
                representedMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, representedMethod);
                changed = true;
                continue;
            }

            if (candidates.Count < 2)
                continue;

            //Try to actually match on the method name so we don't just replace a call with something else.
            var representedBase = BaseMethodOf(representedMethod);
            if (!candidates.Any(candidate => ReferenceEquals(BaseMethodOf(candidate), representedBase)))
                continue;

            instruction.SetOperand(0, representedMethod);
            representedMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, representedMethod);
            changed = true;
        }

        return changed;
    }

    // Offset of Il2CppClass::vtable, VirtualInvokeData entries of {methodPtr, MethodInfo*}.
    // TODO this is almost certainly not correct on every version
    internal const long VTableOffset64 = 0x138;
    internal const long VTableOffset32 = 0xC0;
    
    // Resolves virtual dispatch through <c>[klass + vtableOffset + slot * sizeof(VirtualInvokeData)]</c>
    // as long as the klass local's represented type is known.
    public static bool ResolveVirtualCalls(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var vtableOffset = Il2CppRuntimeOffsets.ClassVTable(method.AppContext);
        var invokeDataSize = 2L * pointerSize;
        var changed = false;

        var loads = new Dictionary<LocalVariable, MemoryOperand>();
        var copies = new Dictionary<LocalVariable, LocalVariable>();
        var addOffsets = new Dictionary<LocalVariable, (LocalVariable Base, long Offset)>();
        var phis = new Dictionary<LocalVariable, Instruction>();
        var lookupReads = new Dictionary<LocalVariable, List<(Instruction Instruction, MemoryOperand Load)>>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable source] })
                copies[copy] = source;
            else if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable addDst, LocalVariable addSrc, Immediate addImm] })
                addOffsets[addDst] = (addSrc, addImm.Value);
            else if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable addDst2, Immediate addImm2, LocalVariable addSrc2] })
                addOffsets[addDst2] = (addSrc2, addImm2.Value);
            else if (instruction is { OpCode: OpCode.Phi, Operands: [LocalVariable phiDst, ..] })
                phis[phiDst] = instruction;
            if (instruction.OpCode == OpCode.Move
                && instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is MemoryOperand { Index: null, Scale: 0 } load)
            {
                loads[destination] = load;
            }
        }
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.OpCode == OpCode.Move
                && instruction.Operands[0] is LocalVariable
                && instruction.Operands[1] is MemoryOperand { Index: null, Scale: 0 } load
                && NormalizeSlotLoad(load) is var (normBase, normAddend))
            {
                var normalized = ReferenceEquals(normBase, load.Base) && normAddend == load.Addend
                    ? load
                    : load with { Base = normBase, Addend = normAddend };
                if (!lookupReads.TryGetValue(normBase, out var entries))
                    lookupReads[normBase] = entries = [];
                entries.Add((instruction, normalized));
            }
        }

        foreach (var (block, instruction) in method.ControlFlowGraph.Blocks
                     .SelectMany(block => block.Instructions.ToArray().Select(instruction => (block, instruction))))
        {
            if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                continue;
            var tail = instruction.OpCode == OpCode.IndirectJump;

            if (SlotLoad(instruction.Operands[0]) is not { } rawTarget
                || NormalizeSlotLoad(rawTarget) is not var (klassLocal, targetAddend)
                || klassLocal is not { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } receiverType } })
                continue;

            var target = ReferenceEquals(klassLocal, rawTarget.Base) && targetAddend == rawTarget.Addend
                ? rawTarget
                : rawTarget with { Base = klassLocal, Addend = targetAddend };

            // A table for a constant class, or a table read from a different
            // object, is not virtual dispatch on this receiver.
            if (ResolveKlassReceiver(klassLocal, new HashSet<LocalVariable>()) is not { } originalReceiver)
                continue;

            var offset = target.Addend - vtableOffset;
            if (offset < 0 || offset % invokeDataSize != 0)
                continue;

            var slot = (int)(offset / invokeDataSize);
            if (ResolveVTableSlot(method.AppContext, receiverType, slot) is not { } resolved)
            {
                if (tail && TryUnmergePhiVirtualTailDispatch(method, block, instruction, klassLocal, originalReceiver, target, slot, lookupReads, pointerSize))
                {
                    changed = true;
                    break;
                }
                continue;
            }
            var convention = resolved.AppContext.InstructionSet.CallingConventionResolver;
            var returnsViaBuffer = convention != null
                && convention.ReturnsViaHiddenBuffer(resolved)
                && convention.HiddenReturnBufferRegister(resolved) != null;
            var thisSlotOffset = returnsViaBuffer ? 1 : 0;

            if (instruction.Operands.Count <= 2 + thisSlotOffset
                || instruction.Operands[2 + thisSlotOffset] is not LocalVariable callReceiver
                || !ReferenceEquals(CopyOrigin(originalReceiver), CopyOrigin(callReceiver)))
                continue;

            if (tail && (resolved.IsStatic || !resolved.IsVirtual || resolved.GenericParameters.Count != 0
                || convention == null || returnsViaBuffer
                || !convention.HasRawArgumentLayout(instruction, method.AppContext)
                || !convention.HasCompleteRawArguments(instruction, resolved)
                    && !convention.ResolveForManaged(resolved).Take(resolved.Parameters.Count + 1).All(argument => argument is Register)
                || !method.IsVoid && (resolved.IsVoid || resolved.ReturnType.FullName != method.ReturnType.FullName)))
                continue;

            var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;

            // The native VirtualInvokeData entry is now represented by a managed
            // dispatch. Mark its pointer and MethodInfo reads, before argument
            // remapping discards hidden native arguments.
            if (lookupReads.TryGetValue(klassLocal, out var reads))
                foreach (var (lookup, entry) in reads)
                    if (entry.Addend == target.Addend || entry.Addend == target.Addend + pointerSize)
                        lookup.IsRuntimeDispatchLookup = true;

            // An indirect JMP never defines its stale RAX operand. Give the
            // actual callee result its own local, including XMM0 float returns.
            LocalVariable? tailResult = null;
            if (tail)
            {
                tailResult = resolved.IsVoid ? null : new LocalVariable("virtualTailCallResult",
                    convention!.ReturnRegister(resolved), resolved.ReturnType);
                if (tailResult != null) method.Locals.Add(tailResult);
                instruction.SetOperands([instruction.Operands[0], tailResult ?? (IOperand)new Immediate(0), ..instruction.Operands.Skip(2)]);
            }
            var rawBufferOp = returnsViaBuffer ? instruction.Operands[2] : null;
            instruction.OpCode = OpCode.Call;
            instruction.IsVirtualCall = true;
            instruction.SetOperand(0, resolved);
            convention?.RemapRawArguments(instruction, resolved);
            if (returnsViaBuffer && rawBufferOp != null)
            {
                convention!.AddNativeReturnBuffer(instruction, resolved);
                instruction.SetOperand(instruction.Operands.Count - 1, rawBufferOp);
            }

            // the MethodInfo field is also the same method, name it, for cleanliness and so it can
            // serve as a hidden final parameter if needed
            for (var i = 1; i < instruction.Operands.Count && assembly != null; i++)
            {
                if (SlotLoad(instruction.Operands[i]) is { } methodInfoLoad
                    && NormalizeSlotLoad(methodInfoLoad) is var (miBase, miAddend)
                    && ReferenceEquals(miBase, klassLocal)
                    && miAddend == target.Addend + pointerSize)
                    instruction.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            }

            if (tail)
            {
                if (resolved.IsVoid)
                {
                    instruction.OpCode = OpCode.CallVoid;
                    instruction.RemoveOperandAt(1);
                }
                block.Instructions.Insert(block.Instructions.IndexOf(instruction) + 1,
                    new Instruction(instruction.Index, OpCode.Return, method.IsVoid ? [] : [tailResult!]));
                block.CalculateBlockType();
            }

            changed = true;
        }

        return changed;

        MemoryOperand? SlotLoad(IOperand operand) => operand switch
        {
            MemoryOperand { Index: null, Scale: 0 } inlined => inlined,
            LocalVariable local when loads.TryGetValue(local, out var load) => load,
            _ => null
        };

        (LocalVariable Base, long EffectiveAddend)? NormalizeSlotLoad(MemoryOperand mem)
        {
            if (mem.Index != null || mem.Scale != 0 || mem.Base is not LocalVariable cur)
                return null;
            var total = mem.Addend;
            var visited = new HashSet<LocalVariable>();
            while (visited.Add(cur))
            {
                if (copies.TryGetValue(cur, out var src))
                {
                    cur = src;
                    continue;
                }
                if (addOffsets.TryGetValue(cur, out var add))
                {
                    try { total = checked(total + add.Offset); }
                    catch (System.OverflowException) { return null; }
                    cur = add.Base;
                    continue;
                }
                break;
            }
            return (cur, total);
        }

        LocalVariable? ResolveKlassReceiver(LocalVariable klassLocal, HashSet<LocalVariable> visited)
        {
            var origin = CopyOrigin(klassLocal);
            if (!visited.Add(origin)) return null;
            if (SlotLoad(origin) is { Addend: 0, Index: null, Scale: 0, Base: LocalVariable directReceiver })
                return CopyOrigin(directReceiver);
            if (phis.TryGetValue(origin, out var phi) && phi.Operands.Count > 1)
            {
                LocalVariable? unified = null;
                foreach (var incoming in phi.Operands.Skip(1))
                {
                    if (incoming is not LocalVariable incLocal) return null;
                    if (ReferenceEquals(CopyOrigin(incLocal), origin)) continue;
                    var armReceiver = ResolveKlassReceiver(incLocal, new HashSet<LocalVariable>(visited));
                    if (armReceiver == null) return null;
                    if (unified == null) unified = armReceiver;
                    else if (!ReferenceEquals(unified, armReceiver)) return null;
                }
                return unified;
            }
            return null;
        }

        LocalVariable CopyOrigin(LocalVariable local)
        {
            var visited = new HashSet<LocalVariable>();
            while (visited.Add(local) && copies.TryGetValue(local, out var source))
                local = source;
            return local;
        }
    }

    // Tail-unmerges CRTP / Phi-merged virtual tail jumps (e.g. switch cases returning distinct
    // `SingletonMonoUI<A>`, `SingletonMonoUI<B>` widened by CommonManagedBaseType to `MonoBehaviour`,
    // then jumping through a shared vtable slot defined on `SingletonMonoUI<T>`).
    private static bool TryUnmergePhiVirtualTailDispatch(
        MethodAnalysisContext method,
        Block dispatchBlock,
        Instruction tailJump,
        LocalVariable klassLocal,
        LocalVariable originalReceiver,
        MemoryOperand targetMem,
        int slot,
        Dictionary<LocalVariable, List<(Instruction, MemoryOperand)>> lookupReads,
        int pointerSize)
    {
        var cfg = method.ControlFlowGraph!;
        if (dispatchBlock.Instructions.Count == 0 || !ReferenceEquals(dispatchBlock.Instructions[^1], tailJump))
            return false;
        if (dispatchBlock.Successors.Count != 1 || dispatchBlock.Successors[0] != cfg.ExitBlock)
            return false;
        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        if (convention == null || !convention.HasRawArgumentLayout(tailJump, method.AppContext))
            return false;

        var definitions = MetadataValueProof.Definitions(cfg.Instructions);

        // Locate the Phi defining `originalReceiver`, either in `dispatchBlock` itself or in a single
        // preceding pure null-check block (`if (phi == null) goto nreBlock; else goto dispatchBlock;`).
        Block? nullCheckBlock = null;
        Block? nreBlock = null;
        var phiBlock = dispatchBlock;
        if (!definitions.TryGetValue(originalReceiver, out var phiDef) || phiDef.OpCode != OpCode.Phi)
            return false;
        var actualPhiBlock = cfg.FindBlockByInstruction(phiDef);
        if (actualPhiBlock == null) return false;
        if (actualPhiBlock != dispatchBlock)
        {
            if (dispatchBlock.Predecessors.Count != 1 || dispatchBlock.Predecessors[0] != actualPhiBlock)
                return false;
            if (actualPhiBlock.Successors.Count != 2) return false;
            var otherSucc = actualPhiBlock.Successors.Single(s => s != dispatchBlock);
            foreach (var ci in actualPhiBlock.Instructions)
            {
                if (ci.OpCode is OpCode.Phi or OpCode.Nop or OpCode.Not or OpCode.ConditionalJump or OpCode.IntegerTestFlag or OpCode.IntegerCompareFlag or OpCode.CheckEqual or OpCode.CheckNotEqual)
                    continue;
                if (ci is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate] })
                    continue;
                return false;
            }
            nullCheckBlock = actualPhiBlock;
            nreBlock = otherSucc;
            phiBlock = actualPhiBlock;
        }

        var predCount = phiBlock.Predecessors.Count;
        if (predCount < 2 || phiDef.Operands.Count != predCount + 1)
            return false;

        foreach (var di in dispatchBlock.Instructions)
        {
            if (ReferenceEquals(di, tailJump) || di.OpCode is OpCode.Phi or OpCode.Nop) continue;
            if (di is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate] }) continue;
            if (di is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Index: null, Scale: 0 } dm] })
            {
                if (ReferenceEquals(dm.Base, originalReceiver) && dm.Addend == 0) continue;
                if (ReferenceEquals(dm.Base, klassLocal) && (dm.Addend == targetMem.Addend || dm.Addend == targetMem.Addend + pointerSize)) continue;
            }
            return false;
        }

        var armTargets = new List<(Block Pred, LocalVariable ArmLocal, MethodAnalysisContext Resolved)>(predCount);
        for (var p = 0; p < predCount; p++)
        {
            var pred = phiBlock.Predecessors[p];
            if (pred.Successors.Count != 1 || pred.Successors[0] != phiBlock)
                return false;
            if (phiDef.Operands[p + 1] is not LocalVariable { Type: { } armType } armLocal)
                return false;
            if (ResolveVTableSlot(method.AppContext, armType, slot) is not { } armMethod)
                return false;
            if (armMethod.IsStatic || !armMethod.IsVirtual || armMethod.GenericParameters.Count != 0
                || convention.ReturnsViaHiddenBuffer(armMethod)
                || (!convention.HasCompleteRawArguments(tailJump, armMethod)
                    && !convention.ResolveForManaged(armMethod).Take(armMethod.Parameters.Count + 1).All(a => a is Register))
                || (!method.IsVoid && (armMethod.IsVoid || armMethod.ReturnType.FullName != method.ReturnType.FullName)))
                return false;
            armTargets.Add((pred, armLocal, armMethod));
        }

        var phisInPhiBlock = phiBlock.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Destination is LocalVariable).ToList();

        foreach (var (pred, armLocal, armMethod) in armTargets)
        {
            var pIdx = phiBlock.Predecessors.IndexOf(pred);
            var subMap = new Dictionary<LocalVariable, IOperand>();
            foreach (var phi in phisInPhiBlock)
                if (phi.Destination is LocalVariable pd && 1 + pIdx < phi.Operands.Count)
                    subMap[pd] = phi.Operands[1 + pIdx];
            subMap[originalReceiver] = armLocal;

            if (pred.Instructions.Count > 0 && pred.Instructions[^1].OpCode == OpCode.Jump)
                pred.Instructions.RemoveAt(pred.Instructions.Count - 1);

            pred.Successors.Remove(phiBlock);
            phiBlock.Predecessors.Remove(pred);

            var callHost = pred;
            if (nullCheckBlock != null && nreBlock != null)
            {
                var checkBlock = pred;
                var armCallBlock = new Block();
                cfg.Blocks.Add(armCallBlock);
                var cmpLocal = new LocalVariable($"vtailNull_{pred.ID}", new Register(null, $"TEMP_VTAIL_NULL_{pred.ID}"), method.AppContext.SystemTypes.SystemBooleanType);
                method.Locals.Add(cmpLocal);
                checkBlock.Instructions.Add(new Instruction(tailJump.Index, OpCode.CheckEqual, cmpLocal, armLocal, new Immediate(0)));
                checkBlock.Instructions.Add(new Instruction(tailJump.Index, OpCode.ConditionalJump, nreBlock, cmpLocal));
                checkBlock.Successors.Add(nreBlock);
                if (!nreBlock.Predecessors.Contains(checkBlock)) nreBlock.Predecessors.Add(checkBlock);
                checkBlock.Successors.Add(armCallBlock);
                armCallBlock.Predecessors.Add(checkBlock);
                checkBlock.CalculateBlockType();
                callHost = armCallBlock;
            }

            LocalVariable? tailResult = armMethod.IsVoid ? null
                : new LocalVariable($"virtualTailCallResult_{pred.ID}", convention.ReturnRegister(armMethod), armMethod.ReturnType);
            if (tailResult != null) method.Locals.Add(tailResult);

            var clonedOps = new List<IOperand> { armMethod, tailResult ?? (IOperand)new Immediate(0) };
            for (var oi = 2; oi < tailJump.Operands.Count; oi++)
            {
                var op = tailJump.Operands[oi];
                if (op is LocalVariable lv && subMap.TryGetValue(lv, out var mapped))
                    op = mapped;
                clonedOps.Add(op);
            }
            var newCall = new Instruction(tailJump.Index, OpCode.Call, clonedOps)
            {
                IsVirtualCall = true,
                NativeArgumentRegisters = tailJump.NativeArgumentRegisters?.ToList(),
                NativeStackArgumentOffsets = tailJump.NativeStackArgumentOffsets?.ToList(),
                NativeStackArgumentWidths = tailJump.NativeStackArgumentWidths?.ToList(),
            };
            convention.RemapRawArguments(newCall, armMethod);
            if (armMethod.IsVoid)
            {
                newCall.OpCode = OpCode.CallVoid;
                newCall.RemoveOperandAt(1);
            }
            callHost.Instructions.Add(newCall);
            callHost.Instructions.Add(new Instruction(tailJump.Index, OpCode.Return, method.IsVoid ? [] : [tailResult!]));
            callHost.Successors.Add(cfg.ExitBlock);
            if (!cfg.ExitBlock.Predecessors.Contains(callHost)) cfg.ExitBlock.Predecessors.Add(callHost);
            callHost.CalculateBlockType();
        }

        cfg.RemoveUnreachableBlocks();
        return true;
    }

    public static void RemoveUnusedVirtualDispatchLookups(MethodAnalysisContext method)
    {
        // Dead aliases of native pointer values must disappear before testing
        // whether the proven lookup results themselves are still observed.
        DeadCodeEliminator.Run(method);
        var instructions = method.ControlFlowGraph!.Instructions;
        var uses = new Dictionary<LocalVariable, int>();
        void CountReads(Instruction instruction, int delta)
        {
            foreach (var operand in instruction.Operands)
            {
                if (operand is LocalVariable local && ReferenceEquals(local, instruction.Destination))
                    continue;
                foreach (var read in KeyFunctionRecovery.ReadLocals(operand))
                    uses[read] = (uses.TryGetValue(read, out var count) ? count : 0) + delta;
            }
        }
        foreach (var instruction in instructions)
            CountReads(instruction, 1);
        foreach (var lookup in instructions)
            if (lookup.IsRuntimeDispatchLookup && lookup is { OpCode: OpCode.Move or OpCode.IntegerInsert, Destination: LocalVariable destination }
                && (!uses.TryGetValue(destination, out var count) || count == 0))
            {
                CountReads(lookup, -1);
                lookup.OpCode = OpCode.Nop;
                lookup.SetOperands();
            }
        DeadCodeEliminator.Run(method);
        uses.Clear();
        foreach (var instruction in instructions)
            CountReads(instruction, 1);
        foreach (var header in instructions)
            if (header is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: RuntimeClassTypeAnalysisContext } klass,
                    MemoryOperand { Base: LocalVariable { Type: { IsValueType: false } receiverType } receiver, Index: null, Scale: 0, Addend: 0 }] }
                && receiverType is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
                    or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                    or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext)
                && (!uses.TryGetValue(klass, out var count) || count == 0))
            {
                header.OpCode = OpCode.NullCheck;
                header.SetOperands(receiver);
            }
    }

    internal static MethodAnalysisContext? ResolveVTableSlot(ApplicationAnalysisContext appContext, TypeAnalysisContext type, int slot)
    {
        var definition = (type as GenericInstanceTypeAnalysisContext)?.GenericType.Definition ?? type.Definition;

        if (definition == null || slot < 0 || slot >= definition.VtableCount)
            return null;

        if (appContext.ResolveContextForMethod(definition.VTable[slot]) is { } implementation)
        {
            if (implementation.DeclaringType is { GenericParameters.Count: > 0 } openDecl
                && implementation is not ConcreteGenericMethodAnalysisContext)
            {
                for (var cur = type; cur != null; cur = cur.BaseType)
                {
                    if (cur is GenericInstanceTypeAnalysisContext closedBase && ReferenceEquals(closedBase.GenericType, openDecl))
                        return new ConcreteGenericMethodAnalysisContext(implementation, closedBase.GenericArguments, []);
                }
                return null;
            }
            return implementation;
        }

        // an abstract method has no implementation, try to resolve it
        for (var declarer = type; declarer != null; declarer = BaseTypeOf(declarer))
        {
            var declDef = declarer is GenericInstanceTypeAnalysisContext g ? g.GenericType : declarer;
            if (declDef.Methods.FirstOrDefault(m => m.Definition?.slot == slot) is { } declaration)
            {
                return declarer is GenericInstanceTypeAnalysisContext closedDecl
                    ? new ConcreteGenericMethodAnalysisContext(declaration, closedDecl.GenericArguments, [])
                    : declaration;
            }
        }

        return null;
    }

    private static TypeAnalysisContext? BaseTypeOf(TypeAnalysisContext type) =>
        type is GenericInstanceTypeAnalysisContext generic
            ? generic.BaseType ?? generic.GenericType.BaseType
            : type.BaseType;

    private static MethodAnalysisContext BaseMethodOf(MethodAnalysisContext method) =>
        method is ConcreteGenericMethodAnalysisContext { BaseMethodContext: { } baseMethod } ? baseMethod : method;

    private static RuntimeMethodInfoAnalysisContext? GetMethodInfoArgument(Instruction call)
    {
        var firstArg = call.OpCode == OpCode.CallVoid ? 1 : 2;

        for (var i = call.Operands.Count - 1; i >= firstArg; i--)
        {
            if (AsMethodInfo(call.Operands[i]) is { } methodInfo)
                return methodInfo;
        }

        return null;
    }

    private static RuntimeMethodInfoAnalysisContext? AsMethodInfo(IOperand operand) =>
        operand switch
        {
            RuntimeMethodInfoAnalysisContext methodInfo => methodInfo,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext methodInfoLocal } => methodInfoLocal,
            _ => null
        };

    private static void HandleKeyFunction(ApplicationAnalysisContext appContext, Instruction instruction, ulong target, BaseKeyFunctionAddresses kFA)
    {
        // The thunk finder also returns wrappers that call Raise after other work.
        // Such a wrapper is not a pure raise of the caller's original argument.
        if (target == kFA.il2cpp_codegen_raise_exception && target != kFA.il2cpp_raise_exception
            && target != kFA.il2cpp_vm_exception_raise && !ThrowHelperRecovery.IsExceptionRaiser(appContext, target))
            return;
        var method = "";
        if (target == kFA.il2cpp_codegen_initialize_method || target == kFA.il2cpp_codegen_initialize_runtime_metadata)
        {
            if (appContext.MetadataVersion < 27)
            {
                method = nameof(kFA.il2cpp_codegen_initialize_method);
            }
            else
            {
                method = nameof(kFA.il2cpp_codegen_initialize_runtime_metadata);
            }
        }
        else
        {
            var pairs = kFA.Pairs.ToList();
            var key = pairs.FirstOrDefault(pair => pair.Value == target).Key;
            if (key == null)
                return;
            method = key;
        }

        if (method != "")
        {
            instruction.SetOperand(0, new StringLiteral(method));
        }
    }

    // Because of il2cpp fields (like cctor_finished_or_no_cctor) [local @ reg+offset] sometimes can't be resolved, but this works for now
    private static void ResolveGetter(MethodAnalysisContext method)
    {
        if (!method.Name.StartsWith("get_"))
            return;

        // Default get: Return [this @ reg+offset]
        var instructions = method.ControlFlowGraph!.Instructions;
        if (instructions.Count == 1)
        {
            var instr = instructions[0];

            if (instr.OpCode != OpCode.Return
                || instr.Operands.Count < 1
                || instr.Operands[0] is not MemoryOperand memory
                || memory.Index != null || memory.Scale != 0
                || memory.Base is not LocalVariable local)
                return;

            var fieldName = $"<{method.Name[4..]}>k__BackingField";

            var field = method.DeclaringType!.Fields.Find(f => f.Name == fieldName);
            if (field == null)
                return;

            instr.SetOperand(0, new FieldReference(field, local, (int)memory.Addend));
        }
    }
}
