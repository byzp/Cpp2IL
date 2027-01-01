using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Recovers proven calls to il2cpp_codegen_initialize_runtime_metadata, its inline
// jump thunk, and outlined call+fence wrappers without removing surrounding
// initialization guards, barriers, or flag publications.
internal static class RuntimeMetadataInitializationRecovery
{
    internal static bool Run(MethodAnalysisContext method, bool latePass = false) =>
        X86RuntimeMetadataProtocol.Get(method.AppContext) is { } protocol && Run(method, protocol, latePass);

    internal static bool Run(MethodAnalysisContext method, X86RuntimeMetadataProtocol.Protocol protocol, bool latePass = false)
    {
        var app = method.AppContext;
        if (app.Binary is not PE { is32Bit: false } pe)
            return false;

        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;
        var definitions = latePass ? null : MetadataValueProof.Definitions(instructions);

        // Count direct uses of every local in the CFG so we know whether a call's result is dead.
        var usersByLocal = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var ins in instructions)
        {
            foreach (var used in DeadCodeEliminator.UsedLocals(ins))
            {
                if (!usersByLocal.TryGetValue(used, out var list))
                    usersByLocal[used] = list = [];
                list.Add(ins);
            }
        }

        var changed = false;
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var call = block.Instructions[i];
                if (!call.IsCall || call.IsVirtualCall || call.IsNonReturning || call.HasNativeReturnBuffer
                    || call.Operands.Count == 0)
                    continue;

                var isTarget = call.Operands[0] switch
                {
                    StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata" } => true,
                    StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata_inline" } => protocol.InlineThunk != 0,
                    Immediate { UnsignedValue: var addr } when addr != 0 && !app.MethodsByAddress.ContainsKey(addr)
                        => addr == protocol.Initializer
                           || protocol.InlineThunk != 0 && addr == protocol.InlineThunk
                           || X86RuntimeMetadataProtocol.IsOutlinedFencedWrapper(app, addr),
                    _ => false,
                };
                if (!isTarget) continue;

                var firstArg = call.OpCode == OpCode.Call ? 2 : 1;
                if (call.Operands.Count <= firstArg) continue;
                if (call.NativeArgumentRegisters is { } registers && (registers.Count == 0 || registers[0] != "rcx")) continue;

                // Only non-faulting extra arguments may be present on the raw call.
                if (call.Operands.Skip(firstArg + 1).Any(DeadCodeEliminator.MayFault))
                    continue;

                var slotAddr = ResolveSlotAddress(call.Operands[firstArg], definitions);
                if (slotAddr is null or 0 || slotAddr.Value % 8 != 0) continue;

                // Registered empty-string slots belong to NativeEmptyStringInitializationRecovery
                // to preserve its zero-ldstr, cache-identity, and bypass-read invariants.
                if (NativeEmptyStringInitializationRecovery.IsSlot(app, slotAddr.Value)) continue;

                if (!pe.TryReadUnrelocatedWritableImageBytes(slotAddr.Value, 8, out var rawSlot)) continue;
                var encoded = BitConverter.ToUInt64(rawSlot, 0);
                if (encoded > uint.MaxValue || (encoded & 1) == 0) continue;

                var usage = MetadataUsage.DecodeMetadataUsage(encoded, slotAddr.Value, app.LibCpp2IlContext);
                if (usage is not { IsValid: true } || !protocol.ProvenKinds.Contains(usage.Type)) continue;

                var resultLocal = call.OpCode == OpCode.Call ? call.Operands[1] as LocalVariable : null;
                var hasUses = resultLocal != null && usersByLocal.TryGetValue(resultLocal, out var directUsers) && directUsers.Count > 0;

                if (!hasUses)
                {
                    // Dead result: any valid metadata decode in protocol.ProvenKinds performs only
                    // idempotent slot publication + full memory barrier, including array/open-generic types.
                    if (!IsDecodableUsage(app, usage)) continue;
                    call.OpCode = OpCode.MemoryBarrier;
                    call.SetOperands();
                    call.NativeArgumentRegisters = null;
                    call.NativeStackArgumentOffsets = null;
                    changed = true;
                    continue;
                }

                if (!TryResolveUsageOperand(app, usage, out var resolvedOperand, out var resultType)) continue;

                // Live result:
                // - StringLiteral produces a managed System.String directly (preserving the barrier).
                // - Runtime metadata pointers (TypeInfo/Type/MethodDef/MethodRef/FieldInfo) are only
                //   materialized when every transitive consumer is a recognized managed metadata consumer,
                //   so unproven native calls never regress from Partial to Failed.
                if (usage.Type == MetadataUsageType.StringLiteral)
                {
                    if (resultLocal!.Type != null && resultLocal.Type.FullName != "System.String") continue;
                    block.Instructions.Insert(i, new Instruction(call.Index, OpCode.MemoryBarrier));
                    i++;
                    call.OpCode = OpCode.Move;
                    call.SetOperands(resultLocal, resolvedOperand!);
                    call.NativeArgumentRegisters = null;
                    call.NativeStackArgumentOffsets = null;
                    resultLocal.Type = app.SystemTypes.SystemStringType;
                    changed = true;
                    continue;
                }

                if (!latePass && AllConsumersAreManagedMetadataUses(resultLocal!, usage.Type, usersByLocal, method.AppContext,
                        resolvedOperand as RuntimeMethodInfoAnalysisContext))
                {
                    block.Instructions.Insert(i, new Instruction(call.Index, OpCode.MemoryBarrier));
                    i++;
                    call.OpCode = OpCode.Move;
                    call.SetOperands(resultLocal!, resolvedOperand!);
                    call.NativeArgumentRegisters = null;
                    call.NativeStackArgumentOffsets = null;
                    if (resultType != null && resultLocal!.Type == null)
                        resultLocal.Type = resultType;
                    changed = true;
                }
            }
        }

        return changed;
    }

    private static ulong? ResolveSlotAddress(IOperand operand, Dictionary<LocalVariable, Instruction>? definitions)
    {
        if (operand is Immediate direct) return direct.UnsignedValue;
        if (definitions == null || operand is not LocalVariable local) return null;
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            if (src is Immediate imm) return imm.UnsignedValue;
            if (src is LocalVariable next) { local = next; continue; }
            return null;
        }
        return null;
    }

    private static bool IsDecodableUsage(ApplicationAnalysisContext app, MetadataUsage usage) => usage.Type switch
    {
        MetadataUsageType.TypeInfo or MetadataUsageType.Type => app.ResolveIl2CppType(usage.AsType()) != null,
        MetadataUsageType.MethodDef or MetadataUsageType.MethodRef => app.ResolveContextForMethod(usage) != null,
        MetadataUsageType.FieldInfo => usage.AsField() is { } fieldDef && app.ResolveContextForField(fieldDef) != null,
        MetadataUsageType.StringLiteral => true,
        _ => false,
    };

    private static bool IsClosedRuntimeMetadataType(TypeAnalysisContext type) => type switch
    {
        SzArrayTypeAnalysisContext sz => IsClosedRuntimeMetadataType(sz.ElementType),
        ArrayTypeAnalysisContext arr => arr.Rank > 0 && IsClosedRuntimeMetadataType(arr.ElementType),
        _ => MetadataValueProof.IsClosedClassToken(type),
    };

    private static bool TryResolveUsageOperand(ApplicationAnalysisContext app, MetadataUsage usage,
        out IOperand? operand, out TypeAnalysisContext? resultType)
    {
        operand = null;
        resultType = null;
        switch (usage.Type)
        {
            case MetadataUsageType.TypeInfo:
            {
                var represented = app.ResolveIl2CppType(usage.AsType());
                if (represented == null || !IsClosedRuntimeMetadataType(represented)) return false;
                operand = represented;
                resultType = new RuntimeClassTypeAnalysisContext(represented, represented.DeclaringAssembly);
                return true;
            }
            case MetadataUsageType.Type:
            {
                var represented = app.ResolveIl2CppType(usage.AsType());
                if (represented == null || !IsClosedRuntimeMetadataType(represented)) return false;
                var typeMeta = new RuntimeTypeMetadataAnalysisContext(represented, represented.DeclaringAssembly);
                operand = typeMeta;
                resultType = typeMeta;
                return true;
            }
            case MetadataUsageType.MethodDef:
            case MetadataUsageType.MethodRef:
            {
                if (app.ResolveContextForMethod(usage) is not { DeclaringType: { } declType } resolvedMethod) return false;
                var methodMeta = new RuntimeMethodInfoAnalysisContext(resolvedMethod, declType.DeclaringAssembly);
                operand = methodMeta;
                resultType = methodMeta;
                return true;
            }
            case MetadataUsageType.FieldInfo:
            {
                if (app.ResolveContextForField(usage.AsField()) is not { DeclaringType.DeclaringAssembly: { } fieldAsm } resolvedField) return false;
                var fieldMeta = new RuntimeFieldInfoAnalysisContext(resolvedField, fieldAsm);
                operand = fieldMeta;
                resultType = fieldMeta;
                return true;
            }
            case MetadataUsageType.StringLiteral:
            {
                var literal = usage.AsLiteral();
                if (literal == null) return false;
                operand = new StringLiteral(literal);
                resultType = app.SystemTypes.SystemStringType;
                return true;
            }
            default:
                return false;
        }
    }

    private static bool AllConsumersAreManagedMetadataUses(LocalVariable root, MetadataUsageType kind,
        Dictionary<LocalVariable, List<Instruction>> usersByLocal, ApplicationAnalysisContext app,
        RuntimeMethodInfoAnalysisContext? methodInfo)
    {
        var pending = new Queue<LocalVariable>();
        var visited = new HashSet<LocalVariable>();
        pending.Enqueue(root);
        while (pending.Count > 0)
        {
            var local = pending.Dequeue();
            if (!visited.Add(local)) continue;
            if (!usersByLocal.TryGetValue(local, out var uses)) continue;
            foreach (var use in uses)
            {
                if (use is { OpCode: OpCode.Move, Operands: [LocalVariable dest, LocalVariable src] } && ReferenceEquals(src, local))
                {
                    pending.Enqueue(dest);
                    continue;
                }
                if (!IsRecognizedConsumer(use, local, kind, app)
                    && !(kind is MetadataUsageType.MethodDef or MetadataUsageType.MethodRef && methodInfo != null
                        && IsStaticMethodInfoConsumer(use, local, methodInfo.RepresentedMethod))) return false;
            }
        }
        return true;
    }

    // Bootstrap a closed, argument-free generic call from its actual MethodInfo.
    // Its only input must occupy the exact hidden ABI slot and its direct entry
    // must be registered code or a single proven jump to that code. This does
    // not materialize metadata for unknown native observers or argument slots.
    internal static bool IsStaticMethodInfoConsumer(Instruction call, LocalVariable local, MethodAnalysisContext target,
        Func<ulong, ulong, bool>? matches = null)
    {
        var app = target.AppContext;
        if (target is not ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: false } generic
            || !target.IsStatic || target.IsAbstract || target.DeclaringType == null || target.Parameters.Count != 0
            || !MetadataValueProof.IsClosedClassToken(target.DeclaringType)
            || generic.TypeGenericParameters.Concat(generic.MethodGenericParameters).Any(type => !MetadataValueProof.IsClosedClassToken(type))
            || call.OpCode != OpCode.Call || call.IsVirtualCall || call.IsNonReturning || call.HasNativeReturnBuffer
            || call.Operands is not [Immediate { UnsignedValue: not 0 } address, LocalVariable result, ..]
            || app.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention
            || convention.ReturnsViaHiddenBuffer(target) || target.IsVoid || result.Register.Name != convention.ReturnRegister(target).Name
            || call.NativeArgumentRegisters is not { } registers || registers.IndexOf("rcx") is not (>= 0 and var index)
            || registers.Distinct(StringComparer.Ordinal).Count() != registers.Count
            || index + 2 >= call.Operands.Count || !ReferenceEquals(call.Operands[index + 2], local)
            || call.Operands.Where((operand, position) => position != index + 2).Any(operand => Instruction.EnumerateOperandLocals(operand).Contains(local)))
            return false;
        var native = RuntimeGenericMethodResolution.Resolve(generic.BaseMethodContext,
            generic.TypeGenericParameters.ToArray(), generic.MethodGenericParameters.ToArray());
        return native is ConcreteGenericMethodAnalysisContext { NativeEntryRegistration: { GenericVariantPtr: not 0, AdjustorThunkPtr: 0 } }
            && (matches ?? ((entry, destination) => NativeDirectMethodThunks.Matches(app, entry, destination)))(address.UnsignedValue, native.UnderlyingPointer);
    }

    private static bool IsRecognizedConsumer(Instruction ins, LocalVariable local, MetadataUsageType kind, ApplicationAnalysisContext app)
    {
        if (kind == MetadataUsageType.TypeInfo)
        {
            if (ins.OpCode is OpCode.Newobj or OpCode.IsInst or OpCode.CastClass or OpCode.Box or OpCode.NewArr
                && ins.Operands.Count >= 2 && ReferenceEquals(ins.Operands[1], local))
                return true;
            if (ins.OpCode == OpCode.RunClassConstructor && ins.Operands.Count == 1 && ReferenceEquals(ins.Operands[0], local))
                return true;
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable baseLocal, Index: null, Scale: 0 } mem] }
                && ReferenceEquals(baseLocal, local)
                && (mem.Addend == 0xB8 && mem.WidthBits == 64 || mem.Addend == 0xE0 && mem.WidthBits == 32))
                return true;
            if (ins.IsCall && ins.Operands.Count > 0 && ins.Operands[0] is StringLiteral { Value: var keyName }
                && keyName is "il2cpp_object_new" or "il2cpp_vm_object_new" or "il2cpp_codegen_object_new"
                    or "il2cpp_runtime_class_init_actual" or "il2cpp_runtime_class_init_export"
                    or "il2cpp_vm_object_is_inst" or "il2cpp_value_box" or "il2cpp_vm_object_box"
                    or "il2cpp_array_new_specific" or "il2cpp_vm_array_new_specific"
                    or "il2cpp_codegen_array_new" or "SzArrayNew")
                return true;
            return false;
        }

        if (kind == MetadataUsageType.Type)
        {
            if (ins.IsCall && ins.Operands.Count > 0 && ins.Operands[0] is StringLiteral { Value: "il2cpp_type_get_object" or "il2cpp_vm_reflection_get_type_object" })
                return true;
            if (ins.IsCall && ins.Operands.Count > 0 && ins.Operands[0] is MethodAnalysisContext { Name: "GetTypeFromHandle" })
                return true;
            return false;
        }

        if (kind is MetadataUsageType.MethodDef or MetadataUsageType.MethodRef)
        {
            // Resolved managed calls accept trailing hidden MethodInfo* (trimmed by CallArgumentTrimmer)
            // OR parameter 1 (IntPtr) of a delegate constructor.
            if (ins.IsCall && ins.Operands.Count > 0 && ins.Operands[0] is MethodAnalysisContext target)
            {
                var firstArg = ins.OpCode == OpCode.Call ? 2 : 1;
                var managedEnd = firstArg + (target.IsStatic ? 0 : 1) + target.Parameters.Count;
                for (var idx = firstArg; idx < ins.Operands.Count; idx++)
                {
                    if (!ReferenceEquals(ins.Operands[idx], local)) continue;
                    var isTrailingHidden = idx >= managedEnd;
                    var isDelegateCtorMethod = target is { Name: ".ctor", IsStatic: false, DeclaringType.IsDelegate: true }
                        && target.Parameters.Count == 2 && idx == firstArg + 2;
                    if (!isTrailingHidden && !isDelegateCtorMethod) return false;
                }
                return true;
            }
            return false;
        }

        if (kind == MetadataUsageType.FieldInfo)
        {
            if (ins.IsCall && ins.Operands.Count > 0 && ins.Operands[0] is MethodAnalysisContext { Name: "InitializeArray" })
                return true;
            return false;
        }

        return false;
    }
}
