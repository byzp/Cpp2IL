using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

// MethodInfo entry pointers identify a specific method. They are not object
// vtable dispatch and must not introduce callvirt or a different override.
internal static class NativeMethodInfoDispatchRecovery
{
    internal static bool Run(MethodAnalysisContext method, X86RegisterInputs? inputs = null)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.AppContext.InstructionSet is not X86InstructionSet) return false;
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(instruction => instruction.OpCode is OpCode.IndirectCall or OpCode.IndirectJump)) return false;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var homes = cfg.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var dominators = new DominatorInfo(cfg);
        var originMemo = new Dictionary<LocalVariable, RuntimeMethodInfoAnalysisContext?>();
        var changed = false;
        foreach (var call in cfg.Instructions.ToList())
        {
            if (call.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump) || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning) continue;
            var isTail = call.OpCode == OpCode.IndirectJump;
            if (isTail && (!homes.TryGetValue(call, out var tailBlock) || tailBlock.Instructions.Count == 0 || !ReferenceEquals(tailBlock.Instructions[^1], call))) continue;
            if (call.Operands.Count < 2) continue;
            var pointer = call.Operands[0];
            var consumer = call;
            Instruction? load = null;
            var seen = new HashSet<LocalVariable>();
            while (pointer is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] } && Dominates(definition, consumer))
            {
                pointer = source;
                consumer = definition;
                if (source is MemoryOperand) load = definition;
            }
            if (pointer is not MemoryOperand { Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false,
                    SignExtend: false, ClearUpper32: false, IsLocalStorage: false, RequiredAlignment: 0 } memory
                || memory.Addend is not (0 or 8) || Origin(memory.Base, consumer, new HashSet<LocalVariable>()) is not { } info) continue;
            var target = info.RepresentedMethod;
            var isOpenGenericCallInShared = method is OpenGenericSharedMethodAnalysisContext
                && target is ConcreteGenericMethodAnalysisContext openCgm
                && target.DeclaringType != null
                && MetadataValueProof.IsValidClassTokenInMethod(target.DeclaringType, method)
                && openCgm.MethodGenericParameters.All(p => MetadataValueProof.IsValidClassTokenInMethod(p, method));
            if (target.IsAbstract || target.DeclaringType == null || target.GenericParameters.Count != 0) continue;
            if (!isOpenGenericCallInShared
                && (target.UnderlyingPointer == 0
                    || !MetadataValueProof.IsClosedClassToken(target.DeclaringType)
                    || target is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }))
                continue;
            // Ordinary CSharp cannot express a non-virtual call to an
            // overridable method on an arbitrary receiver, except on sealed types (e.g. Delegate.Invoke).
            if (target.IsVirtual && !target.IsFinal && !target.DeclaringType.IsSealed) continue;
            if (!target.IsStatic && target.DeclaringType.IsValueType) continue;
            // 31.1 changes code registration, retaining the same MethodInfo
            // entry fields as 29/31. Later layouts need independent proof.
            if (memory.Addend == 8 && (method.AppContext.MetadataVersion is < 29 or > 31.1f || target.DeclaringType.IsValueType
                || target is ConcreteGenericMethodAnalysisContext { NativeEntryRegistration.AdjustorThunkPtr: not 0 })) continue;

            var convention = method.AppContext.InstructionSet.CallingConventionResolver;
            if (convention == null) continue;
            var returnsViaBuffer = convention.ReturnsViaHiddenBufferInCaller(target, method)
                && convention.HiddenReturnBufferRegisterInCaller(target, method) != null;
            if (returnsViaBuffer && isTail) continue;
            Instruction? xmmReturnPlaceholder = null;
            LocalVariable? xmmReturnSlot = null;
            if (isTail)
            {
                if (!method.IsVoid && (target.IsVoid || !SameType(target.ReturnType, method.ReturnType))) continue;
            }
            else if (!returnsViaBuffer)
            {
                // The lifter guesses RAX for an indirect call. For floating returns (xmm0),
                // accept the linked UnknownValue xmm0 placeholder emitted right after IndirectCall.
                if (!target.IsVoid)
                {
                    var expectedRetName = convention.ReturnRegister(target).Name;
                    if (call.Operands[1] is LocalVariable result && result.Register.Name == expectedRetName)
                    {
                        // exact match
                    }
                    else if (expectedRetName == "xmm0"
                        && homes.TryGetValue(call, out var callHome)
                        && callHome.Instructions.IndexOf(call) is var callPos && callPos >= 0 && callPos + 1 < callHome.Instructions.Count
                        && callHome.Instructions[callPos + 1] is { OpCode: OpCode.UnknownValue, Operands: [LocalVariable xmmSlot, _] } unk
                        && ReferenceEquals(unk.NativeValueProducer, call)
                        && xmmSlot.Register.Name == "xmm0")
                    {
                        xmmReturnPlaceholder = unk;
                        xmmReturnSlot = xmmSlot;
                    }
                    else
                    {
                        continue;
                    }
                }
            }
            var expected = convention.ResolveForManagedInCaller(target, method);
            // A local typed as MethodInfo is not sufficient evidence, and an
            // observed write to its entry fields invalidates the binding.
            if (cfg.Instructions.Any(instruction => instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand storage, _] }
                && Origin(storage.Base, instruction, new HashSet<LocalVariable>()) is { } written
                && SameMethod(written.RepresentedMethod, target))) continue;
            var rawBufferOp = returnsViaBuffer && call.Operands.Count > 2 ? call.Operands[2] : null;
            if (returnsViaBuffer && rawBufferOp == null) continue;
            LocalVariable? tailResult = null;
            var probeOperands = call.Operands.ToList();
            if (isTail)
            {
                tailResult = target.IsVoid ? null : new LocalVariable("methodInfoTailResult", convention.ReturnRegister(target), target.ReturnType);
                probeOperands[1] = tailResult ?? (IOperand)new Immediate(0);
            }
            var rebound = new Instruction(call.Index, OpCode.Call, probeOperands)
            {
                NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(),
                NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList(),
                NativeStackArgumentWidths = call.NativeStackArgumentWidths?.ToList(),
            };
            if (convention.HasRawArgumentLayout(rebound, method.AppContext))
            {
                if (!convention.HasCompleteRawArgumentsInCaller(rebound, target, method)) continue;
                convention.RemapRawArgumentsInCaller(rebound, target, method);
            }
            else
            {
                if (returnsViaBuffer) continue;
                if (expected.Any(argument => argument is not Register)) continue;
                if (!convention.HasManagedArgumentLayout(rebound, target)
                    || rebound.NativeArgumentRegisters is not { } identities || identities.Count > expected.Length
                    || !identities.SequenceEqual(expected.Take(identities.Count).Cast<Register>().Select(register => register.Name))) continue;
            }
            var count = target.Parameters.Count + (target.IsStatic ? 0 : 1);
            if (rebound.Operands.Count < 2 + count) continue;
            if (!target.IsStatic && !Compatible(rebound.Operands[2], target.DeclaringType)) continue;
            var addressedToType = new List<(LocalVariable Local, TypeAnalysisContext ElementType, LocalVariable? ByRefAlias)>();
            var rewrittenArgs = new List<(int OpIndex, IOperand Replacement)>();
            var paramsOk = true;
            for (var pIdx = 0; pIdx < target.Parameters.Count; pIdx++)
            {
                var argOpIndex = 2 + (target.IsStatic ? 0 : 1) + pIdx;
                var argOp = rebound.Operands[argOpIndex];
                var expectedType = target.Parameters[pIdx].ParameterType;
                if (Compatible(argOp, expectedType)
                    || NativeSharedCallRecovery.ScalarIntegerInput(method, call, argOp, expectedType))
                    continue;
                if (expectedType is ByRefTypeAnalysisContext expectedByRef
                    && (!expectedByRef.ElementType.IsValueType || MetadataValueProof.IsClosedClassToken(expectedByRef.ElementType)))
                {
                    if (UnwrapAddressOf(argOp, call) is { } unwrapped)
                    {
                        var (addressed, alias) = unwrapped;
                        if (addressed.Type != null && SameType(addressed.Type, expectedByRef.ElementType))
                        {
                            if (alias != null) addressedToType.Add((addressed, expectedByRef.ElementType, alias));
                            continue;
                        }
                        if (!addressed.IsThis && addressed.ParameterIndex == null
                            && OnlyZeroInitialized(addressed)
                            && (addressed.Type == null
                                || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt64Type)
                                || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt32Type)
                                || (!expectedByRef.ElementType.IsValueType && !addressed.Type.IsValueType
                                    && IsReferenceAssignableTo(expectedByRef.ElementType, addressed.Type)
                                    && IsSoleAddressOfConsumer(cfg, addressed, call, alias))))
                        {
                            addressedToType.Add((addressed, expectedByRef.ElementType, alias));
                            continue;
                        }
                    }
                    if (TryMatchArrayElementAddress(argOp, call, expectedByRef.ElementType, pointerSize) is { } elemAddr)
                    {
                        rewrittenArgs.Add((argOpIndex, elemAddr));
                        continue;
                    }
                }
                paramsOk = false;
                break;
            }
            if (!paramsOk) continue;
            var hidden = 2 + count;
            var supplied = hidden < rebound.Operands.Count ? rebound.Operands[hidden] : null;
            if (supplied == null || supplied is Immediate { Value: 0 })
            {
                // A null/missing hidden MethodInfo is valid only when its actual
                // native entry never reads that incoming argument register.
                if (convention.ResolveForManaged(target).LastOrDefault() is not Register register
                    || Native(register.Name) is not { } native
                    || (inputs ??= X86RegisterInputs.ForApplication(method.AppContext))?.DoesNotRead(target.UnderlyingPointer, native) != true) continue;
            }
            else if (Origin(supplied, call, new HashSet<LocalVariable>()) is not { } suppliedInfo
                || !SameMethod(suppliedInfo.RepresentedMethod, target)) continue;
            foreach (var (local, elementType, byRefAlias) in addressedToType)
            {
                var oldType = local.Type;
                local.Type = elementType;
                if (byRefAlias != null) byRefAlias.Type = new ByRefTypeAnalysisContext(elementType);
                var shouldPropagate = oldType != null && (ReferenceEquals(oldType, method.AppContext.SystemTypes.SystemInt32Type)
                    || ReferenceEquals(oldType, method.AppContext.SystemTypes.SystemInt64Type)
                    || (!elementType.IsValueType && !oldType.IsValueType && IsReferenceAssignableTo(elementType, oldType)));
                if (shouldPropagate)
                {
                    var work = new Queue<LocalVariable>();
                    var visitedCopies = new HashSet<LocalVariable> { local };
                    work.Enqueue(local);
                    while (work.Count > 0)
                    {
                        var cur = work.Dequeue();
                        foreach (var ins in cfg.Instructions)
                        {
                            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable dst, var src] }
                                && ReferenceEquals(src, cur)
                                && ReferenceEquals(dst.Type, oldType)
                                && !dst.IsThis && dst.ParameterIndex == null
                                && !IsAddressTaken(cfg, dst)
                                && visitedCopies.Add(dst))
                            {
                                dst.Type = elementType;
                                work.Enqueue(dst);
                            }
                        }
                    }
                }
            }
            foreach (var (opIdx, replacement) in rewrittenArgs)
                rebound.SetOperand(opIdx, replacement);
            rebound.SetOperand(0, target);
            if (isTail && target.IsVoid)
            {
                rebound.RemoveOperandAt(1);
                call.OpCode = OpCode.CallVoid;
            }
            else
            {
                if (tailResult != null) method.Locals.Add(tailResult);
                if (xmmReturnSlot != null && xmmReturnPlaceholder != null)
                {
                    var oldRax = rebound.Operands[1];
                    rebound.SetOperand(1, xmmReturnSlot);
                    xmmReturnSlot.Type = target.ReturnType;
                    if (oldRax is LocalVariable oldRaxLocal)
                    {
                        xmmReturnPlaceholder.SetOperands(oldRaxLocal, new StringLiteral("unused integer return register of a floating call"));
                    }
                    else
                    {
                        xmmReturnPlaceholder.OpCode = OpCode.Nop;
                        xmmReturnPlaceholder.SetOperands();
                    }
                }
                call.OpCode = OpCode.Call;
            }
            call.SetOperands(rebound.Operands.ToList());
            call.NativeArgumentRegisters = rebound.NativeArgumentRegisters;
            call.NativeStackArgumentOffsets = rebound.NativeStackArgumentOffsets;
            call.NativeStackArgumentWidths = rebound.NativeStackArgumentWidths;
            if (target.IsVirtual && target.DeclaringType.IsSealed)
                call.IsVirtualCall = true;
            if (returnsViaBuffer && rawBufferOp != null)
            {
                if (convention.ReturnsViaHiddenBuffer(target))
                    convention.AddNativeReturnBuffer(call, target);
                else if (convention.HiddenReturnBufferRegisterInCaller(target, method) is { } openBufReg)
                {
                    call.AddOperands([openBufReg]);
                    call.HasNativeReturnBuffer = true;
                }
                call.SetOperand(call.Operands.Count - 1, rawBufferOp);
            }
            if (isTail)
            {
                var blk = homes[call];
                blk.Instructions.Add(new Instruction(call.Index, OpCode.Return, method.IsVoid ? [] : [tailResult!]));
                blk.CalculateBlockType();
            }
            if (load != null) load.IsRuntimeDispatchLookup = true;
            changed = true;
        }
        return changed;

        bool Dominates(Instruction producer, Instruction consumer) => homes[producer] == homes[consumer]
            ? homes[producer].Instructions.IndexOf(producer) < homes[consumer].Instructions.IndexOf(consumer)
            : dominators.Dominates(homes[producer], homes[consumer]);

        AddressOf? TryMatchArrayElementAddress(IOperand operand, Instruction consumer, TypeAnalysisContext expectedElem, int ptrSize)
        {
            var cur = operand;
            var curConsumer = consumer;
            var visited = new HashSet<LocalVariable>();
            while (cur is LocalVariable copy && visited.Add(copy) && definitions.TryGetValue(copy, out var copyDef)
                && copyDef is { OpCode: OpCode.Move, Operands: [_, LocalVariable next] } && Dominates(copyDef, curConsumer))
            {
                cur = next;
                curConsumer = copyDef;
            }

            LocalVariable? arrLocal = null;
            IOperand? offsetExpr = null;
            Instruction? addDef = null;

            if (cur is LocalVariable addrLocal && definitions.TryGetValue(addrLocal, out var def)
                && def is { OpCode: OpCode.Add, Operands: [_, var lhs, var rhs] } && Dominates(def, curConsumer))
            {
                addDef = def;
                if (lhs is LocalVariable { Type: SzArrayTypeAnalysisContext } lArr) { arrLocal = lArr; offsetExpr = rhs; }
                else if (rhs is LocalVariable { Type: SzArrayTypeAnalysisContext } rArr) { arrLocal = rArr; offsetExpr = lhs; }
            }
            if (arrLocal == null || offsetExpr == null || addDef == null)
                return null;
            var arrType = (SzArrayTypeAnalysisContext)arrLocal.Type!;
            if (!SameType(arrType.ElementType, expectedElem))
                return null;

            long stride;
            if (!arrType.ElementType.IsValueType)
            {
                stride = ptrSize;
            }
            else
            {
                var elemSize = TypeSizes.UnboxedSize(arrType.ElementType, ptrSize);
                if (elemSize <= 0) return null;
                stride = elemSize;
            }
            var elementsOffset = 4L * ptrSize;

            if (!TryEvalAffine(offsetExpr, addDef, out var idxOp, out var scale, out var bias, 0))
                return null;
            if (scale == stride && bias == elementsOffset && idxOp != null)
                return new AddressOf(new ArrayAccess(arrLocal, idxOp));
            if (idxOp == null && scale == 0 && bias >= elementsOffset && (bias - elementsOffset) % stride == 0)
                return new AddressOf(new ArrayAccess(arrLocal, new Immediate((bias - elementsOffset) / stride)));
            return null;

            bool TryEvalAffine(IOperand expr, Instruction exprConsumer, out IOperand? indexOperand, out long a, out long b, int depth)
            {
                indexOperand = null;
                a = 0;
                b = 0;
                if (depth > 10) return false;
                if (expr is Immediate imm) { b = imm.Value; return true; }
                if (expr is not LocalVariable v) return false;
                if (!definitions.TryGetValue(v, out var d) || !Dominates(d, exprConsumer))
                {
                    indexOperand = v;
                    a = 1;
                    return true;
                }
                switch (d.OpCode)
                {
                    case OpCode.Move when d.Operands.Count == 2:
                        return TryEvalAffine(d.Operands[1], d, out indexOperand, out a, out b, depth + 1);
                    case OpCode.IntegerInsert when d.Operands is [_, _, var src, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }]:
                        return TryEvalAffine(src, d, out indexOperand, out a, out b, depth + 1);
                    case OpCode.IntegerExtract when d.Operands is [_, var src, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }]:
                        return TryEvalAffine(src, d, out indexOperand, out a, out b, depth + 1);
                    case OpCode.Add when d.Operands is [_, var l, var r]:
                        if (!TryEvalAffine(l, d, out var li, out var la, out var lb, depth + 1)) return false;
                        if (!TryEvalAffine(r, d, out var ri, out var ra, out var rb, depth + 1)) return false;
                        if (li != null && ri != null)
                        {
                            if (!ReferenceEquals(li, ri)) return false;
                            indexOperand = li;
                            a = la + ra;
                            b = lb + rb;
                            return true;
                        }
                        indexOperand = li ?? ri;
                        a = li != null ? la : ra;
                        b = lb + rb;
                        return true;
                    case OpCode.Multiply when d.Operands is [_, var ml, Immediate mImm]:
                        if (!TryEvalAffine(ml, d, out indexOperand, out a, out b, depth + 1)) return false;
                        a *= mImm.Value;
                        b *= mImm.Value;
                        return true;
                    case OpCode.Multiply when d.Operands is [_, Immediate mImm2, var mr]:
                        if (!TryEvalAffine(mr, d, out indexOperand, out a, out b, depth + 1)) return false;
                        a *= mImm2.Value;
                        b *= mImm2.Value;
                        return true;
                    case OpCode.ShiftLeft when d.Operands is [_, var sl, Immediate { Value: >= 0 and <= 12 } sImm]:
                        if (!TryEvalAffine(sl, d, out indexOperand, out a, out b, depth + 1)) return false;
                        a <<= (int)sImm.Value;
                        b <<= (int)sImm.Value;
                        return true;
                    default:
                        indexOperand = v;
                        a = 1;
                        return true;
                }
            }
        }

        (LocalVariable Target, LocalVariable? Alias)? UnwrapAddressOf(IOperand operand, Instruction consumer)
        {
            if (operand is AddressOf { Target: LocalVariable direct }) return (direct, null);
            var alias = operand as LocalVariable;
            var seen = new HashSet<LocalVariable>();
            var current = operand;
            while (current is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var src] }
                && Dominates(def, consumer))
            {
                if (src is AddressOf { Target: LocalVariable target }) return (target, alias);
                current = src;
                consumer = def;
            }
            return null;
        }

        bool OnlyZeroInitialized(LocalVariable local)
        {
            foreach (var ins in cfg.Instructions)
            {
                if (!ReferenceEquals(ins.Destination, local)) continue;
                if (ins is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 } or VectorZeroLiteral] }) return false;
            }
            return true;
        }

        RuntimeMethodInfoAnalysisContext? Origin(IOperand? value, Instruction consumer, HashSet<LocalVariable> active)
        {
            if (value is RuntimeMethodInfoAnalysisContext direct) return direct;
            if (value is not LocalVariable local) return null;
            if (!definitions.TryGetValue(local, out var definition)) return null;
            if (consumer.OpCode != OpCode.Phi && !Dominates(definition, consumer))
                return null;
            if (originMemo.TryGetValue(local, out var cached)) return cached;
            if (!active.Add(local)) return null;
            try
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var source] })
                    return originMemo[local] = Origin(source, definition, active);
                if (definition is { OpCode: OpCode.Phi, Operands.Count: > 1 })
                {
                    var phiBlock = homes[definition];
                    RuntimeMethodInfoAnalysisContext? unified = null;
                    for (var edge = 1; edge < definition.Operands.Count; edge++)
                    {
                        var incoming = definition.Operands[edge];
                        if (incoming is LocalVariable incLocal && active.Contains(incLocal)) continue;
                        if (incoming is LocalVariable incCheck && definitions.TryGetValue(incCheck, out var incDef)
                            && edge - 1 < phiBlock.Predecessors.Count && !dominators.Dominates(homes[incDef], phiBlock.Predecessors[edge - 1]))
                            return originMemo[local] = null;
                        var resolved = Origin(incoming, definition, active);
                        if (resolved == null) return originMemo[local] = null;
                        if (unified == null) unified = resolved;
                        else if (!ReferenceEquals(unified.RepresentedMethod, resolved.RepresentedMethod)) return originMemo[local] = null;
                    }
                    return originMemo[local] = unified;
                }
                return originMemo[local] = null;
            }
            finally { active.Remove(local); }
        }
    }

    internal static bool IsReferenceAssignableTo(TypeAnalysisContext derived, TypeAnalysisContext supertype)
    {
        if (derived.IsValueType || supertype.IsValueType) return false;
        if (derived is RuntimeMethodInfoAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            || supertype is RuntimeMethodInfoAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
            return false;
        if (SameType(derived, supertype)) return true;
        if (ReferenceEquals(supertype, supertype.AppContext.SystemTypes.SystemObjectType)) return true;
        for (var current = derived; current != null; current = current.BaseType)
            if (SameType(current, supertype) || ImplementsInterface(current, supertype)) return true;
        return false;
    }

    internal static bool IsAddressTaken(ISILControlFlowGraph cfg, LocalVariable local)
    {
        foreach (var ins in cfg.Instructions)
            foreach (var op in ins.Operands)
                if (op is AddressOf { Target: LocalVariable t } && ReferenceEquals(t, local))
                    return true;
        return false;
    }

    internal static bool IsSoleAddressOfConsumer(ISILControlFlowGraph cfg, LocalVariable target, Instruction call, LocalVariable? alias)
    {
        foreach (var ins in cfg.Instructions)
        {
            if (ReferenceEquals(ins, call)) continue;
            if (alias != null && ReferenceEquals(ins.Destination, alias)
                && ins is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable at }] }
                && ReferenceEquals(at, target))
            {
                // Ensure `alias` is not used outside `call`.
                foreach (var other in cfg.Instructions)
                {
                    if (ReferenceEquals(other, call) || ReferenceEquals(other, ins)) continue;
                    foreach (var op in other.Operands)
                        if (ReferenceEquals(op, alias) || (op is MemoryOperand m && (ReferenceEquals(m.Base, alias) || ReferenceEquals(m.Index, alias))))
                            return false;
                }
                continue;
            }
            foreach (var op in ins.Operands)
                if (op is AddressOf { Target: LocalVariable t } && ReferenceEquals(t, target))
                    return false;
        }
        return true;
    }

    private static NativeRegister? Native(string name) => name switch
    { "rcx" => NativeRegister.RCX, "rdx" => NativeRegister.RDX, "r8" => NativeRegister.R8, "r9" => NativeRegister.R9, _ => null };

    internal static bool Compatible(IOperand value, TypeAnalysisContext expected)
    {
        if (expected is PointerTypeAnalysisContext expectedPtr)
        {
            var ptrValType = value switch { LocalVariable local => local.Type, FieldReference field => field.Field.FieldType, _ => null };
            if (ptrValType is PointerTypeAnalysisContext || ptrValType?.FullName is "System.IntPtr" or "System.UIntPtr")
                return true;
            // Allow passing an unmanaged scalar managed pointer `T&` (e.g. `&str._firstChar` `char&`)
            // to a native `T*` parameter (e.g. `String.JoinCore(char*, ...)`); IlGenerator pins `T&` via `pinned` + `conv.u`.
            if (ptrValType is ByRefTypeAnalysisContext byRefVal
                && SameType(byRefVal.ElementType, expectedPtr.ElementType)
                && NativeScalarValueLayout.Width(expectedPtr.ElementType) != null)
                return true;
            if (value is AddressOf { Target: LocalVariable { Type: { } addrT } }
                && SameType(addrT, expectedPtr.ElementType)
                && NativeScalarValueLayout.Width(expectedPtr.ElementType) != null)
                return true;
            return false;
        }
        if (expected is GenericParameterTypeAnalysisContext expectedGp)
        {
            if (value is Immediate { Value: 0 }) return true;
            var actualGpType = value switch { LocalVariable local => local.Type, FieldReference field => field.Field.FieldType,
                ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var elem } } => elem, _ => null };
            return actualGpType != null && SameType(actualGpType, expectedGp);
        }
        if (expected is ByRefTypeAnalysisContext expectedByRef)
        {
            if (value is LocalVariable { Type: ByRefTypeAnalysisContext actualByRef })
                return SameType(actualByRef.ElementType, expectedByRef.ElementType);
            if (value is AddressOf { Target: LocalVariable { Type: { } addressedType } })
                return SameType(addressedType, expectedByRef.ElementType);
            return false;
        }
        if (value is Immediate immediate) return !expected.IsValueType ? immediate.Value == 0
            : expected.FullName == "System.Boolean" ? immediate.Value is 0 or 1
            : expected.IsEnumType || expected.FullName is "System.Byte" or "System.SByte" or "System.Char" or "System.Int16"
                or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
        if (value is FloatLiteral) return ReferenceEquals(expected, expected.AppContext.SystemTypes.SystemSingleType);
        if (value is DoubleLiteral) return ReferenceEquals(expected, expected.AppContext.SystemTypes.SystemDoubleType);
        var actual = value switch { LocalVariable local => local.Type, FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: var elem } } => elem,
            StringLiteral => expected.AppContext.SystemTypes.SystemStringType, _ => null };
        if (actual == null || actual is RuntimeMethodInfoAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            || actual is ReferencedTypeAnalysisContext and not (GenericInstanceTypeAnalysisContext or SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or GenericParameterTypeAnalysisContext)) return false;
        if (SameType(actual, expected)) return true;
        if (actual is GenericParameterTypeAnalysisContext actualGp)
        {
            if (ReferenceEquals(expected, expected.AppContext.SystemTypes.SystemObjectType)) return true;
            if (!OpenGenericBodyResolution.IsReferenceConstrained(actualGp)) return false;
            foreach (var constraint in actualGp.ConstraintTypes)
                for (var c = constraint; c != null; c = c.BaseType)
                    if (SameType(c, expected) || ImplementsInterface(c, expected)) return true;
            return false;
        }
        if (actual.IsValueType || expected.IsValueType) return false;
        if (ReferenceEquals(expected, expected.AppContext.SystemTypes.SystemObjectType)) return true;
        for (var current = actual; current != null; current = current.BaseType)
            if (SameType(current, expected) || ImplementsInterface(current, expected)) return true;
        return false;
    }

    private static bool ImplementsInterface(TypeAnalysisContext type, TypeAnalysisContext expected)
    {
        // CLR runtime-synthesized SZ-array generic interfaces: T[] implements IEnumerable<T>,
        // ICollection<T>, IList<T>, IReadOnlyCollection<T>, IReadOnlyList<T> (covariant for reference T).
        if (type is SzArrayTypeAnalysisContext szArr
            && expected is GenericInstanceTypeAnalysisContext { GenericArguments.Count: 1 } expectedGit
            && expectedGit.GenericType.FullName is "System.Collections.Generic.IEnumerable`1"
                or "System.Collections.Generic.ICollection`1"
                or "System.Collections.Generic.IList`1"
                or "System.Collections.Generic.IReadOnlyCollection`1"
                or "System.Collections.Generic.IReadOnlyList`1")
        {
            var expectedElem = expectedGit.GenericArguments[0];
            if (SameType(szArr.ElementType, expectedElem)) return true;
            if (!szArr.ElementType.IsValueType && !expectedElem.IsValueType
                && expectedGit.GenericType.FullName is "System.Collections.Generic.IEnumerable`1"
                    or "System.Collections.Generic.IReadOnlyCollection`1"
                    or "System.Collections.Generic.IReadOnlyList`1")
            {
                if (ReferenceEquals(expectedElem, expectedElem.AppContext.SystemTypes.SystemObjectType)) return true;
                for (var cur = szArr.ElementType; cur != null; cur = cur.BaseType)
                    if (SameType(cur, expectedElem) || ImplementsInterface(cur, expectedElem)) return true;
            }
        }
        if (type.InterfaceContexts.Count == 0) return false;
        var visited = new HashSet<TypeAnalysisContext>();
        var pending = new Stack<TypeAnalysisContext>();
        foreach (var iface in type.InterfaceContexts) pending.Push(iface);
        while (pending.Count > 0)
        {
            var current = pending.Pop();
            if (!visited.Add(current)) continue;
            if (SameType(current, expected)) return true;
            foreach (var parent in current.InterfaceContexts) pending.Push(parent);
        }
        return false;
    }

    internal static bool SameMethod(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a is ConcreteGenericMethodAnalysisContext ca && b is ConcreteGenericMethodAnalysisContext cb)
            return ReferenceEquals(ca.BaseMethodContext, cb.BaseMethodContext)
                && ca.TypeGenericParameters.Count == cb.TypeGenericParameters.Count
                && ca.MethodGenericParameters.Count == cb.MethodGenericParameters.Count
                && ca.TypeGenericParameters.Zip(cb.TypeGenericParameters, SameType).All(eq => eq)
                && ca.MethodGenericParameters.Zip(cb.MethodGenericParameters, SameType).All(eq => eq);
        return false;
    }

    internal static bool SameType(TypeAnalysisContext actual, TypeAnalysisContext expected)
    {
        if (ReferenceEquals(actual, expected)) return true;
        if (actual is GenericParameterTypeAnalysisContext ga && expected is GenericParameterTypeAnalysisContext gb)
            return ga.Type == gb.Type && ga.Index == gb.Index && ReferenceEquals(ga.Owner, gb.Owner);
        if (actual is GenericInstanceTypeAnalysisContext a && expected is GenericInstanceTypeAnalysisContext b)
            return SameType(a.GenericType, b.GenericType) && a.GenericArguments.Count == b.GenericArguments.Count
                && a.GenericArguments.Zip(b.GenericArguments, SameType).All(equal => equal);
        if (actual is SzArrayTypeAnalysisContext sa && expected is SzArrayTypeAnalysisContext sb)
            return SameType(sa.ElementType, sb.ElementType);
        if (actual is ArrayTypeAnalysisContext aa && expected is ArrayTypeAnalysisContext ab)
            return aa.Rank == ab.Rank && SameType(aa.ElementType, ab.ElementType);
        return false;
    }
}
