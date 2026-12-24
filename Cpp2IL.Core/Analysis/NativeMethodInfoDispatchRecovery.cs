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
            var returnsViaBuffer = convention.ReturnsViaHiddenBuffer(target) && convention.HiddenReturnBufferRegister(target) != null;
            if (returnsViaBuffer && isTail) continue;
            if (isTail)
            {
                if (!method.IsVoid && (target.IsVoid || !SameType(target.ReturnType, method.ReturnType))) continue;
            }
            else if (!returnsViaBuffer)
            {
                // The lifter guesses RAX for an indirect call. It cannot stand in
                // for an XMM return or a different physical result register.
                if (!target.IsVoid && (call.Operands[1] is not LocalVariable result
                    || result.Register.Name != convention.ReturnRegister(target).Name)) continue;
            }
            var expected = convention.ResolveForManaged(target);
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
            { NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(), NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList() };
            if (convention.HasRawArgumentLayout(rebound, method.AppContext))
            {
                if (!convention.HasCompleteRawArguments(rebound, target)) continue;
                convention.RemapRawArguments(rebound, target);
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
            var paramsOk = true;
            for (var pIdx = 0; pIdx < target.Parameters.Count; pIdx++)
            {
                var argOp = rebound.Operands[2 + (target.IsStatic ? 0 : 1) + pIdx];
                var expectedType = target.Parameters[pIdx].ParameterType;
                if (Compatible(argOp, expectedType)
                    || NativeSharedCallRecovery.ScalarIntegerInput(method, call, argOp, expectedType))
                    continue;
                if (expectedType is ByRefTypeAnalysisContext expectedByRef
                    && (!expectedByRef.ElementType.IsValueType || MetadataValueProof.IsClosedClassToken(expectedByRef.ElementType))
                    && UnwrapAddressOf(argOp, call) is { } unwrapped)
                {
                    var (addressed, alias) = unwrapped;
                    if (addressed.Type != null && SameType(addressed.Type, expectedByRef.ElementType))
                    {
                        if (alias != null) addressedToType.Add((addressed, expectedByRef.ElementType, alias));
                        continue;
                    }
                    if ((addressed.Type == null
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt64Type)
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt32Type))
                        && OnlyZeroInitialized(addressed))
                    {
                        addressedToType.Add((addressed, expectedByRef.ElementType, alias));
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
                if (oldType != null && (ReferenceEquals(oldType, method.AppContext.SystemTypes.SystemInt32Type)
                    || ReferenceEquals(oldType, method.AppContext.SystemTypes.SystemInt64Type)))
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
                                && visitedCopies.Add(dst))
                            {
                                dst.Type = elementType;
                                work.Enqueue(dst);
                            }
                        }
                    }
                }
            }
            rebound.SetOperand(0, target);
            if (isTail && target.IsVoid)
            {
                rebound.RemoveOperandAt(1);
                call.OpCode = OpCode.CallVoid;
            }
            else
            {
                if (tailResult != null) method.Locals.Add(tailResult);
                call.OpCode = OpCode.Call;
            }
            call.SetOperands(rebound.Operands.ToList());
            call.NativeArgumentRegisters = rebound.NativeArgumentRegisters;
            call.NativeStackArgumentOffsets = rebound.NativeStackArgumentOffsets;
            if (target.IsVirtual && target.DeclaringType.IsSealed)
                call.IsVirtualCall = true;
            if (returnsViaBuffer && rawBufferOp != null)
            {
                convention.AddNativeReturnBuffer(call, target);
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
                if (ins is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) return false;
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
