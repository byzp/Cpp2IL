using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A single registered shared body still needs the caller's actual MethodInfo.
// Its registration's Object arguments identify native code, not managed types.
internal static class NativeGenericMethodCallRecovery
{
    internal static bool IsSupported(ApplicationAnalysisContext app) => app.Binary is PE { is32Bit: false }
        && app.InstructionSet is X86InstructionSet && app.MetadataVersion is >= 29 and <= 31.1f;

    internal static bool Run(MethodAnalysisContext method)
    {
        if (!IsSupported(method.AppContext)) return false;
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [Immediate { UnsignedValue: not 0 }, ..] })) return false;
        var convention = method.AppContext.InstructionSet.CallingConventionResolver as X64CallingConventionResolver;
        if (convention == null) return false;
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var homes = cfg.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var dominators = new DominatorInfo(cfg);
        var originProof = new MethodInfoOrigins(definitions, homes, dominators);
        X86RegisterInputs? regInputs = null;
        var changed = false;
        foreach (var call in cfg.Instructions.ToArray())
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
                || call.Operands is not [Immediate { UnsignedValue: not 0 } address, ..]) continue;
            var firstArg = call.OpCode == OpCode.Call ? 2 : 1;
            var origins = call.Operands.Skip(firstArg).Select(value => Origin(value, call)).OfType<RuntimeMethodInfoAnalysisContext>()
                .Select(info => info.RepresentedMethod).OfType<ConcreteGenericMethodAnalysisContext>().Distinct().ToArray();
            if (origins.Length == 0)
            {
                if (TryUnmergePhiGenericCall(method, cfg, call, address, firstArg, convention, definitions, homes, dominators))
                {
                    changed = true;
                    definitions = MetadataValueProof.Definitions(cfg.Instructions);
                    homes = cfg.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
                        .ToDictionary(pair => pair.instruction, pair => pair.block);
                    dominators = new DominatorInfo(cfg);
                    originProof = new MethodInfoOrigins(definitions, homes, dominators);
                    continue;
                }
                if (TryRecoverMethodInfoFreeConcreteGenericInstanceCall(method, cfg, call, address.UnsignedValue, firstArg, convention, ref regInputs))
                {
                    changed = true;
                }
                continue;
            }
            foreach (var original in origins)
            {
                if (original.IsAbstract || original.DeclaringType == null) continue;
                var isOpenGenericCallInShared = method is OpenGenericSharedMethodAnalysisContext
                    && MetadataValueProof.IsValidClassTokenInMethod(original.DeclaringType, method)
                    && original.MethodGenericParameters.All(p => MetadataValueProof.IsValidClassTokenInMethod(p, method));
                if (!isOpenGenericCallInShared
                    && (original.IsPartialInstantiation || !MetadataValueProof.IsClosedClassToken(original.DeclaringType))) continue;
                var isBaseVirtualCall = original.IsVirtual && !original.IsFinal;
                if (isBaseVirtualCall && (method.IsStatic || method.DeclaringType == null
                    || !DerivesFrom(method.DeclaringType, original.DeclaringType))) continue;
                var isValueTypeInstance = !original.IsStatic && original.DeclaringType.IsValueType;
                var objType = method.AppContext.SystemTypes.SystemObjectType;
                var resolveTypeArgs = isOpenGenericCallInShared
                    ? original.TypeGenericParameters.Select(t => TypeSizes.SubstituteOpenParamsWithObject(t, objType)).ToArray()
                    : original.TypeGenericParameters.ToArray();
                var resolveMethodArgs = isOpenGenericCallInShared
                    ? original.MethodGenericParameters.Select(t => TypeSizes.SubstituteOpenParamsWithObject(t, objType)).ToArray()
                    : original.MethodGenericParameters.ToArray();
                var resolvedForNative = RuntimeGenericMethodResolution.Resolve(original.BaseMethodContext,
                    resolveTypeArgs, resolveMethodArgs,
                    allowValueTypeReceiver: isValueTypeInstance);
                var matchesDirect = resolvedForNative is ConcreteGenericMethodAnalysisContext { NativeEntryRegistration: { } regEntry }
                    && (isValueTypeInstance || regEntry.AdjustorThunkPtr == 0)
                    && NativeDirectMethodThunks.Matches(method.AppContext, address.UnsignedValue, resolvedForNative.UnderlyingPointer);
                var matchesComdat = !matchesDirect && resolvedForNative is ConcreteGenericMethodAnalysisContext
                    && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var atAddress)
                    && atAddress.Count > 0
                    && atAddress.All(c => c is ConcreteGenericMethodAnalysisContext cc
                        && ReferenceEquals(cc.BaseMethodContext, original.BaseMethodContext));
                var target = isOpenGenericCallInShared ? original : resolvedForNative;
                if ((!matchesDirect && !matchesComdat) || target == null || convention.ReturnsViaHiddenBufferInCaller(target, method)) continue;
                if (target.IsVoid ? !(call.OpCode == OpCode.CallVoid
                        || call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable unusedRet
                            && !cfg.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(unusedRet)))
                    : call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
                        || result.Register.Name != convention.ReturnRegister(target).Name) continue;
                if (cfg.Instructions.Any(instruction => (instruction.OpCode is OpCode.AtomicOr or OpCode.CompareExchange
                        ? instruction.Operands.ElementAtOrDefault(1) : instruction.Destination) is MemoryOperand storage
                    && Origin(storage.Base, instruction) is { } written && ReferenceEquals(written.RepresentedMethod, original))) continue;
                var rebound = new Instruction(call.Index, call.OpCode, call.Operands.ToList())
                {
                    NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(),
                    NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList(),
                    NativeStackArgumentWidths = call.NativeStackArgumentWidths?.ToList(),
                };
                if (convention.HasRawArgumentLayout(rebound, method.AppContext))
                {
                    if (!convention.HasCompleteRawArguments(rebound, target)) continue;
                    convention.RemapRawArguments(rebound, target);
                }
                else
                {
                    var expected = convention.ResolveForManaged(target);
                    if (expected.Any(argument => argument is not Register)
                        || rebound.NativeArgumentRegisters is not { } identities) continue;
                    var expectedNames = expected.Cast<Register>().Select(register => register.Name).ToArray();
                    if (identities.Count == expectedNames.Length
                        && identities.SequenceEqual(expectedNames)
                        && convention.HasManagedArgumentLayout(rebound, target))
                    {
                        // exact managed argument layout
                    }
                    else if (identities.Count > expectedNames.Length
                        && expectedNames.All(name => identities.Contains(name)))
                    {
                        // Remap from trimmed raw register list (e.g. when X86RegisterInputs trimmed r9
                        // from an unmapped LTCG duplicate before it was matched to its canonical shared body).
                        var mapped = new List<IOperand>(firstArg + expectedNames.Length);
                        for (var k = 0; k < firstArg; k++) mapped.Add(rebound.Operands[k]);
                        var ok = true;
                        foreach (var reqName in expectedNames)
                        {
                            var idx = identities.IndexOf(reqName);
                            if (idx < 0 || firstArg + idx >= rebound.Operands.Count) { ok = false; break; }
                            mapped.Add(rebound.Operands[firstArg + idx]);
                        }
                        if (!ok) continue;
                        rebound.SetOperands(mapped);
                        rebound.NativeArgumentRegisters = expectedNames.ToList();
                        rebound.NativeStackArgumentOffsets = null;
                    }
                    else
                    {
                        continue;
                    }
                }
                var count = target.Parameters.Count + (target.IsStatic ? 0 : 1);
                if (rebound.Operands.Count != firstArg + count + 1
                    || Origin(rebound.Operands[firstArg + count], call) is not { } hidden
                    || !ReferenceEquals(hidden.RepresentedMethod, original)) continue;
                var expectedReceiver = isValueTypeInstance
                    ? (TypeAnalysisContext)new ByRefTypeAnalysisContext(target.DeclaringType!)
                    : target.DeclaringType!;
                var addressedToType = new List<(LocalVariable Local, TypeAnalysisContext ElementType, LocalVariable? ByRefAlias)>();
                if (!target.IsStatic && !NativeMethodInfoDispatchRecovery.Compatible(rebound.Operands[firstArg], expectedReceiver))
                {
                    if (!(isValueTypeInstance && target.Name == ".ctor"
                        && UnwrapAddressOf(rebound.Operands[firstArg], call) is var (recvLocal, recvAlias)
                        && recvLocal.Type == null && OnlyZeroInitialized(recvLocal)))
                        continue;
                    addressedToType.Add((recvLocal, target.DeclaringType!, recvAlias));
                }
                if (isBaseVirtualCall && MetadataValueProof.Origin(rebound.Operands[firstArg], definitions) is not LocalVariable { IsThis: true })
                    continue;
                if (target.Parameters.Where((parameter, index) => !Compatible(
                    rebound.Operands[firstArg + (target.IsStatic ? 0 : 1) + index], parameter.ParameterType, addressedToType)).Any()) continue;
                foreach (var (local, elementType, byRefAlias) in addressedToType)
                {
                    var oldType = local.Type;
                    local.Type = elementType;
                    if (byRefAlias != null) byRefAlias.Type = new ByRefTypeAnalysisContext(elementType);
                    // Clear stale Int32/Int64 placeholder or reference supertype copies so downstream LocalVariables propagates `elementType`.
                    var shouldPropagate = oldType != null && (ReferenceEquals(oldType, method.AppContext.SystemTypes.SystemInt32Type)
                        || ReferenceEquals(oldType, method.AppContext.SystemTypes.SystemInt64Type)
                        || (!elementType.IsValueType && !oldType.IsValueType && NativeMethodInfoDispatchRecovery.IsReferenceAssignableTo(elementType, oldType)));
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
                                    && !NativeMethodInfoDispatchRecovery.IsAddressTaken(cfg, dst)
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
                call.SetOperands(rebound.Operands.ToList());
                call.NativeArgumentRegisters = rebound.NativeArgumentRegisters;
                call.NativeStackArgumentOffsets = rebound.NativeStackArgumentOffsets;
                call.NativeStackArgumentWidths = rebound.NativeStackArgumentWidths;
                changed = true;
                break;
            }

            bool Compatible(IOperand value, TypeAnalysisContext expected, List<(LocalVariable, TypeAnalysisContext, LocalVariable?)> addressedToType)
            {
                if (NativeMethodInfoDispatchRecovery.Compatible(value, expected)) return true;
                // MOV EAX and narrow/dword extractions use Int64 scratch locals. Only
                // their proven written bits become the declared integer input;
                // IntegerCallArgumentRecovery keeps the projection before IL.
                if (NativeSharedCallRecovery.ScalarIntegerInput(method, call, value, expected)) return true;
                // A zero-initialized or untyped scratch stack local passed by address
                // (directly or via a dominating Move alias) to a managed ref/out
                // reference-type parameter (e.g. Dictionary.TryGetValue).
                if (expected is ByRefTypeAnalysisContext expectedByRef && !expectedByRef.ElementType.IsValueType
                    && UnwrapAddressOf(value, call) is { } unwrapped)
                {
                    var (addressed, alias) = unwrapped;
                    if (addressed.Type != null && NativeMethodInfoDispatchRecovery.SameType(addressed.Type, expectedByRef.ElementType))
                    {
                        if (alias != null) addressedToType.Add((addressed, expectedByRef.ElementType, alias));
                        return true;
                    }
                    if (!addressed.IsThis && addressed.ParameterIndex == null
                        && OnlyZeroInitialized(addressed)
                        && (addressed.Type == null
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt64Type)
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt32Type)
                            || (!addressed.Type.IsValueType
                                && NativeMethodInfoDispatchRecovery.IsReferenceAssignableTo(expectedByRef.ElementType, addressed.Type)
                                && NativeMethodInfoDispatchRecovery.IsSoleAddressOfConsumer(cfg, addressed, call, alias))))
                    {
                        addressedToType.Add((addressed, expectedByRef.ElementType, alias));
                        return true;
                    }
                }
                return false;
            }

            (LocalVariable Target, LocalVariable? Alias)? UnwrapAddressOf(IOperand operand, Instruction consumer)
            {
                if (operand is AddressOf { Target: LocalVariable direct }) return (direct, null);
                var alias = operand as LocalVariable;
                var seen = new HashSet<LocalVariable>();
                var current = operand;
                while (current is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def)
                    && def is { OpCode: OpCode.Move, Operands: [_, var src] }
                    && (homes[def] == homes[consumer]
                        ? homes[def].Instructions.IndexOf(def) < homes[consumer].Instructions.IndexOf(consumer)
                        : dominators.Dominates(homes[def], homes[consumer])))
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
        }
        return changed;

        RuntimeMethodInfoAnalysisContext? Origin(IOperand? value, Instruction consumer) => originProof.Resolve(value, consumer);
    }

    // Cache only origins proven relative to their own definition. A caller must
    // still prove that the first definition dominates its particular use.
    internal sealed class MethodInfoOrigins
    {
        private readonly Dictionary<LocalVariable, Instruction> definitions;
        private readonly Dictionary<Instruction, Block> homes;
        private readonly DominatorInfo dominators;
        private readonly Dictionary<Instruction, int> positions;
        private readonly Dictionary<LocalVariable, RuntimeMethodInfoAnalysisContext?> cache = new();

        internal MethodInfoOrigins(Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homes, DominatorInfo dominators)
        {
            this.definitions = definitions;
            this.homes = homes;
            this.dominators = dominators;
            positions = homes.Values.Distinct().SelectMany(block => block.Instructions.Select((instruction, index) => (instruction, index)))
                .ToDictionary(pair => pair.instruction, pair => pair.index);
        }

        internal RuntimeMethodInfoAnalysisContext? Resolve(IOperand? value, Instruction consumer)
        {
            var path = new List<LocalVariable>();
            var seen = new HashSet<LocalVariable>();
            RuntimeMethodInfoAnalysisContext? result;
            while (value is LocalVariable local)
            {
                if (!definitions.TryGetValue(local, out var definition)
                    || definition is not { OpCode: OpCode.Move, Operands: [_, var source] }
                    || !(homes[definition] == homes[consumer] ? positions[definition] < positions[consumer] : dominators.Dominates(homes[definition], homes[consumer]))
                    || !seen.Add(local))
                { value = null; break; }
                if (cache.TryGetValue(local, out result))
                {
                    foreach (var visited in path) cache[visited] = result;
                    return result;
                }
                path.Add(local);
                value = source;
                consumer = definition;
            }
            result = value as RuntimeMethodInfoAnalysisContext;
            foreach (var visited in path) cache[visited] = result;
            return result;
        }
    }

    private static bool TryUnmergePhiGenericCall(
        MethodAnalysisContext method,
        ISILControlFlowGraph cfg,
        Instruction call,
        Immediate address,
        int firstArg,
        X64CallingConventionResolver convention,
        Dictionary<LocalVariable, Instruction> definitions,
        Dictionary<Instruction, Block> homes,
        DominatorInfo dominators)
    {
        if (!homes.TryGetValue(call, out var callBlock) || callBlock.Predecessors.Count < 2)
            return false;

        var callIdx = callBlock.Instructions.IndexOf(call);
        if (callIdx < 0) return false;
        // Require no side-effecting instructions before `call` in `callBlock` (only Phis/Nops/pure register moves).
        for (var i = 0; i < callIdx; i++)
        {
            var pre = callBlock.Instructions[i];
            if (pre.OpCode is OpCode.Phi or OpCode.Nop) continue;
            if (pre.OpCode == OpCode.Move && pre.Operands is [LocalVariable, LocalVariable or Immediate or FloatLiteral or DoubleLiteral or StringLiteral or VectorZeroLiteral])
                continue;
            if (pre.OpCode is OpCode.IntegerInsert or OpCode.IntegerExtract)
                continue;
            return false;
        }

        // Locate a Phi operand in `callBlock` whose incoming edges are all distinct closed ConcreteGenericMethodAnalysisContexts.
        var predCount = callBlock.Predecessors.Count;
        var blockPhis = new Dictionary<LocalVariable, Instruction>();
        foreach (var ins in callBlock.Instructions)
            if (ins.OpCode == OpCode.Phi && ins.Destination is LocalVariable pd && ins.Operands.Count == 1 + predCount)
                blockPhis[pd] = ins;
        if (blockPhis.Count == 0) return false;

        Instruction? methodInfoPhi = null;
        LocalVariable? methodInfoPhiDst = null;
        for (var i = firstArg; i < call.Operands.Count; i++)
        {
            if (call.Operands[i] is LocalVariable lv && blockPhis.TryGetValue(lv, out var phi))
            {
                var allMi = true;
                for (var e = 0; e < predCount; e++)
                {
                    if (EdgeOrigin(phi.Operands[1 + e], callBlock.Predecessors[e], definitions, homes, dominators)
                        is not RuntimeMethodInfoAnalysisContext { RepresentedMethod: ConcreteGenericMethodAnalysisContext })
                    { allMi = false; break; }
                }
                if (allMi)
                {
                    methodInfoPhi = phi;
                    methodInfoPhiDst = lv;
                    break;
                }
            }
        }
        if (methodInfoPhi == null || methodInfoPhiDst == null) return false;

        // Require `methodInfoPhiDst` has no uses outside `call`.
        if (cfg.Instructions.Any(other => !ReferenceEquals(other, call) && DeadCodeEliminator.UsedLocals(other).Contains(methodInfoPhiDst)))
            return false;

        // Validate every incoming edge independently.
        var edgePlans = new List<(ConcreteGenericMethodAnalysisContext Target, Instruction Rebound)>(predCount);
        bool? sharedIsVoid = null;
        string? sharedRetReg = null;
        for (var e = 0; e < predCount; e++)
        {
            var pred = callBlock.Predecessors[e];
            var mi = EdgeOrigin(methodInfoPhi.Operands[1 + e], pred, definitions, homes, dominators);
            if (mi?.RepresentedMethod is not ConcreteGenericMethodAnalysisContext original
                || original.IsPartialInstantiation || original.IsAbstract
                || original.DeclaringType == null || !MetadataValueProof.IsClosedClassToken(original.DeclaringType))
                return false;
            if (original.IsVirtual && !original.IsFinal) return false;
            var isValueTypeInstance = !original.IsStatic && original.DeclaringType.IsValueType;
            var target = RuntimeGenericMethodResolution.Resolve(original.BaseMethodContext,
                original.TypeGenericParameters.ToArray(), original.MethodGenericParameters.ToArray(),
                allowValueTypeReceiver: isValueTypeInstance) as ConcreteGenericMethodAnalysisContext;
            if (target == null || convention.ReturnsViaHiddenBuffer(target)) return false;

            var matchesDirect = target.NativeEntryRegistration is { } regEntry
                && (isValueTypeInstance || regEntry.AdjustorThunkPtr == 0)
                && target.UnderlyingPointer == address.UnsignedValue;
            var matchesComdat = !matchesDirect
                && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var atAddress)
                && atAddress.Count > 0
                && atAddress.All(c => c is ConcreteGenericMethodAnalysisContext cc
                    && ReferenceEquals(cc.BaseMethodContext, original.BaseMethodContext));
            if (!matchesDirect && !matchesComdat) return false;

            if (sharedIsVoid == null) sharedIsVoid = target.IsVoid;
            else if (sharedIsVoid.Value != target.IsVoid) return false;

            if (target.IsVoid)
            {
                if (!(call.OpCode == OpCode.CallVoid
                    || call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable unusedRet
                        && !cfg.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(unusedRet))))
                    return false;
            }
            else
            {
                var retRegName = convention.ReturnRegister(target).Name;
                if (sharedRetReg == null) sharedRetReg = retRegName;
                else if (sharedRetReg != retRegName) return false;
                if (call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable callRet || callRet.Register.Name != retRegName)
                    return false;
            }

            // Build edge-specific call substituting any blockPhis operands with their edge-e incoming operand.
            var edgeOps = new List<IOperand>(call.Operands.Count);
            for (var oi = 0; oi < call.Operands.Count; oi++)
            {
                var op = call.Operands[oi];
                if (oi >= firstArg && op is LocalVariable opLv)
                {
                    if (blockPhis.TryGetValue(opLv, out var pIns))
                    {
                        op = pIns.Operands[1 + e];
                    }
                    else if (definitions.TryGetValue(opLv, out var opDef) && homes.TryGetValue(opDef, out var opBlk) && opBlk == callBlock)
                    {
                        // Operand defined inside callBlock before `call` (e.g. `Move rdx, 0`): substitute constant/external source.
                        if (opDef is { OpCode: OpCode.Move, Operands: [_, Immediate or FloatLiteral or DoubleLiteral or StringLiteral or VectorZeroLiteral] })
                            op = opDef.Operands[1];
                        else if (opDef is { OpCode: OpCode.Move, Operands: [_, LocalVariable extLv] } && (!definitions.TryGetValue(extLv, out var extDef) || !homes.TryGetValue(extDef, out var extBlk) || extBlk != callBlock))
                            op = extLv;
                        else
                            return false;
                    }
                }
                edgeOps.Add(op);
            }

            var rebound = new Instruction(call.Index, target.IsVoid ? OpCode.CallVoid : OpCode.Call,
                target.IsVoid && call.OpCode == OpCode.Call ? [edgeOps[0], .. edgeOps.Skip(2)] : edgeOps)
            {
                NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(),
                NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList(),
            };
            var edgeFirstArg = rebound.OpCode == OpCode.Call ? 2 : 1;

            if (convention.HasRawArgumentLayout(rebound, method.AppContext))
            {
                if (!convention.HasCompleteRawArguments(rebound, target)) return false;
                convention.RemapRawArguments(rebound, target);
            }
            else
            {
                var expected = convention.ResolveForManaged(target);
                if (expected.Any(a => a is not Register) || rebound.NativeArgumentRegisters is not { } ids) return false;
                var expectedNames = expected.Cast<Register>().Select(r => r.Name).ToArray();
                if (ids.Count == expectedNames.Length && ids.SequenceEqual(expectedNames) && convention.HasManagedArgumentLayout(rebound, target))
                { /* exact */ }
                else if (ids.Count > expectedNames.Length && expectedNames.All(n => ids.Contains(n)))
                {
                    var mapped = new List<IOperand>(edgeFirstArg + expectedNames.Length);
                    for (var k = 0; k < edgeFirstArg; k++) mapped.Add(rebound.Operands[k]);
                    foreach (var req in expectedNames)
                    {
                        var idx = ids.IndexOf(req);
                        if (idx < 0 || edgeFirstArg + idx >= rebound.Operands.Count) return false;
                        mapped.Add(rebound.Operands[edgeFirstArg + idx]);
                    }
                    rebound.SetOperands(mapped);
                    rebound.NativeArgumentRegisters = expectedNames.ToList();
                    rebound.NativeStackArgumentOffsets = null;
                }
                else return false;
            }

            var count = target.Parameters.Count + (target.IsStatic ? 0 : 1);
            if (rebound.Operands.Count != edgeFirstArg + count + 1) return false;
            var edgeHidden = EdgeOrigin(rebound.Operands[edgeFirstArg + count], pred, definitions, homes, dominators);
            if (edgeHidden == null || !ReferenceEquals(edgeHidden.RepresentedMethod, original)) return false;

            var expectedRecv = isValueTypeInstance
                ? (TypeAnalysisContext)new ByRefTypeAnalysisContext(target.DeclaringType!)
                : target.DeclaringType!;
            if (!target.IsStatic && !NativeMethodInfoDispatchRecovery.Compatible(rebound.Operands[edgeFirstArg], expectedRecv))
                return false;
            for (var pi = 0; pi < target.Parameters.Count; pi++)
            {
                var pOp = rebound.Operands[edgeFirstArg + (target.IsStatic ? 0 : 1) + pi];
                if (!NativeMethodInfoDispatchRecovery.Compatible(pOp, target.Parameters[pi].ParameterType)
                    && !NativeSharedCallRecovery.ScalarIntegerInput(method, call, pOp, target.Parameters[pi].ParameterType))
                    return false;
            }

            rebound.SetOperand(0, target);
            edgePlans.Add((target, rebound));
        }

        // Verify return-type compatibility across edges when non-void.
        TypeAnalysisContext? mergedRetType = null;
        if (!sharedIsVoid!.Value)
        {
            var allRefs = edgePlans.All(p => !p.Target.ReturnType.IsValueType
                && p.Target.ReturnType is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext));
            if (allRefs)
            {
                mergedRetType = edgePlans[0].Target.ReturnType;
                for (var e = 1; e < edgePlans.Count; e++)
                    mergedRetType = LocalVariables.CommonManagedBaseType(mergedRetType, edgePlans[e].Target.ReturnType);
            }
            else if (edgePlans.All(p => NativeMethodInfoDispatchRecovery.SameType(p.Target.ReturnType, edgePlans[0].Target.ReturnType)))
            {
                mergedRetType = edgePlans[0].Target.ReturnType;
            }
            else
            {
                return false;
            }
        }

        // Hoist each edge's concrete call onto its incoming edge (splitting critical edges with a trampoline if needed).
        var phiRetOperands = new List<IOperand>();
        LocalVariable? callResult = !sharedIsVoid.Value ? (LocalVariable)call.Operands[1] : null;
        if (callResult != null)
        {
            callResult.Type = mergedRetType;
            phiRetOperands.Add(callResult);
        }

        var origPreds = callBlock.Predecessors.ToArray();
        for (var e = 0; e < predCount; e++)
        {
            var pred = origPreds[e];
            var (target, rebound) = edgePlans[e];
            if (callResult != null)
            {
                var edgeRet = new LocalVariable($"unmerged_{call.Index}_{e}",
                    new Register(null, $"TEMP_UNMERGED_RET_{callBlock.ID}_{call.Index}_{e}"), target.ReturnType);
                method.Locals.Add(edgeRet);
                rebound.SetOperand(1, edgeRet);
                phiRetOperands.Add(edgeRet);
            }

            Block insertBlock;
            if (pred.Successors.Count == 1)
            {
                insertBlock = pred;
            }
            else
            {
                // Split critical edge `pred -> callBlock` with a trampoline block.
                insertBlock = new Block { ID = cfg.Blocks.Max(b => b.ID) + 1 };
                insertBlock.Predecessors.Add(pred);
                insertBlock.Successors.Add(callBlock);
                insertBlock.Instructions.Add(new Instruction(-1, OpCode.Jump, callBlock));
                insertBlock.CalculateBlockType();
                cfg.Blocks.Add(insertBlock);

                var succIdx = pred.Successors.IndexOf(callBlock);
                if (succIdx >= 0) pred.Successors[succIdx] = insertBlock;
                callBlock.Predecessors[e] = insertBlock;
                if (pred.Instructions.Count > 0)
                {
                    var term = pred.Instructions[^1];
                    for (var ti = 0; ti < term.Operands.Count; ti++)
                        if (ReferenceEquals(term.Operands[ti], callBlock))
                            term.SetOperand(ti, insertBlock);
                }
            }

            var pos = insertBlock.Instructions.Count;
            if (pos > 0 && !insertBlock.Instructions[pos - 1].IsFallThrough) pos--;
            insertBlock.Instructions.Insert(pos, rebound);
        }

        methodInfoPhi.OpCode = OpCode.Nop;
        methodInfoPhi.SetOperands();

        if (callResult != null)
        {
            call.OpCode = OpCode.Nop;
            call.SetOperands();
            var retPhi = new Instruction(call.Index, OpCode.Phi);
            retPhi.AddOperands(phiRetOperands);
            callBlock.Instructions.Insert(0, retPhi);
        }
        else
        {
            call.OpCode = OpCode.Nop;
            call.SetOperands();
        }
        return true;

        static RuntimeMethodInfoAnalysisContext? EdgeOrigin(IOperand? value, Block edgePred,
            Dictionary<LocalVariable, Instruction> defs, Dictionary<Instruction, Block> insHomes, DominatorInfo doms)
        {
            var seen = new HashSet<LocalVariable>();
            Instruction? curConsumer = null;
            while (value is LocalVariable local && seen.Add(local) && defs.TryGetValue(local, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, var src] }
                && insHomes.TryGetValue(def, out var defBlk)
                && (curConsumer == null
                    ? doms.Dominates(defBlk, edgePred)
                    : (defBlk == insHomes[curConsumer]
                        ? defBlk.Instructions.IndexOf(def) < defBlk.Instructions.IndexOf(curConsumer)
                        : doms.Dominates(defBlk, insHomes[curConsumer]))))
            {
                value = src;
                curConsumer = def;
            }
            return value as RuntimeMethodInfoAnalysisContext;
        }
    }

    // Recovers MethodInfo*-free calls to a concrete closed generic instance method (e.g.
    // `RepeatedField<int>.get_Item(int)` or `List<DubbingSourceProperty>.RemoveAt(int)`) whose
    // native body is proven NOT to read its trailing MethodInfo* argument register.
    private static bool TryRecoverMethodInfoFreeConcreteGenericInstanceCall(
        MethodAnalysisContext method,
        ISILControlFlowGraph cfg,
        Instruction call,
        ulong address,
        int firstArg,
        X64CallingConventionResolver convention,
        ref X86RegisterInputs? regInputs)
    {
        if (!method.AppContext.MethodsByAddress.TryGetValue(address, out var atAddress) || atAddress.Count == 0)
            return false;
        if (!atAddress.Any(c => c is ConcreteGenericMethodAnalysisContext))
            return false;

        IOperand? rcxOp = null;
        if (call.NativeArgumentRegisters is { } regs)
        {
            var rcxIdx = regs.IndexOf("rcx");
            if (rcxIdx >= 0 && firstArg + rcxIdx < call.Operands.Count) rcxOp = call.Operands[firstArg + rcxIdx];
        }
        else if (firstArg < call.Operands.Count)
        {
            rcxOp = call.Operands[firstArg];
        }
        if (rcxOp is not LocalVariable { Type: GenericInstanceTypeAnalysisContext recvGit }
            || !MetadataValueProof.IsClosedClassToken(recvGit) || recvGit.IsValueType)
            return false;

        var matched = new List<(ConcreteGenericMethodAnalysisContext Target, Instruction Rebound)>();
        foreach (var cand in atAddress.OfType<ConcreteGenericMethodAnalysisContext>())
        {
            if (cand.IsStatic || cand.IsAbstract || cand.IsPartialInstantiation || cand.MethodGenericParameters.Count != 0)
                continue;
            if (cand.DeclaringType == null || !NativeMethodInfoDispatchRecovery.SameType(cand.DeclaringType, recvGit))
                continue;
            if (cand.IsVirtual && !cand.IsFinal) continue;
            if (convention.ReturnsViaHiddenBuffer(cand)) continue;
            if (cand.IsVoid
                ? !(call.OpCode == OpCode.CallVoid
                    || call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable unusedRet
                        && !cfg.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(unusedRet)))
                : call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
                    || result.Register.Name != convention.ReturnRegister(cand).Name)
                continue;

            var expected = convention.ResolveForManaged(cand);
            // Prove the trailing hidden MethodInfo* register is never read by `address`.
            if (expected.LastOrDefault() is not Register hiddenReg) continue;
            var nativeHidden = hiddenReg.Name switch
            {
                "rcx" => Iced.Intel.Register.RCX,
                "rdx" => Iced.Intel.Register.RDX,
                "r8" => Iced.Intel.Register.R8,
                "r9" => Iced.Intel.Register.R9,
                _ => Iced.Intel.Register.None,
            };
            if (nativeHidden == Iced.Intel.Register.None) continue;
            regInputs ??= X86RegisterInputs.ForApplication(method.AppContext);
            if (regInputs?.DoesNotRead(address, nativeHidden) != true) continue;

            var managedExpected = expected.Take(expected.Length - 1).ToArray();
            if (managedExpected.Any(a => a is not Register)) continue;
            var managedNames = managedExpected.Cast<Register>().Select(r => r.Name).ToArray();

            var rebound = new Instruction(call.Index, cand.IsVoid ? OpCode.CallVoid : OpCode.Call,
                cand.IsVoid && call.OpCode == OpCode.Call ? [call.Operands[0], .. call.Operands.Skip(2)] : call.Operands.ToList())
            {
                NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(),
                NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList(),
            };
            var rFirstArg = rebound.OpCode == OpCode.Call ? 2 : 1;

            if (rebound.NativeArgumentRegisters is { } ids)
            {
                if (!managedNames.All(ids.Contains)) continue;
                var mapped = new List<IOperand>(rFirstArg + managedNames.Length);
                for (var k = 0; k < rFirstArg; k++) mapped.Add(rebound.Operands[k]);
                var ok = true;
                foreach (var req in managedNames)
                {
                    var idx = ids.IndexOf(req);
                    if (idx < 0 || rFirstArg + idx >= rebound.Operands.Count) { ok = false; break; }
                    mapped.Add(rebound.Operands[rFirstArg + idx]);
                }
                if (!ok) continue;
                rebound.SetOperands(mapped);
            }
            else if (rebound.Operands.Count < rFirstArg + managedNames.Length)
            {
                continue;
            }
            else if (rebound.Operands.Count > rFirstArg + managedNames.Length)
            {
                var trimmed = rebound.Operands.Take(rFirstArg + managedNames.Length).ToList();
                rebound.SetOperands(trimmed);
            }

            if (rebound.Operands.Count != rFirstArg + 1 + cand.Parameters.Count) continue;
            if (!NativeMethodInfoDispatchRecovery.Compatible(rebound.Operands[rFirstArg], recvGit)) continue;
            var paramsOk = true;
            for (var pi = 0; pi < cand.Parameters.Count; pi++)
            {
                var pOp = rebound.Operands[rFirstArg + 1 + pi];
                if (!NativeMethodInfoDispatchRecovery.Compatible(pOp, cand.Parameters[pi].ParameterType)
                    && !NativeSharedCallRecovery.ScalarIntegerInput(method, call, pOp, cand.Parameters[pi].ParameterType))
                { paramsOk = false; break; }
            }
            if (!paramsOk) continue;

            rebound.SetOperand(0, cand);
            rebound.NativeArgumentRegisters = null;
            rebound.NativeStackArgumentOffsets = null;
            matched.Add((cand, rebound));
        }

        if (matched.Count != 1) return false;
        var (chosen, chosenRebound) = matched[0];
        call.OpCode = chosenRebound.OpCode;
        call.SetOperands(chosenRebound.Operands.ToList());
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
        if (!chosen.IsVoid && call.Operands[1] is LocalVariable retLocal)
            retLocal.Type ??= chosen.ReturnType;
        return true;
    }

    private static bool DerivesFrom(TypeAnalysisContext derived, TypeAnalysisContext ancestor)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (var cur = derived.BaseType; cur != null && seen.Add(cur); cur = cur.BaseType)
            if (NativeMethodInfoDispatchRecovery.SameType(cur, ancestor))
                return true;
        return false;
    }
}
