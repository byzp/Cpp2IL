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
        if (!cfg.Instructions.Any(instruction => instruction.Operands.OfType<RuntimeMethodInfoAnalysisContext>()
            .Any(info => info.RepresentedMethod is ConcreteGenericMethodAnalysisContext))) return false;
        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        if (convention == null) return false;
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var homes = cfg.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var dominators = new DominatorInfo(cfg);
        var changed = false;
        foreach (var call in cfg.Instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
                || call.Operands is not [Immediate { UnsignedValue: not 0 } address, ..]) continue;
            var firstArg = call.OpCode == OpCode.Call ? 2 : 1;
            var origins = call.Operands.Skip(firstArg).Select(value => Origin(value, call)).OfType<RuntimeMethodInfoAnalysisContext>()
                .Select(info => info.RepresentedMethod).OfType<ConcreteGenericMethodAnalysisContext>().Distinct().ToArray();
            foreach (var original in origins)
            {
                if (original.IsPartialInstantiation || original.IsAbstract
                    || original.DeclaringType == null || !MetadataValueProof.IsClosedClassToken(original.DeclaringType)) continue;
                var isBaseVirtualCall = original.IsVirtual && !original.IsFinal;
                if (isBaseVirtualCall && (method.IsStatic || method.DeclaringType == null
                    || !DerivesFrom(method.DeclaringType, original.DeclaringType))) continue;
                var isValueTypeInstance = !original.IsStatic && original.DeclaringType.IsValueType;
                var target = RuntimeGenericMethodResolution.Resolve(original.BaseMethodContext,
                    original.TypeGenericParameters.ToArray(), original.MethodGenericParameters.ToArray(),
                    allowValueTypeReceiver: isValueTypeInstance);
                var matchesDirect = target is ConcreteGenericMethodAnalysisContext { NativeEntryRegistration: { } regEntry }
                    && (isValueTypeInstance || regEntry.AdjustorThunkPtr == 0)
                    && target.UnderlyingPointer == address.UnsignedValue;
                var matchesComdat = !matchesDirect && target is ConcreteGenericMethodAnalysisContext
                    && method.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var atAddress)
                    && atAddress.Count > 0
                    && atAddress.All(c => c is ConcreteGenericMethodAnalysisContext cc
                        && ReferenceEquals(cc.BaseMethodContext, original.BaseMethodContext));
                if ((!matchesDirect && !matchesComdat) || target == null || convention.ReturnsViaHiddenBuffer(target)) continue;
                if (target.IsVoid ? !(call.OpCode == OpCode.CallVoid
                        || call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable unusedRet
                            && !cfg.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(unusedRet)))
                    : call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
                        || result.Register.Name != convention.ReturnRegister(target).Name) continue;
                if (cfg.Instructions.Any(instruction => (instruction.OpCode is OpCode.AtomicOr or OpCode.CompareExchange
                        ? instruction.Operands.ElementAtOrDefault(1) : instruction.Destination) is MemoryOperand storage
                    && Origin(storage.Base, instruction) is { } written && ReferenceEquals(written.RepresentedMethod, original))) continue;
                var rebound = new Instruction(call.Index, call.OpCode, call.Operands.ToList())
                { NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(), NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList() };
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
                    // Clear stale Int32/Int64 placeholder copies so downstream LocalVariables propagates `elementType`.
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
                call.SetOperands(rebound.Operands.ToList());
                call.NativeArgumentRegisters = rebound.NativeArgumentRegisters;
                call.NativeStackArgumentOffsets = rebound.NativeStackArgumentOffsets;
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
                    if ((addressed.Type == null
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt64Type)
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt32Type))
                        && OnlyZeroInitialized(addressed))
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
                    if (ins is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) return false;
                }
                return true;
            }
        }
        return changed;

        RuntimeMethodInfoAnalysisContext? Origin(IOperand? value, Instruction consumer)
        {
            var seen = new HashSet<LocalVariable>();
            while (value is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] }
                && (homes[definition] == homes[consumer]
                    ? homes[definition].Instructions.IndexOf(definition) < homes[consumer].Instructions.IndexOf(consumer)
                    : dominators.Dominates(homes[definition], homes[consumer])))
            { value = source; consumer = definition; }
            return value as RuntimeMethodInfoAnalysisContext;
        }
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
