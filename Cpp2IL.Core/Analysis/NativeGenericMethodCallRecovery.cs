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
                if (original.IsPartialInstantiation || original.IsAbstract || original.IsVirtual && !original.IsFinal
                    || original.DeclaringType == null || !MetadataValueProof.IsClosedClassToken(original.DeclaringType)
                    || !original.IsStatic && original.DeclaringType.IsValueType) continue;
                var target = RuntimeGenericMethodResolution.Resolve(original.BaseMethodContext,
                    original.TypeGenericParameters.ToArray(), original.MethodGenericParameters.ToArray());
                if (target is not ConcreteGenericMethodAnalysisContext { NativeEntryRegistration: { AdjustorThunkPtr: 0 } }
                    || target.UnderlyingPointer != address.UnsignedValue || convention.ReturnsViaHiddenBuffer(target)) continue;
                if (target.IsVoid ? call.OpCode != OpCode.CallVoid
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
                    if (expected.Any(argument => argument is not Register) || !convention.HasManagedArgumentLayout(rebound, target)
                        || rebound.NativeArgumentRegisters is not { } identities || identities.Count != expected.Length
                        || !identities.SequenceEqual(expected.Cast<Register>().Select(register => register.Name))) continue;
                }
                var count = target.Parameters.Count + (target.IsStatic ? 0 : 1);
                if (rebound.Operands.Count != firstArg + count + 1
                    || Origin(rebound.Operands[firstArg + count], call) is not { } hidden
                    || !ReferenceEquals(hidden.RepresentedMethod, original)) continue;
                if (!target.IsStatic && !NativeMethodInfoDispatchRecovery.Compatible(rebound.Operands[firstArg], target.DeclaringType!)) continue;
                if (target.Parameters.Where((parameter, index) => !Compatible(
                    rebound.Operands[firstArg + (target.IsStatic ? 0 : 1) + index], parameter.ParameterType)).Any()) continue;
                rebound.SetOperand(0, target);
                call.SetOperands(rebound.Operands.ToList());
                call.NativeArgumentRegisters = rebound.NativeArgumentRegisters;
                call.NativeStackArgumentOffsets = rebound.NativeStackArgumentOffsets;
                changed = true;
                break;
            }

            bool Compatible(IOperand value, TypeAnalysisContext expected) => NativeMethodInfoDispatchRecovery.Compatible(value, expected)
                // MOV EAX and dword extraction use Int64 scratch locals. Only
                // their proven written bits become the declared integer input;
                // IntegerCallArgumentRecovery keeps the projection before IL.
                || IntegerSignature.WidthOf(expected) == 32 && NativeSharedCallRecovery.DwordInput(method, call, value);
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
}
