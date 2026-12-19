using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;
using N = Iced.Intel;

namespace Cpp2IL.Core.Analysis;

// A generic alias at an address does not make an unrelated ordinary receiver
// generic. Keep related generic candidates deferred, and prove the ordinary
// signature's complete physical inputs and its actual/unused MethodInfo.
internal static class NativeOrdinarySharedCallRecovery
{
    internal static bool Run(MethodAnalysisContext caller) => Run(caller, X86RegisterInputs.ForApplication(caller.AppContext));

    internal static bool Run(MethodAnalysisContext caller, X86RegisterInputs? inputs, Func<ulong, long, bool>? stackDoesNotRead = null)
    {
        if (!NativeGenericMethodCallRecovery.IsSupported(caller.AppContext)) return false;
        var changed = false;
        foreach (var call in caller.ControlFlowGraph!.Instructions)
            if (call.IsCall && call.Operands is [Immediate { UnsignedValue: not 0 } address, ..]
                && caller.AppContext.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
                && candidates.Any(candidate => candidate is ConcreteGenericMethodAnalysisContext))
                changed |= TryResolve(caller, call, candidates, inputs, stackDoesNotRead);
        return changed;
    }

    internal static bool TryResolve(MethodAnalysisContext caller, Instruction call, List<MethodAnalysisContext> candidates,
        X86RegisterInputs? inputs, Func<ulong, long, bool>? stackDoesNotRead = null)
    {
        if (!NativeGenericMethodCallRecovery.IsSupported(caller.AppContext) || call.IsVirtualCall || call.HasNativeReturnBuffer
            || call.IsNonReturning || call.Operands is not [Immediate { UnsignedValue: not 0 } address, ..]
            || caller.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention) return false;
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.ElementAtOrDefault(first) is not LocalVariable { Type: { IsValueType: false } receiverType } receiver
            || !convention.HasRawArgumentLayout(call, caller.AppContext)) return false;
        MethodAnalysisContext? target = null;
        for (var type = receiverType; type != null && target == null; type = type.BaseType)
        {
            var matches = candidates.Where(candidate => !candidate.IsStatic && MetadataResolver.IsSameType(candidate.DeclaringType, type)).ToList();
            if (matches.Count == 0) continue;
            if (matches.Any(candidate => candidate is ConcreteGenericMethodAnalysisContext || candidate.GenericParameters.Count != 0
                || candidate.DeclaringType?.GenericParameters.Count != 0)) return false;
            if (matches.Count > 1 && caller.Name == ".ctor" && receiver.IsThis) matches = matches.Where(candidate => candidate.Name == ".ctor").ToList();
            if (matches.Count != 1) return false;
            target = matches[0];
        }
        if (target == null || target.UnderlyingPointer != address.UnsignedValue || target.IsAbstract || target.IsVirtual && !target.IsFinal
            || (target.Attributes & System.Reflection.MethodAttributes.PinvokeImpl) != 0 || convention.ReturnsViaHiddenBuffer(target)
            || target.Parameters.Any(parameter => parameter.ParameterType.IsValueType && !parameter.ParameterType.IsEnumType
                && NativeScalarValueLayout.Width(parameter.ParameterType) == null)
            || !target.IsVoid && (call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
                || result.Register.Name != convention.ReturnRegister(target).Name)) return false;
        var count = target.Parameters.Count + 1;
        var expected = convention.ResolveForManaged(target);
        if (expected.Length != count + 1) return false;
        var arguments = expected.Take(count).Select(Physical).ToArray();
        if (arguments.Any(value => value == null) || !NativeMethodInfoDispatchRecovery.Compatible(arguments[0]!, target.DeclaringType!)
            || target.Parameters.Where((parameter, index) => !NativeMethodInfoDispatchRecovery.Compatible(arguments[index + 1]!, parameter.ParameterType)
                && !(IntegerSignature.WidthOf(parameter.ParameterType) == 32
                    && NativeSharedCallRecovery.DwordInput(caller, call, arguments[index + 1]!))).Any()) return false;
        var metadata = Physical(expected[count]);
        var origin = metadata == null ? null : Origin(metadata);
        if (origin != null)
        {
            if (!ReferenceEquals(origin.RepresentedMethod, target)) return false;
        }
        else
        {
            if (metadata is LocalVariable { Type: RuntimeMethodInfoAnalysisContext unknown }
                && (unknown.RepresentedMethod is ConcreteGenericMethodAnalysisContext || unknown.RepresentedMethod.GenericParameters.Count != 0
                    || unknown.RepresentedMethod.DeclaringType?.GenericParameters.Count != 0)) return false;
            var unused = expected[count] switch
            {
                Register register => inputs?.DoesNotRead(address.UnsignedValue, Native(register.Name)) == true,
                StackOffset slot => stackDoesNotRead?.Invoke(address.UnsignedValue, slot.Offset + 8)
                    ?? X86LeafStackInputs.DoesNotRead((PE)caller.AppContext.Binary, address.UnsignedValue, slot.Offset + 8),
                _ => false,
            };
            if (!unused) return false;
        }
        // Build the exact managed projection only after every input succeeds.
        // Missing stack MethodInfo can disappear solely with the proof above;
        // ordinary parameters are never truncated or supplied with defaults.
        var operands = call.Operands.Take(first).ToList(); operands[0] = target;
        operands.AddRange(arguments.Select(value => value!)); if (metadata != null) operands.Add(metadata);
        call.SetOperands(operands); call.NativeArgumentRegisters = null; call.NativeStackArgumentOffsets = null;
        return true;

        IOperand? Physical(IOperand expectedInput)
        {
            if (expectedInput is Register register)
            {
                var index = call.NativeArgumentRegisters?.IndexOf(register.Name)
                    ?? Array.IndexOf(new[] { "rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3" }, register.Name);
                return index is >= 0 and < 8 ? call.Operands.ElementAtOrDefault(first + index) : null;
            }
            if (expectedInput is StackOffset slot && call.NativeStackArgumentOffsets?.IndexOf(slot.Offset) is >= 0 and var stackIndex)
                return call.Operands.ElementAtOrDefault(first + 8 + stackIndex);
            return null;
        }

        RuntimeMethodInfoAnalysisContext? Origin(IOperand value)
        {
            var definitions = MetadataValueProof.Definitions(caller.ControlFlowGraph!.Instructions);
            var homes = caller.ControlFlowGraph.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
                .ToDictionary(pair => pair.instruction, pair => pair.block);
            var dominators = new DominatorInfo(caller.ControlFlowGraph);
            var consumer = call; var seen = new HashSet<LocalVariable>();
            while (value is LocalVariable local)
            {
                if (!seen.Add(local) || !definitions.TryGetValue(local, out var definition)
                    || !homes.TryGetValue(definition, out var definitionBlock) || !homes.TryGetValue(consumer, out var consumerBlock)
                    || (definitionBlock == consumerBlock ? definitionBlock.Instructions.IndexOf(definition) >= definitionBlock.Instructions.IndexOf(consumer)
                        : !dominators.Dominates(definitionBlock, consumerBlock))
                    || definition is not { OpCode: OpCode.Move, Operands: [_, var source] }) return null;
                value = source; consumer = definition;
            }
            return value as RuntimeMethodInfoAnalysisContext;
        }
    }

    private static N.Register Native(string name) => name switch { "rcx" => N.Register.RCX, "rdx" => N.Register.RDX,
        "r8" => N.Register.R8, "r9" => N.Register.R9, "xmm0" => N.Register.XMM0, "xmm1" => N.Register.XMM1,
        "xmm2" => N.Register.XMM2, "xmm3" => N.Register.XMM3, _ => N.Register.None };
}
