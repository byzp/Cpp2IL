using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

internal static class NativeInterfaceCallRecovery
{
    internal static bool Run(MethodAnalysisContext method, Func<ulong, bool>? isInvoker = null)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.AppContext.InstructionSet is not X86InstructionSet
            || method.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention) return false;
        var cfg = method.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var changed = false;
        foreach (var call in cfg.Instructions)
        {
            if (call.OpCode != OpCode.Call || call.IsVirtualCall || call.IsNonReturning || call.HasNativeReturnBuffer
                || call.Operands is not [Immediate { UnsignedValue: not 0 } address, LocalVariable result, ..]
                || !convention.HasRawArgumentLayout(call, method.AppContext)
                || call.Operands.Skip(2).Any(DeadCodeEliminator.MayFault)) continue;
            // Complete raw identities select incoming CX, RDX and R8. Their
            // copied local names cannot identify the original physical slots.
            var slot = LowWord(call.Operands[2], definitions, new HashSet<LocalVariable>());
            var type = MetadataValueProof.ExactType(call.Operands[3], definitions);
            var receiver = call.Operands[4];
            if (slot == null || type == null || !(type.IsInterface || type is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true })
                || !NativeMethodInfoDispatchRecovery.Compatible(receiver, type)) continue;
            var owner = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : type;
            var targets = owner.Methods.Where(candidate => candidate.Definition?.slot == slot.Value).ToArray();
            if (targets is not [{ } target] || target.IsStatic || target.Parameters.Count != 0 || target.GenericParameters.Count != 0) continue;
            if (type is GenericInstanceTypeAnalysisContext closed)
                target = new ConcreteGenericMethodAnalysisContext(target, closed.GenericArguments, []);
            if (!target.IsVoid && target.ReturnType.IsValueType && !target.ReturnType.IsEnumType && NativeScalarValueLayout.Width(target.ReturnType) == null
                || convention.ReturnsViaHiddenBuffer(target) || convention.ReturnRegister(target).Name != result.Register.Name
                || (isInvoker ?? X86InterfaceInvoker.ForApplication(method.AppContext).IsInvoker)(address.UnsignedValue) != true) continue;
            // CLR interface dispatch supplies the actual implementation's
            // hidden MethodInfo. No native lookup argument or initializer is
            // replaced with a default. CallResultRecovery handles void RAX.
            call.SetOperands(target, result, receiver);
            call.NativeArgumentRegisters = null;
            call.NativeStackArgumentOffsets = null;
            call.IsVirtualCall = true;
            changed = true;
        }
        if (changed) CallResultRecovery.Run(method);
        return changed;
    }

    private static int? LowWord(IOperand operand, Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> seen)
    {
        if (operand is Immediate literal) return (ushort)literal.Value;
        if (operand is not LocalVariable local || seen.Count >= 64 || !seen.Add(local) || !definitions.TryGetValue(local, out var definition)) return null;
        return definition switch
        {
            { OpCode: OpCode.Move, Operands: [_, var source] } => LowWord(source, definitions, seen),
            { OpCode: OpCode.IntegerInsert, Operands: [_, _, var value, Immediate { Value: 16 or 32 or 64 }, Immediate { Value: 0 }] }
                => LowWord(value, definitions, seen),
            { OpCode: OpCode.IntegerExtract, Operands: [_, var source, Immediate { Value: 16 or 32 or 64 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                => LowWord(source, definitions, seen),
            _ => null,
        };
    }
}
