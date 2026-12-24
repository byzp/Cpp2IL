using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Bind a native return slot only after the actual managed signature is known.
internal static class CallResultRecovery
{
    internal static void Run(MethodAnalysisContext method)
    {
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var call in block.Instructions.ToList())
        {
            if (!call.IsCall || call.Operands[0] is not MethodAnalysisContext target || call.IsNonReturning) continue;
            var index = block.Instructions.IndexOf(call);
            if (call is { OpCode: OpCode.Call, Operands: [_, LocalVariable result, ..] } && target.IsVoid)
            {
                call.OpCode = OpCode.CallVoid;
                call.RemoveOperandAt(1);
                block.Instructions.Insert(index + 1, new Instruction(call.Index, OpCode.UnknownValue, result, new StringLiteral("return register of a void call")) { NativeValueProducer = call });
            }
            else if (call.OpCode == OpCode.CallVoid && !target.IsVoid && index + 1 < block.Instructions.Count
                && block.Instructions[index + 1] is { OpCode: OpCode.UnknownValue, Operands: [LocalVariable slot, _] } unknown
                && ReferenceEquals(unknown.NativeValueProducer, call)
                && target.ReturnType.FullName is "System.Int64" or "System.UInt64"
                && target.AppContext.InstructionSet.CallingConventionResolver?.ReturnRegister(target).Number == slot.Register.Number)
            {
                call.OpCode = OpCode.Call;
                call.SetOperands([call.Operands[0], slot, ..call.Operands.Skip(1)]);
                slot.Type = target.ReturnType;
                unknown.OpCode = OpCode.Nop;
                unknown.SetOperands();
            }
            else if (call is { OpCode: OpCode.Call, HasNativeReturnBuffer: false, Operands: [_, LocalVariable oldResult, ..] }
                && !target.IsVoid
                && target.AppContext.InstructionSet.CallingConventionResolver?.ReturnRegister(target) is { Name: "xmm0" }
                && oldResult.Register.Name != "xmm0"
                && index + 1 < block.Instructions.Count
                && block.Instructions[index + 1] is { OpCode: OpCode.UnknownValue, Operands: [LocalVariable xmmSlot, _] } xmmUnknown
                && ReferenceEquals(xmmUnknown.NativeValueProducer, call)
                && xmmSlot.Register.Name == "xmm0")
            {
                call.SetOperand(1, xmmSlot);
                xmmSlot.Type = target.ReturnType;
                xmmUnknown.SetOperands(oldResult, new StringLiteral("unused integer return register of a floating call"));
            }
        }
    }
}
