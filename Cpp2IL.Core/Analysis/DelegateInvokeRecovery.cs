using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

//Recovers IndirectCall (call reg) for delegate invoke back to actual calls on Invoke
public static class DelegateInvokeRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var invokeImplOffset = (int)Il2CppRuntimeOffsets.DelegateInvokeImpl(method.AppContext);
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var mTargetOffset = ptrSize * 4;
        var methodCodeOffset = ptrSize * 8;

        var definitions = new Dictionary<LocalVariable, Instruction>();
        var multiDef = new HashSet<LocalVariable>();
        foreach (var b in cfg.Blocks)
        foreach (var ins in b.Instructions)
        {
            if (ins.Destination is not LocalVariable d) continue;
            if (multiDef.Contains(d)) continue;
            if (definitions.ContainsKey(d))
            {
                definitions.Remove(d);
                multiDef.Add(d);
            }
            else
            {
                definitions[d] = ins;
            }
        }

        foreach (var block in cfg.Blocks)
        {
            for (var idx = 0; idx < block.Instructions.Count; idx++)
            {
                var instruction = block.Instructions[idx];
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                    continue;

                if (GetInvokeImplOwner(instruction, definitions, invokeImplOffset) is not { } delegateLocal
                    || delegateLocal.Type is not { } delegateType || !IsDelegateType(delegateType))
                    continue;

                var invoke = ResolveInvokeMethod(delegateType);
                if (invoke == null)
                    continue;

                if (instruction.OpCode == OpCode.IndirectCall)
                    RewriteAsInvoke(method, instruction, delegateLocal, invoke, definitions, mTargetOffset, methodCodeOffset);
                else
                    RewriteTailJumpAsInvoke(method, block, idx, instruction, delegateLocal, invoke, definitions, mTargetOffset, methodCodeOffset);
            }
        }
    }

    private static bool IsDelegateType(TypeAnalysisContext type) =>
        type is GenericInstanceTypeAnalysisContext genericInstance ? genericInstance.GenericType.IsDelegate : type.IsDelegate;

    private static MethodAnalysisContext? ResolveInvokeMethod(TypeAnalysisContext delegateType)
    {
        if (delegateType is GenericInstanceTypeAnalysisContext genericInstance)
        {
            var baseInvoke = genericInstance.GenericType.Methods.FirstOrDefault(m => m.Name == "Invoke");
            return baseInvoke == null ? null : new ConcreteGenericMethodAnalysisContext(baseInvoke, genericInstance.GenericArguments, []);
        }

        return delegateType.Methods.FirstOrDefault(m => m.Name == "Invoke");
    }

    // The address being called, whether it is a raw MemoryOperand or already resolved to FieldReference(invoke_impl),
    // either folded into call.Operands[0] or moved into a single-def LocalVariable chain.
    private static LocalVariable? GetInvokeImplOwner(Instruction call, Dictionary<LocalVariable, Instruction> definitions, int invokeImplOffset)
    {
        if (call.Operands.Count == 0)
            return null;

        var target = call.Operands[0];
        var visited = new HashSet<LocalVariable>();
        while (target is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var def)
            && def is { OpCode: OpCode.Move, Operands: [_, var src] })
        {
            target = src;
        }

        if (target is MemoryOperand { Base: LocalVariable memOwner, Index: null, Scale: 0 } mem && mem.Addend == invokeImplOffset)
            return memOwner;

        if (target is FieldReference { Field.IsStatic: false, Local: LocalVariable fieldOwner } fr
            && (fr.Offset == invokeImplOffset || fr.Field.Name == "invoke_impl"))
            return fieldOwner;

        return null;
    }

    private static bool IsDelegateReceiverOperand(IOperand op, LocalVariable delegateLocal,
        Dictionary<LocalVariable, Instruction> definitions, int mTargetOffset, int methodCodeOffset)
    {
        var seen = new HashSet<LocalVariable>();
        var current = op;
        while (current is LocalVariable local && seen.Add(local))
        {
            if (ReferenceEquals(local, delegateLocal)) return true;
            if (!definitions.TryGetValue(local, out var def) || def is not { OpCode: OpCode.Move, Operands: [_, var src] })
                break;
            current = src;
        }
        if (current is MemoryOperand { Base: LocalVariable memBase, Index: null, Scale: 0 } mem
            && ReferenceEquals(memBase, delegateLocal)
            && (mem.Addend == methodCodeOffset || mem.Addend == mTargetOffset))
            return true;
        if (current is FieldReference { Field.IsStatic: false, Local: LocalVariable fieldBase } fr
            && ReferenceEquals(fieldBase, delegateLocal)
            && (fr.Offset == methodCodeOffset || fr.Offset == mTargetOffset || fr.Field.Name is "method_code" or "m_target" or "invoke_impl_this"))
            return true;
        return false;
    }

    private static void RewriteAsInvoke(MethodAnalysisContext method, Instruction call, LocalVariable delegateLocal, MethodAnalysisContext invoke,
        Dictionary<LocalVariable, Instruction> definitions, int mTargetOffset, int methodCodeOffset)
    {
        if (invoke.AppContext.InstructionSet.CallingConventionResolver is not { } callingConventions
            || !callingConventions.HasRawArgumentLayout(call, invoke.AppContext))
            return;

        var returnsViaBuffer = callingConventions.ReturnsViaHiddenBufferInCaller(invoke, method);
        var thisSlotOffset = returnsViaBuffer && callingConventions.HasHiddenBufferArgumentSlot ? 1 : 0;
        var rawReceiverIdx = 2 + thisSlotOffset;
        if (rawReceiverIdx >= call.Operands.Count)
            return;

        if (!IsDelegateReceiverOperand(call.Operands[rawReceiverIdx], delegateLocal, definitions, mTargetOffset, methodCodeOffset))
            return;

        // Verify the entire ABI layout before replacing any native operands.
        // The receiver register holds invoke_impl_this rather than the delegate.
        var argBase = invoke.IsVoid ? 1 : 2;
        var operands = call.Operands.ToList();
        if (invoke.IsVoid) operands.RemoveAt(1);
        operands[0] = invoke;
        var rawBufferOp = returnsViaBuffer && thisSlotOffset == 1 ? operands[argBase] : null;
        operands[argBase + thisSlotOffset] = delegateLocal;
        var probe = new Instruction(call.Index, invoke.IsVoid ? OpCode.CallVoid : OpCode.Call, operands)
        {
            NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(),
            NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList(),
            NativeStackArgumentWidths = call.NativeStackArgumentWidths?.ToList(),
        };
        if (!callingConventions.HasCompleteRawArgumentsInCaller(probe, invoke, method)) return;

        callingConventions.RemapRawArgumentsInCaller(probe, invoke, method);
        if (returnsViaBuffer)
        {
            if (!probe.HasNativeReturnBuffer)
            {
                if (callingConventions.HiddenReturnBufferRegisterInCaller(invoke, method) is not { } bufferRegister) return;
                probe.AddOperands([bufferRegister]);
                probe.HasNativeReturnBuffer = true;
            }
            if (rawBufferOp != null)
                probe.SetOperand(probe.Operands.Count - 1, rawBufferOp);
        }
        call.OpCode = probe.OpCode;
        call.IsVirtualCall = true;
        call.SetOperands(probe.Operands.ToList());
        call.HasNativeReturnBuffer = probe.HasNativeReturnBuffer;
        call.NativeArgumentRegisters = probe.NativeArgumentRegisters;
        call.NativeStackArgumentOffsets = probe.NativeStackArgumentOffsets;
        call.NativeStackArgumentWidths = probe.NativeStackArgumentWidths;
    }

    private static void RewriteTailJumpAsInvoke(MethodAnalysisContext method, Graphs.Block block, int idx,
        Instruction call, LocalVariable delegateLocal, MethodAnalysisContext invoke,
        Dictionary<LocalVariable, Instruction> definitions, int mTargetOffset, int methodCodeOffset)
    {
        if (idx != block.Instructions.Count - 1)
            return;
        if (invoke.AppContext.InstructionSet.CallingConventionResolver is not { } callingConventions
            || callingConventions.ReturnsViaHiddenBuffer(invoke)
            || !callingConventions.HasRawArgumentLayout(call, invoke.AppContext))
            return;

        if (!method.IsVoid)
        {
            if (invoke.IsVoid || !NativeMethodInfoDispatchRecovery.SameType(invoke.ReturnType, method.ReturnType))
                return;
        }

        if (call.Operands.Count <= 2)
            return;
        if (!IsDelegateReceiverOperand(call.Operands[2], delegateLocal, definitions, mTargetOffset, methodCodeOffset))
            return;

        // Build a probe instruction with the raw arguments so we can verify complete raw argument layout before mutating.
        var rawArgs = call.Operands.Skip(2).ToList();
        rawArgs[0] = delegateLocal;

        LocalVariable? tailResult = null;
        var ops = new List<IOperand>();
        ops.Add(invoke);
        if (!invoke.IsVoid)
        {
            var retReg = callingConventions.ReturnRegister(invoke);
            tailResult = new LocalVariable("delegateTailResult_" + call.Index, new Register(null, retReg.Name + "_del_" + call.Index), invoke.ReturnType);
            ops.Add(tailResult);
        }
        ops.AddRange(rawArgs);

        var probe = new Instruction(call.Index, invoke.IsVoid ? OpCode.CallVoid : OpCode.Call, ops)
        {
            NativeArgumentRegisters = call.NativeArgumentRegisters?.ToList(),
            NativeStackArgumentOffsets = call.NativeStackArgumentOffsets?.ToList(),
            NativeStackArgumentWidths = call.NativeStackArgumentWidths?.ToList(),
        };
        if (!callingConventions.HasCompleteRawArguments(probe, invoke))
            return;
        callingConventions.RemapRawArguments(probe, invoke);

        if (tailResult != null)
            method.Locals.Add(tailResult);

        call.OpCode = probe.OpCode;
        call.IsVirtualCall = true;
        call.SetOperands(probe.Operands.ToList());
        call.NativeArgumentRegisters = probe.NativeArgumentRegisters;
        call.NativeStackArgumentOffsets = probe.NativeStackArgumentOffsets;
        call.NativeStackArgumentWidths = probe.NativeStackArgumentWidths;

        var retIns = method.IsVoid
            ? new Instruction(call.Index, OpCode.Return)
            : new Instruction(call.Index, OpCode.Return, tailResult!);
        block.Instructions.Add(retIns);
        block.CalculateBlockType();
    }
}
