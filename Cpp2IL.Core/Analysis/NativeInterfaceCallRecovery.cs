using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

internal static class NativeInterfaceCallRecovery
{
    private static readonly X86InterfaceInvoker.Descriptor ZeroArgDynamic = new(null, 0, []);

    internal static bool Run(MethodAnalysisContext method, Func<ulong, bool>? isInvoker = null)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } pe || method.AppContext.InstructionSet is not X86InstructionSet
            || method.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention) return false;
        var cfg = method.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var homes = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(p => p.i, p => p.b);
        var dominators = new Graphs.DominatorInfo(cfg);
        var invoker = isInvoker == null ? X86InterfaceInvoker.ForApplication(method.AppContext) : null;
        var changed = false;

        foreach (var call in cfg.Instructions)
        {
            if (call.OpCode != OpCode.Call || call.IsVirtualCall || call.IsNonReturning || call.HasNativeReturnBuffer
                || call.Operands is not [Immediate { UnsignedValue: not 0 } address, LocalVariable result, ..]
                || !HasValidInvokerArgumentLayout(call)
                || call.Operands.Skip(2).Any(DeadCodeEliminator.MayFault)) continue;

            var descriptor = isInvoker != null
                ? (isInvoker(address.UnsignedValue) ? ZeroArgDynamic : null)
                : invoker!.Describe(address.UnsignedValue);
            if (descriptor == null) continue;

            // Look up registers by identity in call.NativeArgumentRegisters so CallArgumentTrimmer
            // pruning unread registers (e.g. r9/xmm0..xmm3 on 0-arg invokers) does not break binding.
            int? slot;
            if (descriptor.ConstantSlot.HasValue)
            {
                slot = descriptor.ConstantSlot.Value;
            }
            else
            {
                if (!TryGetRegArg(call, "rcx", out var rcxOp)) continue;
                slot = LowWord(rcxOp, definitions, new HashSet<LocalVariable>());
            }
            if (slot == null) continue;

            TypeAnalysisContext? type;
            if (descriptor.ConstantInterfaceGlobal != 0)
            {
                type = ResolveConstantInterface(method.AppContext, pe, descriptor.ConstantInterfaceGlobal);
            }
            else
            {
                if (!TryGetRegArg(call, "rdx", out var rdxOp)) continue;
                type = MetadataValueProof.ExactType(rdxOp, definitions, method);
            }
            if (type == null || !(type.IsInterface || type is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true })) continue;

            if (!TryGetRegArg(call, "r8", out var receiver)) continue;
            LocalVariable? untypedReceiver = null;
            if (!NativeMethodInfoDispatchRecovery.Compatible(receiver, type))
            {
                if (receiver is LocalVariable { Type: null, Register.IsStorage: false } recvLocal
                    && !recvLocal.Register.Name.StartsWith("stack_"))
                    untypedReceiver = recvLocal;
                else
                    continue;
            }

            // Assert unique slot match on interface definition BEFORE checking parameter count.
            var owner = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : type;
            var targets = owner.Methods.Where(candidate => candidate.Definition?.slot == slot.Value).ToArray();
            if (targets is not [{ } target] || target.IsStatic || target.GenericParameters.Count != 0
                || target.Parameters.Count != descriptor.Arguments.Count) continue;

            if (type is GenericInstanceTypeAnalysisContext closed)
                target = new ConcreteGenericMethodAnalysisContext(target, closed.GenericArguments, []);

            if (!target.IsVoid && target.ReturnType.IsValueType && !target.ReturnType.IsEnumType
                    && NativeScalarValueLayout.Width(target.ReturnType) == null
                || convention.ReturnsViaHiddenBuffer(target)
                || !target.IsVoid && convention.ReturnRegister(target).Name != result.Register.Name
                || target.IsVoid && result.Register.Name != "rax") continue;

            // Extract and validate every forwarded parameter operand against the resolved target parameter type.
            var mappedArgs = new List<IOperand>(descriptor.Arguments.Count);
            var addressedToType = new List<(LocalVariable Target, TypeAnalysisContext ElementType, LocalVariable? Alias)>();
            var argsValid = true;
            for (var i = 0; i < descriptor.Arguments.Count; i++)
            {
                var fwd = descriptor.Arguments[i];
                var paramType = target.Parameters[i].ParameterType;
                if (!TryBindForwardedArgument(method, call, fwd, paramType, definitions, homes, dominators, addressedToType, out var operand))
                {
                    argsValid = false;
                    break;
                }
                mappedArgs.Add(operand);
            }
            if (!argsValid) continue;
            if (untypedReceiver != null) untypedReceiver.Type = type;

            foreach (var (addressed, elemType, alias) in addressedToType)
            {
                addressed.Type = elemType;
                if (alias != null) alias.Type = new ByRefTypeAnalysisContext(elemType);
            }

            var newOperands = new List<IOperand>(3 + mappedArgs.Count) { target, result, receiver };
            newOperands.AddRange(mappedArgs);
            call.SetOperands(newOperands);
            call.NativeArgumentRegisters = null;
            call.NativeStackArgumentOffsets = null;
            call.IsVirtualCall = true;
            changed = true;
        }

        if (changed)
        {
            CallResultRecovery.Run(method);
            IntegerCallArgumentRecovery.Run(method);
        }
        return changed;
    }

    private static bool HasValidInvokerArgumentLayout(Instruction call)
    {
        if (call.NativeArgumentRegisters is not { Count: > 0 } regs) return false;
        var stackCount = call.NativeStackArgumentOffsets?.Count ?? 0;
        if (call.Operands.Count != 2 + regs.Count + stackCount) return false;
        if (call.NativeStackArgumentOffsets is { } offsets)
        {
            var prev = 0x18;
            foreach (var off in offsets)
            {
                if (off < 0x20 || off % 8 != 0 || off <= prev) return false;
                prev = off;
            }
        }
        return true;
    }

    private static bool TryGetRegArg(Instruction call, string regName, out IOperand operand)
    {
        operand = null!;
        if (call.NativeArgumentRegisters is not { } regs) return false;
        var idx = regs.IndexOf(regName);
        if (idx < 0 || 2 + idx >= call.Operands.Count) return false;
        operand = call.Operands[2 + idx];
        return true;
    }

    private static TypeAnalysisContext? ResolveConstantInterface(ApplicationAnalysisContext app, PE pe, ulong va)
    {
        if (va == 0 || va % 8 != 0 || NativeEmptyStringInitializationRecovery.IsSlot(app, va)) return null;
        if (!pe.TryReadUnrelocatedWritableImageBytes(va, 8, out var raw)) return null;
        var encoded = BitConverter.ToUInt64(raw, 0);
        if (encoded > uint.MaxValue || (encoded & 1) == 0) return null;
        var usage = MetadataUsage.DecodeMetadataUsage(encoded, va, app.LibCpp2IlContext);
        if (usage is not { Type: MetadataUsageType.TypeInfo, IsValid: true }) return null;
        var type = app.ResolveIl2CppType(usage.AsType());
        return type != null && MetadataValueProof.IsClosedClassToken(type) ? type : null;
    }

    private static bool TryBindForwardedArgument(MethodAnalysisContext method, Instruction call,
        X86InterfaceInvoker.ForwardedArg fwd, TypeAnalysisContext paramType,
        Dictionary<LocalVariable, Instruction> definitions,
        Dictionary<Instruction, Graphs.Block> homes,
        Graphs.DominatorInfo dominators,
        List<(LocalVariable Target, TypeAnalysisContext ElementType, LocalVariable? Alias)> addressedToType,
        out IOperand operand)
    {
        operand = null!;
        if (paramType is PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext) return false;

        var isSingle = paramType.FullName == "System.Single";
        var isDouble = paramType.FullName == "System.Double";
        var isFloat = isSingle || isDouble;

        if (fwd.SourceKind == X86InterfaceInvoker.ArgSourceKind.Constant)
        {
            if (isSingle)
            {
                if (fwd.WidthBits < 32) return false;
                operand = new FloatLiteral(BitConverter.ToSingle(BitConverter.GetBytes(unchecked((int)fwd.ConstantValue)), 0));
                return true;
            }
            if (isDouble)
            {
                if (fwd.WidthBits < 64) return false;
                operand = new DoubleLiteral(BitConverter.Int64BitsToDouble(fwd.ConstantValue));
                return true;
            }
            if (!paramType.IsValueType)
            {
                if (fwd.WidthBits < 64 || fwd.ConstantValue != 0) return false;
                operand = new Immediate(0);
                return true;
            }
            if (paramType.FullName == "System.Boolean")
            {
                if (fwd.ConstantValue is not (0 or 1)) return false;
                operand = new Immediate(fwd.ConstantValue);
                return true;
            }
            if (NativeScalarValueLayout.Width(paramType) is not { } scalarBytes || fwd.WidthBits < scalarBytes * 8)
                return false;
            if (paramType.FullName is "System.IntPtr" or "System.UIntPtr" && fwd.WidthBits < 64) return false;
            operand = new Immediate(fwd.ConstantValue);
            return true;
        }

        // Enforce Windows x64 shadowed slot typing: float params must use XMM/float loads, non-float must use GPR.
        if (isFloat != fwd.IsFloatingPoint) return false;
        if (isSingle && fwd.SourceKind == X86InterfaceInvoker.ArgSourceKind.IncomingStack && fwd.WidthBits != 32) return false;
        if (isDouble && fwd.SourceKind == X86InterfaceInvoker.ArgSourceKind.IncomingStack && fwd.WidthBits != 64) return false;

        IOperand rawOperand;
        switch (fwd.SourceKind)
        {
            case X86InterfaceInvoker.ArgSourceKind.IncomingR9:
                if (!TryGetRegArg(call, "r9", out rawOperand)) return false;
                break;
            case X86InterfaceInvoker.ArgSourceKind.IncomingXmm3:
                if (!TryGetRegArg(call, "xmm3", out rawOperand)) return false;
                break;
            case X86InterfaceInvoker.ArgSourceKind.IncomingStack:
                if (call.NativeStackArgumentOffsets is not { } stackOffsets || call.NativeArgumentRegisters is not { } regNames) return false;
                var idx = stackOffsets.IndexOf(fwd.StackOffset);
                var stackOpIdx = 2 + regNames.Count + idx;
                if (idx < 0 || stackOpIdx >= call.Operands.Count) return false;
                rawOperand = call.Operands[stackOpIdx];
                break;
            default:
                return false;
        }

        // Verify forwarding width is wide enough for the parameter's exact ABI width (never truncate 64-bit/ref/ByRef/struct).
        if (!paramType.IsValueType || paramType is ByRefTypeAnalysisContext)
        {
            if (fwd.WidthBits != 64) return false;
            if (NativeMethodInfoDispatchRecovery.Compatible(rawOperand, paramType))
            {
                operand = rawOperand;
                return true;
            }
            // Support zero-initialized or already-typed stack locals (and scalar local-storage MemoryOperands)
            // passed by address (directly or via Move alias) to managed ref/out parameters (e.g. TryGetValue).
            if (paramType is ByRefTypeAnalysisContext expectedByRef)
            {
                var elemType = expectedByRef.ElementType;
                if (NativeScalarValueLayout.Width(elemType) is { } scalarWidth)
                {
                    if (TryMatchScalarLocalStorageAddress(rawOperand, call, scalarWidth, definitions, homes, dominators))
                    {
                        operand = rawOperand;
                        return true;
                    }
                }
                if ((!elemType.IsValueType || NativeScalarValueLayout.Width(elemType) != null)
                    && UnwrapAddressOf(rawOperand, call, definitions, homes, dominators) is { } unwrapped)
                {
                    var (addressed, alias) = unwrapped;
                    if (addressed.Type != null && NativeMethodInfoDispatchRecovery.SameType(addressed.Type, elemType))
                    {
                        if (alias != null) addressedToType.Add((addressed, elemType, alias));
                        operand = rawOperand;
                        return true;
                    }
                    if ((addressed.Type == null
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt64Type)
                            || ReferenceEquals(addressed.Type, method.AppContext.SystemTypes.SystemInt32Type))
                        && OnlyZeroInitialized(method.ControlFlowGraph!, addressed))
                    {
                        addressedToType.Add((addressed, elemType, alias));
                        operand = rawOperand;
                        return true;
                    }
                }
            }
            return false;
        }

        if (isFloat)
        {
            if (NativeMethodInfoDispatchRecovery.Compatible(rawOperand, paramType)
                || rawOperand is VectorZeroLiteral)
            {
                operand = rawOperand is VectorZeroLiteral ? (isSingle ? new FloatLiteral(0f) : new DoubleLiteral(0d)) : rawOperand;
                return true;
            }
            return false;
        }

        // Scalar integer/enum/boolean value types (reject unproven arbitrary structs).
        if (NativeScalarValueLayout.Width(paramType) is not { } widthBytes) return false;
        var paramBits = widthBytes * 8;
        if (fwd.WidthBits < paramBits) return false;

        if (NativeMethodInfoDispatchRecovery.Compatible(rawOperand, paramType))
        {
            operand = rawOperand;
            return true;
        }

        // Allow proven 32-bit/16-bit/8-bit integer projections stored in Int64/UInt64 scratch locals.
        if (paramBits == 32 && NativeSharedCallRecovery.DwordInput(method, call, rawOperand))
        {
            operand = rawOperand;
            return true;
        }
        if (paramBits == 8 && IsNarrowIntInput(rawOperand, 8, definitions))
        {
            operand = rawOperand;
            return true;
        }
        if (paramBits == 16 && IsNarrowIntInput(rawOperand, 16, definitions))
        {
            operand = rawOperand;
            return true;
        }
        return false;
    }

    private static (LocalVariable Target, LocalVariable? Alias)? UnwrapAddressOf(
        IOperand operand,
        Instruction consumer,
        Dictionary<LocalVariable, Instruction> definitions,
        Dictionary<Instruction, Graphs.Block> homes,
        Graphs.DominatorInfo dominators)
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

    private static bool TryMatchScalarLocalStorageAddress(IOperand operand, Instruction consumer, int scalarWidth,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Graphs.Block> homes, Graphs.DominatorInfo dominators)
    {
        var current = operand;
        var seen = new HashSet<LocalVariable>();
        while (true)
        {
            if (current is AddressOf { Target: MemoryOperand { IsLocalStorage: true, Base: LocalVariable storageLocal, Index: null, Scale: 0 } mem })
                return storageLocal.Register.LocalStorageSizeBytes > 0
                    && mem.Addend >= 0 && mem.Addend + scalarWidth <= storageLocal.Register.LocalStorageSizeBytes;
            if (current is not LocalVariable local || !seen.Add(local)
                || !definitions.TryGetValue(local, out var def)
                || def is not { OpCode: OpCode.Move, Operands: [_, var src] })
                return false;
            var domOk = homes.TryGetValue(def, out var defBlk) && homes.TryGetValue(consumer, out var conBlk)
                && (defBlk == conBlk ? defBlk.Instructions.IndexOf(def) < conBlk.Instructions.IndexOf(consumer) : dominators.Dominates(defBlk, conBlk));
            if (!domOk) return false;
            current = src;
            consumer = def;
        }
    }

    private static bool OnlyZeroInitialized(Graphs.ISILControlFlowGraph cfg, LocalVariable local)
    {
        foreach (var ins in cfg.Instructions)
        {
            if (!ReferenceEquals(ins.Destination, local)) continue;
            if (ins is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 } or VectorZeroLiteral] }) return false;
        }
        return true;
    }

    private static bool IsNarrowIntInput(IOperand operand, int bits, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (operand is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } local) return false;
        if (!definitions.TryGetValue(local, out var def)) return false;
        // Handle `movzx r9d, dil` lowering: IntegerInsert(_, IntegerExtract(_, bits, 0, 0), 32, 0)
        if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, LocalVariable inner, Immediate { Value: 32 }, Immediate { Value: 0 }] })
        {
            if (!definitions.TryGetValue(inner, out def)) return false;
        }
        return def is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate width, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                && width.Value == bits
            || def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate insWidth, Immediate { Value: 0 }] }
                && insWidth.Value == bits;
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
