using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

// A shared native body can have differently named reference/enum declarations.
// Use a common managed signature only when it preserves every argument's bits
// and the body's incoming MethodInfo cannot select different behavior.
internal static class NativeSharedCallRecovery
{
    private static readonly NativeRegister[] Registers = [NativeRegister.RCX, NativeRegister.RDX, NativeRegister.R8, NativeRegister.R9];

    internal static MethodAnalysisContext? Find(MethodAnalysisContext caller, Instruction call,
        List<MethodAnalysisContext> candidates, X86RegisterInputs? inputs,
        Func<ulong, long, bool>? stackDoesNotRead = null)
    {
        if (inputs == null || caller.AppContext.Binary is not PE { is32Bit: false } || candidates.Count < 2
            || call.Operands[0] is not Immediate { UnsignedValue: not 0 } target
            || call.HasNativeReturnBuffer || call.IsVirtualCall || call.IsNonReturning
            || caller.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention)
            return null;

        var first = candidates[0];
        var sameReturn = candidates.All(method => NativeMethodInfoDispatchRecovery.SameType(method.ReturnType, first.ReturnType));
        var dwordReturns = !sameReturn && candidates.All(method => Dword(method.ReturnType))
            && candidates.Any(method => method.ReturnType.FullName == "System.Int32");
        var qwordReturns = !sameReturn && !dwordReturns && candidates.All(method => QwordInt(method.ReturnType))
            && candidates.Any(method => method.ReturnType.FullName == "System.Int64");
        if (!sameReturn && !dwordReturns && !qwordReturns) return null;

        var mixedDwordReturns = dwordReturns;
        var differentOwners = candidates.Any(method => !ReferenceEquals(method.DeclaringType, first.DeclaringType));
        // Static aliases can share code across declaring types. A managed call
        // must not add a type initializer that the native caller did not run.
        // Require the exact same signature and initializer-free owners before
        // using the existing complete ABI and unused-MethodInfo proofs.
        var staticAliases = differentOwners && first.IsStatic && candidates.All(method => method.IsStatic
            && method.DeclaringType is { IsValueType: false, GenericParameters.Count: 0 } type
            && type.Definition?.HasCctor != true && !type.Methods.Any(member => member.Name == ".cctor")
            && NativeMethodInfoDispatchRecovery.SameType(method.ReturnType, first.ReturnType)
            && method.Parameters.Count == first.Parameters.Count
            && method.Parameters.Select(parameter => parameter.ParameterType)
                .Zip(first.Parameters.Select(parameter => parameter.ParameterType), NativeMethodInfoDispatchRecovery.SameType).All(same => same));
        if (first.DeclaringType is not { IsValueType: false, GenericParameters.Count: 0 } owner
            || candidates.Any(method => method.GenericParameters.Count != 0 || method is ConcreteGenericMethodAnalysisContext
                || method.IsAbstract || (method.Attributes & MethodAttributes.PinvokeImpl) != 0
                || method.Name is ".ctor" or ".cctor" || method.UnderlyingPointer != target.UnsignedValue
                || method.IsStatic != first.IsStatic || !ReferenceEquals(method.DeclaringType, owner) && !staticAliases
                || method.Parameters.Count != first.Parameters.Count
                || convention.ReturnsViaHiddenBuffer(method))
            || !AllSameAbiSlots(candidates))
            return null;

        var argumentBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var count = first.Parameters.Count + (first.IsStatic ? 0 : 1);
        if ((call.OpCode == OpCode.CallVoid) != first.IsVoid) return null;
        if (!first.IsVoid && (call.Operands[1] is not LocalVariable resultLocal
            || resultLocal.Register.Name != convention.ReturnRegister(first).Name))
            return null;

        var hasRawLayout = call.NativeArgumentRegisters != null;
        if (hasRawLayout)
        {
            if (!convention.HasRawArgumentLayout(call, caller.AppContext)) return null;
        }
        else
        {
            if (call.Operands.Count < argumentBase + count) return null;
        }

        if (!first.IsStatic)
        {
            if (!TryGetPhysicalOperand(call, first, hasRawLayout, argumentBase, 0, out var receiverOp)) return null;
            if (!MatchesReceiver(TypeOf(receiverOp, caller.AppContext), owner)) return null;
        }

        if (mixedDwordReturns && !inputs.ReturnsWithZeroHighDword(target.UnsignedValue)) return null;

        // Prove the hidden MethodInfo* slot is never read by the shared body.
        bool methodInfoUnused;
        if (count < Registers.Length)
        {
            methodInfoUnused = inputs.DoesNotRead(target.UnsignedValue, Registers[count]);
        }
        else
        {
            // Managed non-aliasing precondition required for non-leaf X86StackInputs proof.
            if (!candidates.All(X86StackInputs.IsManagedNonAliasingCallee)) return null;
            var incomingOffset = 0x28L + (count - 4) * 8L;
            methodInfoUnused = stackDoesNotRead != null
                ? stackDoesNotRead(target.UnsignedValue, incomingOffset)
                : X86StackInputs.DoesNotRead(caller.AppContext, target.UnsignedValue, incomingOffset);
        }
        if (!methodInfoUnused) return null;

        // Signed, unsigned and enum dword/qword returns share the same native bits.
        // Use an existing Int32/Int64 declaration; retain the full MethodInfo and
        // argument proofs before choosing this common managed signature.
        IEnumerable<MethodAnalysisContext> canonicalCandidates = dwordReturns
            ? candidates.Where(method => method.ReturnType.FullName == "System.Int32")
            : qwordReturns
                ? candidates.Where(method => method.ReturnType.FullName == "System.Int64")
                : candidates;
        if (staticAliases)
            canonicalCandidates = canonicalCandidates.OrderByDescending(method =>
                (method.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public
                && (method.DeclaringType!.Attributes & TypeAttributes.VisibilityMask) == TypeAttributes.Public);

        foreach (var canonical in canonicalCandidates)
        {
            var valid = true;
            for (var index = 0; index < canonical.Parameters.Count && valid; index++)
            {
                var slotIndex = (canonical.IsStatic ? 0 : 1) + index;
                if (!TryGetPhysicalOperand(call, canonical, hasRawLayout, argumentBase, slotIndex, out var argument))
                { valid = false; break; }

                var type = canonical.Parameters[index].ParameterType;
                var allSame = candidates.All(method => NativeMethodInfoDispatchRecovery.SameType(method.Parameters[index].ParameterType, type));
                valid = ValidateParameter(caller, call, candidates, index, type, allSame, argument);
            }
            if (valid) return canonical;
        }
        return null;
    }

    internal static void Bind(Instruction call, MethodAnalysisContext resolved)
    {
        call.SetOperand(0, resolved);
        if (call.NativeArgumentRegisters == null) return;
        var convention = resolved.AppContext.InstructionSet.CallingConventionResolver;
        if (convention == null) return;
        if (convention.HasCompleteRawArguments(call, resolved))
        {
            convention.RemapRawArguments(call, resolved);
            return;
        }
        // For count >= 4 when the proven-unused MethodInfo* stack slot was not captured,
        // remap the `count` proven managed arguments directly and clear raw metadata.
        var argumentBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var count = resolved.Parameters.Count + (resolved.IsStatic ? 0 : 1);
        var operands = new List<IOperand>(argumentBase + count);
        for (var i = 0; i < argumentBase; i++) operands.Add(call.Operands[i]);
        for (var slot = 0; slot < count; slot++)
        {
            if (!TryGetPhysicalOperand(call, resolved, true, argumentBase, slot, out var op))
                return;
            operands.Add(op);
        }
        call.SetOperands(operands);
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
    }

    internal static bool HasAllManagedOperands(Instruction call, MethodAnalysisContext target)
    {
        var argumentBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var count = target.Parameters.Count + (target.IsStatic ? 0 : 1);
        var hasRaw = call.NativeArgumentRegisters != null;
        if (!hasRaw) return call.Operands.Count >= argumentBase + count;
        if (target.AppContext.InstructionSet.CallingConventionResolver?.HasRawArgumentLayout(call, target.AppContext) != true)
            return false;
        for (var slot = 0; slot < count; slot++)
            if (!TryGetPhysicalOperand(call, target, true, argumentBase, slot, out _)) return false;
        return true;
    }

    private static bool ValidateParameter(MethodAnalysisContext caller, Instruction call,
        List<MethodAnalysisContext> candidates, int index, TypeAnalysisContext type, bool allSame, IOperand argument)
    {
        if (type.FullName == "System.Object")
        {
            return candidates.All(method => Reference(method.Parameters[index].ParameterType))
                && (argument is Immediate { Value: 0 } || Reference(TypeOf(argument, caller.AppContext)));
        }
        if (type.FullName == "System.Int32" && !allSame)
        {
            return candidates.All(method => Dword(method.Parameters[index].ParameterType))
                && DwordInput(caller, call, argument);
        }
        if (type.FullName == "System.Int64" && !allSame)
        {
            return candidates.All(method => QwordInt(method.Parameters[index].ParameterType))
                && QwordIntInput(caller, argument);
        }
        if (!allSame) return false;

        // Identical parameter type across ALL candidates at this position.
        if (Reference(type))
            return argument is Immediate { Value: 0 } || NativeMethodInfoDispatchRecovery.Compatible(argument, type);
        if (Dword(type))
            return DwordInput(caller, call, argument);
        if (QwordInt(type))
            return QwordIntInput(caller, argument);
        if (type.FullName == "System.Boolean")
            return NarrowIntInput(caller, call, argument, 8, booleanOnly: true);
        if (type.FullName is "System.Byte" or "System.SByte" || (type.IsEnumType && NativeScalarValueLayout.Width(type) == 1))
            return NarrowIntInput(caller, call, argument, 8, booleanOnly: false);
        if (type.FullName is "System.Int16" or "System.UInt16" or "System.Char" || (type.IsEnumType && NativeScalarValueLayout.Width(type) == 2))
            return NarrowIntInput(caller, call, argument, 16, booleanOnly: false);
        if (type.FullName == "System.Single")
            return argument is FloatLiteral or VectorZeroLiteral || TypeOf(argument, caller.AppContext)?.FullName == "System.Single";
        if (type.FullName == "System.Double")
            return argument is DoubleLiteral or VectorZeroLiteral || TypeOf(argument, caller.AppContext)?.FullName == "System.Double";
        return false;
    }

    private static bool AllSameAbiSlots(List<MethodAnalysisContext> candidates)
    {
        var first = candidates[0];
        for (var p = 0; p < first.Parameters.Count; p++)
        {
            var fp = IsFloatingSlot(first.Parameters[p].ParameterType);
            for (var c = 1; c < candidates.Count; c++)
                if (IsFloatingSlot(candidates[c].Parameters[p].ParameterType) != fp) return false;
        }
        return true;
    }

    private static bool IsFloatingSlot(TypeAnalysisContext type) => type.FullName is "System.Single" or "System.Double";

    private static bool TryGetPhysicalOperand(Instruction call, MethodAnalysisContext target, bool hasRawLayout,
        int argumentBase, int slotIndex, out IOperand operand)
    {
        operand = null!;
        if (!hasRawLayout)
        {
            if (argumentBase + slotIndex >= call.Operands.Count) return false;
            operand = call.Operands[argumentBase + slotIndex];
            return true;
        }
        if (slotIndex < 4)
        {
            var isFloat = slotIndex > 0 || target.IsStatic
                ? IsFloatingSlot(target.Parameters[slotIndex - (target.IsStatic ? 0 : 1)].ParameterType)
                : false;
            var opIdx = argumentBase + (isFloat ? 4 + slotIndex : slotIndex);
            if (opIdx >= call.Operands.Count) return false;
            operand = call.Operands[opIdx];
            return true;
        }
        var stackOffset = 0x20 + (slotIndex - 4) * 8;
        if (call.NativeStackArgumentOffsets is not { } offsets) return false;
        var stackIdx = offsets.IndexOf(stackOffset);
        if (stackIdx < 0 || argumentBase + 8 + stackIdx >= call.Operands.Count) return false;
        operand = call.Operands[argumentBase + 8 + stackIdx];
        return true;
    }

    internal static void NormalizeProvenDwordReturn(MethodAnalysisContext caller, Instruction call,
        List<MethodAnalysisContext> candidates, MethodAnalysisContext target, X86RegisterInputs inputs)
    {
        if (!Dword(target.ReturnType) || !candidates.All(method => Dword(method.ReturnType))
            || candidates.All(method => ReferenceEquals(method.ReturnType, target.ReturnType))
            || !inputs.ReturnsWithZeroHighDword(target.UnderlyingPointer)
            || call is not { OpCode: OpCode.Call, Operands: [_, LocalVariable result, ..] }) return;
        var block = caller.ControlFlowGraph!.Blocks.First(block => block.Instructions.Contains(call));
        var names = new HashSet<string>(caller.Locals.Select(local => local.Register.Name));
        var count = 0; string name; do name = "TEMP_NATIVE_DWORD_RETURN_" + ++count; while (!names.Add(name));
        var raw = new LocalVariable("nativeDwordReturn" + count, new ISIL.Register(null, name, 1), target.ReturnType);
        caller.Locals.Add(raw); result.Type = caller.AppContext.SystemTypes.SystemInt64Type;
        call.SetOperand(1, raw);
        block.Instructions.Insert(block.Instructions.IndexOf(call) + 1, new Instruction(call.Index,
            OpCode.IntegerExtract, result, raw, new Immediate(32), new Immediate(0), new Immediate(0)));
    }

    internal static bool MethodInfoNotRead(MethodAnalysisContext method, X86RegisterInputs? inputs,
        Func<ulong, long, bool>? stackDoesNotRead = null)
    {
        var count = method.Parameters.Count + (method.IsStatic ? 0 : 1);
        if (inputs == null || method.UnderlyingPointer == 0 || method.GenericParameters.Count != 0
            || method.DeclaringType is not { GenericParameters.Count: 0 }
            || method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(method) != false)
            return false;
        if (count < Registers.Length)
            return inputs.DoesNotRead(method.UnderlyingPointer, Registers[count]);
        var incomingOffset = 0x28L + (count - 4) * 8L;
        if (stackDoesNotRead != null)
            return stackDoesNotRead(method.UnderlyingPointer, incomingOffset);
        if (X86StackInputs.IsManagedNonAliasingCallee(method))
            return X86StackInputs.DoesNotRead(method.AppContext, method.UnderlyingPointer, incomingOffset);
        return method.AppContext.Binary is PE { is32Bit: false } pe
            && X86LeafStackInputs.DoesNotRead(pe, method.UnderlyingPointer, incomingOffset);
    }

    private static bool Dword(TypeAnalysisContext? type) => type != null && NativeScalarValueLayout.Width(type) == 4
        && (type.IsEnumType || type.FullName is "System.Int32" or "System.UInt32");

    private static bool QwordInt(TypeAnalysisContext? type) => type != null && NativeScalarValueLayout.Width(type) == 8
        && (type.IsEnumType || type.FullName is "System.Int64" or "System.UInt64");

    private static bool QwordIntInput(MethodAnalysisContext caller, IOperand argument) =>
        argument is Immediate || QwordInt(TypeOf(argument, caller.AppContext));

    internal static bool ScalarIntegerInput(MethodAnalysisContext caller, Instruction call, IOperand argument, TypeAnalysisContext expected)
    {
        var width = IntegerSignature.WidthOf(expected);
        return width switch
        {
            32 => DwordInput(caller, call, argument),
            16 => NarrowIntInput(caller, call, argument, 16, booleanOnly: false),
            8 => NarrowIntInput(caller, call, argument, 8, booleanOnly: expected.FullName == "System.Boolean"),
            _ => false,
        };
    }

    internal static bool NarrowIntInput(MethodAnalysisContext caller, Instruction call, IOperand argument, int bits, bool booleanOnly)
    {
        var graph = caller.ControlFlowGraph!;
        var singleDefs = BuildSingleDefs(graph);
        var dominators = new DominatorInfo(graph);
        var homes = BuildHomes(graph);
        return NarrowIntInput(caller, call, argument, bits, booleanOnly, singleDefs, homes, dominators, new HashSet<LocalVariable>(), new Dictionary<LocalVariable, bool>());
    }

    private static bool NarrowIntInput(MethodAnalysisContext caller, Instruction call, IOperand argument, int bits, bool booleanOnly,
        Dictionary<LocalVariable, Instruction> singleDefs, Dictionary<Instruction, Block> homes, DominatorInfo dominators,
        HashSet<LocalVariable> active, Dictionary<LocalVariable, bool> memo)
    {
        if (argument is Immediate imm)
            return !booleanOnly || imm.Value is 0 or 1;
        var actual = TypeOf(argument, caller.AppContext);
        if (booleanOnly && actual?.FullName == "System.Boolean") return true;
        if (!booleanOnly && actual != null && NativeScalarValueLayout.Width(actual) == bits / 8
            && (actual.IsEnumType || actual.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"))
            return true;

        if (argument is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } local) return false;
        if (memo.TryGetValue(local, out var cached)) return cached;
        if (!active.Add(local)) return true;
        try
        {
            if (!singleDefs.TryGetValue(local, out var def)) return memo[local] = false;
            if (call.OpCode != OpCode.Phi && !DominatesFast(homes, dominators, def, call)) return false;

            if (def is { OpCode: OpCode.Move, Operands: [_, var moved] })
                return memo[local] = NarrowIntInput(caller, def, moved, bits, booleanOnly, singleDefs, homes, dominators, active, memo);
            if (def is { OpCode: OpCode.Phi, Operands.Count: > 1 })
            {
                var hasLeaf = false;
                for (var i = 1; i < def.Operands.Count; i++)
                {
                    var inc = def.Operands[i];
                    if (inc is LocalVariable incL && active.Contains(incL)) continue;
                    hasLeaf = true;
                    if (!NarrowIntInput(caller, def, inc, bits, booleanOnly, singleDefs, homes, dominators, active, memo))
                        return memo[local] = false;
                }
                return memo[local] = hasLeaf;
            }

            // Handle `movzx r8d, dil` / `movzx r8d, di` (width 32) AND direct narrow `mov r9b, 1` / `mov r9w, imm` (width == bits):
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var inserted, Immediate insWidthArg, Immediate { Value: 0 }] }
                && (insWidthArg.Value == 32 || insWidthArg.Value == bits))
            {
                if (inserted is LocalVariable innerLocal)
                {
                    if (booleanOnly && innerLocal.Type?.FullName == "System.Boolean") return memo[local] = true;
                    if (!booleanOnly && innerLocal.Type != null && NativeScalarValueLayout.Width(innerLocal.Type) == bits / 8) return memo[local] = true;
                    if (insWidthArg.Value == bits && !booleanOnly) return memo[local] = true;
                    if (!singleDefs.TryGetValue(innerLocal, out var innerDef) || !DominatesFast(homes, dominators, innerDef, def))
                        return memo[local] = false;
                    def = innerDef;
                }
                else if (inserted is Immediate insImm)
                {
                    return memo[local] = !booleanOnly || insImm.Value is 0 or 1;
                }
                else return memo[local] = false;
            }

            if (def is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate width, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                && width.Value == bits)
                return memo[local] = true;
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var narrowVal, Immediate insWidth, Immediate { Value: 0 }] }
                && insWidth.Value == bits)
            {
                if (!booleanOnly) return memo[local] = true;
                return memo[local] = narrowVal is Immediate { Value: 0 or 1 }
                    || narrowVal is LocalVariable { Type.FullName: "System.Boolean" };
            }
            return memo[local] = false;
        }
        finally { active.Remove(local); }
    }

    internal static bool DwordInput(MethodAnalysisContext caller, Instruction call, IOperand argument)
    {
        if (argument is Immediate || Dword(TypeOf(argument, caller.AppContext))) return true;
        if (argument is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" }) return false;
        var graph = caller.ControlFlowGraph!;
        var singleDefs = BuildSingleDefs(graph);
        var dominators = new DominatorInfo(graph);
        var homes = BuildHomes(graph);
        return DwordInput(caller, call, argument, singleDefs, homes, dominators, new HashSet<LocalVariable>(), new Dictionary<LocalVariable, bool>());
    }

    private static bool DwordInput(MethodAnalysisContext caller, Instruction call, IOperand argument,
        Dictionary<LocalVariable, Instruction> singleDefs, Dictionary<Instruction, Block> homes, DominatorInfo dominators,
        HashSet<LocalVariable> active, Dictionary<LocalVariable, bool> memo)
    {
        if (argument is Immediate || Dword(TypeOf(argument, caller.AppContext))) return true;
        // EAX-style writes and explicit bit extracts have Int64 temporaries in
        // ISIL. Their unique definition still proves the actual dword bits;
        // an arbitrary wide, pointer or unknown value supplies no such proof.
        if (argument is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } local) return false;
        if (memo.TryGetValue(local, out var cached)) return cached;
        if (!active.Add(local)) return true;
        try
        {
            if (!singleDefs.TryGetValue(local, out var def)) return memo[local] = false;
            if (call.OpCode != OpCode.Phi && !DominatesFast(homes, dominators, def, call)) return false;
            if (def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 32 }, Immediate { Value: 0 }] }
                or { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate { Value: 32 }, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                or { OpCode: OpCode.FloatToInteger, Operands: [_, _, _, Immediate { Value: 32 }] })
                return memo[local] = true;
            if (def is { OpCode: OpCode.Move, Operands: [_, var moved] })
                return memo[local] = DwordInput(caller, def, moved, singleDefs, homes, dominators, active, memo);
            if (def is { OpCode: OpCode.Phi, Operands.Count: > 1 })
            {
                var hasLeaf = false;
                for (var i = 1; i < def.Operands.Count; i++)
                {
                    var inc = def.Operands[i];
                    if (inc is LocalVariable incL && active.Contains(incL)) continue;
                    hasLeaf = true;
                    if (!DwordInput(caller, def, inc, singleDefs, homes, dominators, active, memo))
                        return memo[local] = false;
                }
                return memo[local] = hasLeaf;
            }
            return memo[local] = false;
        }
        finally { active.Remove(local); }
    }

    private static Dictionary<LocalVariable, Instruction> BuildSingleDefs(ISILControlFlowGraph graph)
    {
        var defs = new Dictionary<LocalVariable, Instruction>();
        var multi = new HashSet<LocalVariable>();
        foreach (var ins in graph.Instructions)
        {
            if (ins.Destination is not LocalVariable lv) continue;
            if (defs.ContainsKey(lv)) multi.Add(lv);
            else defs[lv] = ins;
        }
        foreach (var m in multi) defs.Remove(m);
        return defs;
    }

    private static Dictionary<Instruction, Block> BuildHomes(ISILControlFlowGraph graph)
    {
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in graph.Blocks)
            foreach (var ins in block.Instructions)
                homes[ins] = block;
        return homes;
    }

    private static bool DominatesFast(Dictionary<Instruction, Block> homes, DominatorInfo dominators, Instruction producer, Instruction consumer)
    {
        if (!homes.TryGetValue(producer, out var defBlock) || !homes.TryGetValue(consumer, out var callBlock)) return false;
        return defBlock == callBlock
            ? defBlock.Instructions.IndexOf(producer) < callBlock.Instructions.IndexOf(consumer)
            : dominators.Dominates(defBlock, callBlock);
    }

    private static bool Dominates(ISILControlFlowGraph graph, Instruction producer, Instruction consumer)
    {
        var definitionBlock = graph.Blocks.FirstOrDefault(block => block.Instructions.Contains(producer));
        var callBlock = graph.Blocks.FirstOrDefault(block => block.Instructions.Contains(consumer));
        if (definitionBlock == null || callBlock == null) return false;
        return definitionBlock == callBlock
            ? definitionBlock.Instructions.IndexOf(producer) < callBlock.Instructions.IndexOf(consumer)
            : new DominatorInfo(graph).Dominates(definitionBlock, callBlock);
    }

    private static bool Reference(TypeAnalysisContext? type) => type is { IsValueType: false }
        && (type is not ReferencedTypeAnalysisContext
            || type is SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext or GenericInstanceTypeAnalysisContext);

    private static bool MatchesReceiver(TypeAnalysisContext? type, TypeAnalysisContext owner)
    {
        if (!Reference(type)) return false;
        for (var current = type; current != null; current = current.BaseType)
            if (ReferenceEquals(current, owner)) return true;
        return false;
    }

    private static TypeAnalysisContext? TypeOf(IOperand operand, ApplicationAnalysisContext app) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
        StringLiteral => app.SystemTypes.SystemStringType,
        _ => null,
    };
}
