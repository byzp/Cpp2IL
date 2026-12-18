using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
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
        List<MethodAnalysisContext> candidates, X86RegisterInputs? inputs)
    {
        if (inputs == null || caller.AppContext.Binary is not PE { is32Bit: false } || candidates.Count < 2
            || call.Operands[0] is not Immediate { UnsignedValue: not 0 } target || call.HasNativeReturnBuffer || call.IsVirtualCall) return null;
        var first = candidates[0];
        if (first.DeclaringType is not { IsValueType: false, GenericParameters.Count: 0 } owner
            || candidates.Any(method => method.GenericParameters.Count != 0 || method is ConcreteGenericMethodAnalysisContext
                || method.Name is ".ctor" or ".cctor" || method.UnderlyingPointer != target.UnsignedValue
                || method.IsStatic != first.IsStatic || !ReferenceEquals(method.DeclaringType, owner)
                || !ReferenceEquals(method.ReturnType, first.ReturnType) || method.Parameters.Count != first.Parameters.Count)
            || caller.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(first) != false) return null;
        var argumentBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var count = first.Parameters.Count + (first.IsStatic ? 0 : 1);
        if (count >= Registers.Length || call.Operands.Count < argumentBase + count
            || (call.OpCode == OpCode.CallVoid) != first.IsVoid) return null;
        if (call.NativeArgumentRegisters != null
            && caller.AppContext.InstructionSet.CallingConventionResolver?.HasRawArgumentLayout(call, caller.AppContext) != true) return null;
        if (!first.IsStatic && !MatchesReceiver(TypeOf(call.Operands[argumentBase], caller.AppContext), owner)) return null;
        foreach (var canonical in candidates)
        {
            var valid = true;
            for (var index = 0; index < canonical.Parameters.Count && valid; index++)
            {
                var type = canonical.Parameters[index].ParameterType;
                var argument = call.Operands[argumentBase + (canonical.IsStatic ? 0 : 1) + index];
                valid = type.FullName switch
                {
                    "System.Object" => candidates.All(method => Reference(method.Parameters[index].ParameterType))
                        && (argument is Immediate { Value: 0 } || Reference(TypeOf(argument, caller.AppContext))),
                    "System.Int32" => candidates.All(method => Dword(method.Parameters[index].ParameterType))
                        && (argument is Immediate || Dword(TypeOf(argument, caller.AppContext))),
                    _ => false,
                };
            }
            if (valid && inputs.DoesNotRead(target.UnsignedValue, Registers[count])) return canonical;
        }
        return null;
    }

    internal static bool MethodInfoNotRead(MethodAnalysisContext method, X86RegisterInputs? inputs)
    {
        var count = method.Parameters.Count + (method.IsStatic ? 0 : 1);
        return inputs != null && method.UnderlyingPointer != 0 && method.GenericParameters.Count == 0
            && method.DeclaringType is { GenericParameters.Count: 0 } && count < Registers.Length
            && method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(method) == false
            && inputs.DoesNotRead(method.UnderlyingPointer, Registers[count]);
    }

    private static bool Dword(TypeAnalysisContext? type) => type != null && NativeScalarValueLayout.Width(type) == 4
        && (type.IsEnumType || type.FullName is "System.Int32" or "System.UInt32");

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
