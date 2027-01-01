using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class MetadataValueProof
{
    internal static Dictionary<LocalVariable, Instruction> Definitions(IEnumerable<Instruction> instructions) => instructions
        .Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
        .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());

    internal static IOperand Origin(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        var visited = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable or Immediate or StringLiteral or TypeAnalysisContext] })
            {
                operand = definition.Operands[1];
                continue;
            }
            // Chase uniform / trivial loop-header Phis whose non-self incoming edges all agree on one operand.
            if (definition is { OpCode: OpCode.Phi, Operands.Count: > 1 })
            {
                IOperand? unique = null;
                var uniform = true;
                for (var i = 1; i < definition.Operands.Count; i++)
                {
                    var inc = definition.Operands[i];
                    if (ReferenceEquals(inc, local)) continue;
                    if (unique == null) unique = inc;
                    else if (!ReferenceEquals(unique, inc) && !(unique is Immediate ia && inc is Immediate ib && ia.Value == ib.Value)
                        && !(unique is StringLiteral sa && inc is StringLiteral sb && sa.Value == sb.Value))
                    { uniform = false; break; }
                }
                if (uniform && unique is LocalVariable or Immediate or StringLiteral or TypeAnalysisContext)
                {
                    operand = unique;
                    continue;
                }
            }
            break;
        }
        return operand;
    }

    internal static TypeAnalysisContext? ExactType(IOperand operand, Dictionary<LocalVariable, Instruction> definitions,
        MethodAnalysisContext? ownerMethod = null)
    {
        var pending = new Stack<IOperand>(); pending.Push(operand);
        var visited = new HashSet<LocalVariable>();
        TypeAnalysisContext? result = null;
        while (pending.Count != 0)
        {
            var value = pending.Pop();
            if (value is RuntimeClassTypeAnalysisContext runtimeClass)
                value = runtimeClass.RepresentedType;
            if (value is TypeAnalysisContext type
                && (ownerMethod != null ? IsValidClassTokenInMethod(type, ownerMethod) : IsClosedClassToken(type)))
            {
                if (result != null && !NativeMethodInfoDispatchRecovery.SameType(result, type)) return null;
                result = type;
            }
            else if (value is LocalVariable local)
            {
                if (!visited.Add(local)) continue;
                if (!definitions.TryGetValue(local, out var definition)) return null;
                if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) pending.Push(source);
                else if (definition.OpCode == OpCode.Phi && definition.Operands.Count > 1)
                    foreach (var incoming in definition.Operands.Skip(1)) pending.Push(incoming);
                else return null;
            }
            else return null;
        }
        return result; // cycles alone do not establish a type
    }

    internal static bool IsClosedClassToken(TypeAnalysisContext type) => KeyFunctionRecovery.IsInstTarget(type)
        && (type is not ReferencedTypeAnalysisContext
            || type is GenericInstanceTypeAnalysisContext or SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext)
        && !HasGenericVariable(type);

    internal static bool IsValidClassTokenInMethod(TypeAnalysisContext type, MethodAnalysisContext method) =>
        IsClosedClassToken(type)
        || KeyFunctionRecovery.IsInstTarget(type)
            && (type is not ReferencedTypeAnalysisContext || type is GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext or SzArrayTypeAnalysisContext)
            && OnlyOwnedGenericVariables(type, method);

    private static bool OnlyOwnedGenericVariables(TypeAnalysisContext type, MethodAnalysisContext method) => type switch
    {
        GenericParameterTypeAnalysisContext gp =>
            ReferenceEquals(gp.Owner, method) || ReferenceEquals(gp.Owner, method.DeclaringType)
            || method is OpenGenericSharedMethodAnalysisContext open && ReferenceEquals(gp.Owner, open.OpenDefinition),
        GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.All(arg => OnlyOwnedGenericVariables(arg, method)),
        WrappedTypeAnalysisContext wrapped => OnlyOwnedGenericVariables(wrapped.ElementType, method),
        _ => type.GenericParameters.Count == 0 || ReferenceEquals(type, method.DeclaringType),
    };

    private static bool HasGenericVariable(TypeAnalysisContext type) => type switch
    {
        GenericParameterTypeAnalysisContext => true,
        GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.Any(HasGenericVariable),
        WrappedTypeAnalysisContext wrapped => HasGenericVariable(wrapped.ElementType),
        _ => type.GenericParameters.Count != 0,
    };

    internal static bool SameValue(IOperand left, IOperand right, Dictionary<LocalVariable, Instruction> definitions)
    {
        left = Origin(left, definitions); right = Origin(right, definitions);
        return ReferenceEquals(left, right) || left is Immediate a && right is Immediate b && a.Value == b.Value
            || left is StringLiteral x && right is StringLiteral y && x.Value == y.Value
            || ExactType(left, definitions) is { } type && ExactType(right, definitions) is { } otherType
                && NativeMethodInfoDispatchRecovery.SameType(type, otherType);
    }
}
