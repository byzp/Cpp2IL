using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Resolves the unique shared native body for open generic method definitions whose
// declaring type and method generic parameters are ALL reference-type constrained.
// In IL2CPP, every instantiation of an all-reference-constrained generic shares the
// exact all-System.Object native body; the returned ephemeral analysis adapter never
// mutates Il2CppMethodDefinition.MethodPointer or AppContext.MethodsByAddress.
internal static class OpenGenericBodyResolution
{
    internal static bool IsReferenceConstrained(GenericParameterTypeAnalysisContext gp,
        HashSet<GenericParameterTypeAnalysisContext>? visited = null)
    {
        if ((gp.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0)
            return false;
        if ((gp.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0)
            return true;

        visited ??= [];
        if (!visited.Add(gp))
            return false;

        foreach (var constraint in gp.ConstraintTypes)
        {
            if (constraint is GenericParameterTypeAnalysisContext other && IsReferenceConstrained(other, visited))
                return true;

            var def = (constraint as GenericInstanceTypeAnalysisContext)?.GenericType ?? constraint;
            if (def is not ReferencedTypeAnalysisContext && !def.IsInterface && !def.IsValueType
                && def.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"))
                return true;
        }

        return false;
    }

    internal static bool TryResolveAllReferenceSharedBody(MethodAnalysisContext method, out ulong sharedPointer)
    {
        sharedPointer = 0;
        if (method is ConcreteGenericMethodAnalysisContext or OpenGenericSharedMethodAnalysisContext)
            return false;
        if (method.UnderlyingPointer != 0 || method.IsAbstract || method.Definition is not { } def
            || method.DeclaringType is not { } declaringType)
            return false;

        var app = method.AppContext;
        if (app.MetadataVersion is < 29 or > 31.1f || app.Binary is not PE { is32Bit: false }
            || app.InstructionSet is not X86InstructionSet)
            return false;

        var typeParamCount = declaringType.GenericParameters.Count;
        var methodParamCount = method.GenericParameters.Count;
        if (typeParamCount + methodParamCount == 0)
            return false;

        // Value-type generic structs can only share the all-System.Object body when EVERY generic
        // parameter is reference-constrained (guaranteeing identical struct field layout & ABI).
        // Non-value-type generics allow unconstrained parameters (still rejecting `where T : struct`)
        // when IL2CPP emitted a single unique all-System.Object shared body with zero conflicting
        // value-type specializations.
        foreach (var gp in declaringType.GenericParameters)
        {
            if ((gp.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0)
                return false;
            if (declaringType.IsValueType && !IsReferenceConstrained(gp))
                return false;
        }
        foreach (var gp in method.GenericParameters)
        {
            if ((gp.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0)
                return false;
            if (declaringType.IsValueType && !IsReferenceConstrained(gp))
                return false;
        }

        if (!app.Binary.ConcreteGenericMethods.TryGetValue(def, out var registrations) || registrations.Count == 0)
            return false;

        ulong uniquePtr = 0;
        var foundAllObject = false;

        foreach (var reg in registrations)
        {
            if (reg.GenericVariantPtr == 0) continue;
            if (uniquePtr == 0)
                uniquePtr = reg.GenericVariantPtr;
            else if (uniquePtr != reg.GenericVariantPtr)
                return false; // conflicting specialized bodies exist

            if (!declaringType.IsValueType && reg.AdjustorThunkPtr != 0)
                return false;

            if (reg.TypeGenericParams.Length == typeParamCount && reg.MethodGenericParams.Length == methodParamCount
                && reg.TypeGenericParams.All(p => p.Type == Il2CppTypeEnum.IL2CPP_TYPE_OBJECT)
                && reg.MethodGenericParams.All(p => p.Type == Il2CppTypeEnum.IL2CPP_TYPE_OBJECT))
            {
                foundAllObject = true;
            }
        }

        if (!foundAllObject || uniquePtr == 0)
            return false;

        sharedPointer = uniquePtr;
        return true;
    }

    internal static OpenGenericSharedMethodAnalysisContext? TryCreateAnalysisContext(MethodAnalysisContext openDefinition) =>
        TryResolveAllReferenceSharedBody(openDefinition, out var sharedPointer)
            ? new OpenGenericSharedMethodAnalysisContext(openDefinition, sharedPointer)
            : null;
}
