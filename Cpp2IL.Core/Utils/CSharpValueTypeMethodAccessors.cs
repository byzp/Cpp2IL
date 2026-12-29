using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;

namespace Cpp2IL.Core.Utils;

// Older recovered graphs contain generated struct forwarders that passed a
// managed this pointer to callvirt without constrained. Repair only the exact
// argument-loading wrapper in the reference copy, retaining its mapped body.
internal static class CSharpValueTypeMethodAccessors
{
    private static readonly Regex Name = new("^Cpp2IL_Invoke(Virtual)?Method_[0-9A-F]{8}(?:_[1-9][0-9]*)?$", RegexOptions.CultureInvariant);

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, List<string> report)
    {
        foreach (var module in modules.Where(module => !OutputFormats.CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var owner in module.GetAllTypes().Where(type => type.IsSealed && type.BaseType?.FullName == "System.ValueType"))
        foreach (var helper in owner.Methods)
        {
            if (helper.Name is not { } name || !name.ToString().StartsWith("Cpp2IL_Invoke", StringComparison.Ordinal) || !Name.IsMatch(name)
                || helper.IsStatic || !(helper.IsPublic || helper.IsAssembly)
                || helper.Signature is not { HasThis: true } signature || helper.CilMethodBody is not { } body
                || body.ExceptionHandlers.Count != 0 || body.LocalVariables.Count != 0) continue;
            var loads = signature.ParameterTypes.Count + 1;
            var instructions = body.Instructions;
            if (instructions.Count != loads + 2 || instructions[loads].OpCode != CilOpCodes.Callvirt
                || instructions[loads].Operand is not IMethodDescriptor descriptor
                || instructions[loads + 1].OpCode != CilOpCodes.Ret
                || instructions.Take(loads).Select((instruction, index) => (instruction, index)).Any(pair => !LoadsArgument(pair.instruction, pair.index))) continue;
            IMethodDefOrRef? called = descriptor as IMethodDefOrRef;
            if (descriptor is MethodSpecification { Method: { } method, Signature: { } arguments }
                && arguments.TypeArguments.Count == helper.GenericParameters.Count
                && arguments.TypeArguments.Select((argument, index) => (argument, index)).All(pair => pair.argument is GenericParameterSignature
                    { ParameterType: GenericParameterType.Method } parameter && parameter.Index == pair.index)) called = method;
            if (called?.Signature?.GenericParameterCount != helper.GenericParameters.Count
                || helper.GenericParameters.Count != 0 && descriptor is not MethodSpecification) continue;
            var targets = owner.MethodImplementations.Where(implementation => SignatureComparer.Default.Equals(implementation.Declaration, called))
                .Select(implementation => implementation.Body).OfType<MethodDefinition>()
                .Where(method => method.IsVirtual && method.IsFinal).ToArray();
            if (OwnType(called.DeclaringType, owner))
                targets = owner.Methods.Where(method => method.Name == called.Name && SignatureComparer.Default.Equals(method.Signature, called.Signature)).ToArray();
            if (targets is not [var original] || original.DeclaringType != owner || original.IsStatic || original.IsPublic
                || original.IsAbstract || !SignatureComparer.Default.Equals(signature, original.Signature)
                || !SameConstraints(helper, original)) continue;
            ITypeDefOrRef receiver = owner;
            IMethodDefOrRef destination = original;
            if (owner.GenericParameters.Count != 0)
            {
                receiver = new GenericInstanceTypeSignature(owner, true,
                    owner.GenericParameters.Select((_, index) => new GenericParameterSignature(GenericParameterType.Type, index))).ToTypeDefOrRef();
                destination = new MemberReference(receiver, original.Name, original.Signature);
            }
            instructions[loads].Operand = helper.GenericParameters.Count == 0 ? destination
                : destination.MakeGenericInstanceMethod(helper.GenericParameters.Select((_, index) => new GenericParameterSignature(GenericParameterType.Method, index)));
            if (name.ToString().StartsWith("Cpp2IL_InvokeVirtual", StringComparison.Ordinal))
                instructions.Insert(loads, new CilInstruction(CilOpCodes.Constrained, receiver));
            else instructions[loads].OpCode = CilOpCodes.Call;
            report.Add($"{module.Name}: {helper.FullName}: restored generated value-type forwarder to {original.FullName}");
        }
    }

    private static bool LoadsArgument(CilInstruction instruction, int index) => instruction.OpCode.Code is CilCode.Ldarg or CilCode.Ldarg_S
        or CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2 or CilCode.Ldarg_3 && instruction.GetParameterIndex() == index;

    private static bool SameConstraints(MethodDefinition helper, MethodDefinition target) => helper.GenericParameters.Count == target.GenericParameters.Count
        && helper.GenericParameters.Zip(target.GenericParameters, (left, right) => left.Attributes == right.Attributes
            && left.Constraints.Count == right.Constraints.Count
            && left.Constraints.Zip(right.Constraints, (a, b) => SignatureComparer.Default.Equals(a.Constraint, b.Constraint)).All(same => same)).All(same => same);

    private static bool OwnType(ITypeDefOrRef? type, TypeDefinition owner) => SignatureComparer.Default.Equals(type, owner)
        || type is TypeSpecification { Signature: GenericInstanceTypeSignature generic }
            && SignatureComparer.Default.Equals(generic.GenericType, owner)
            && generic.TypeArguments.Count == owner.GenericParameters.Count
            && generic.TypeArguments.Select((argument, index) => (argument, index)).All(pair => pair.argument is GenericParameterSignature
                { ParameterType: GenericParameterType.Type } parameter && parameter.Index == pair.index);
}
