using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils;

// CIL and the original access attributes can name internal framework types.
// Make those names available only in the compiler reference graph. Calls,
// handles, layouts and the runtime framework image keep their original identity.
internal static class CSharpFrameworkTypeVisibility
{
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, List<string> report)
    {
        var framework = modules.Where(module => CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!))
            .ToDictionary(module => module.Assembly!.Name!.ToString(), module => module.GetAllTypes().ToDictionary(type => type.FullName));
        // ILSpy can synthesize reference reinterpretation calls from ldind /
        // ldflda. They have no original call token for the scan below to see.
        foreach (var definitions in framework.Values)
            if (definitions.TryGetValue("System.Runtime.CompilerServices.Unsafe", out var intrinsic)
                && !intrinsic.IsPublic && intrinsic.IsAbstract && intrinsic.IsSealed && intrinsic.DeclaringType == null
                && intrinsic.Methods.Any(method => method.Name == "As" && method.IsPublic && method.IsStatic
                    && method.Signature is { GenericParameterCount: 2,
                        ReturnType: ByReferenceTypeSignature { BaseType: GenericParameterSignature { ParameterType: GenericParameterType.Method, Index: 1 } },
                        ParameterTypes: [ByReferenceTypeSignature { BaseType: GenericParameterSignature { ParameterType: GenericParameterType.Method, Index: 0 } }] }))
            {
                CSharpFrameworkAccess.Record(intrinsic);
                intrinsic.IsPublic = true;
                report.Add($"{intrinsic.DeclaringModule!.Assembly!.Name}: {intrinsic.FullName}: exposed existing reference reinterpretation API only in the compiler reference graph");
            }
        foreach (var module in modules.Where(module => !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)
                     && module.Assembly.Name != "Cpp2IL.NativeReferences"))
        foreach (var type in module.GetAllTypes())
        {
            if (type.BaseType != null) Expose(type.BaseType);
            foreach (var constraint in type.GenericParameters.SelectMany(parameter => parameter.Constraints))
                if (constraint.Constraint != null) Expose(constraint.Constraint);
            foreach (var implementation in type.Interfaces) if (implementation.Interface != null) Expose(implementation.Interface);
            foreach (var field in type.Fields) if (field.Signature != null) Expose(field.Signature.FieldType);
            foreach (var method in type.Methods)
            {
                foreach (var constraint in method.GenericParameters.SelectMany(parameter => parameter.Constraints))
                    if (constraint.Constraint != null) Expose(constraint.Constraint);
                if (method.Signature is { } methodSignature)
                {
                    Expose(methodSignature.ReturnType);
                    foreach (var parameter in methodSignature.ParameterTypes) Expose(parameter);
                }
                if (method.CilMethodBody is not { } body) continue;
                foreach (var local in body.LocalVariables) Expose(local.VariableType);
                foreach (var instruction in body.Instructions)
                {
                    if ((instruction.OpCode == CilOpCodes.Newobj || instruction.OpCode == CilOpCodes.Call)
                        && instruction.Operand is IMethodDescriptor constructor)
                        ExposeConstructor(module, constructor, instruction.OpCode == CilOpCodes.Call);
                    if (instruction.Operand is MethodSpecification { Signature: { } arguments })
                        foreach (var argument in arguments.TypeArguments) Expose(argument);
                    switch (instruction.Operand)
                    {
                        case IMethodDescriptor { DeclaringType: { } owner, Signature: { } signature }:
                            Expose(owner); Expose(signature.ReturnType);
                            foreach (var parameter in signature.ParameterTypes) Expose(parameter);
                            break;
                        case IFieldDescriptor { DeclaringType: { } owner, Signature: { } signature }:
                            Expose(owner); Expose(signature.FieldType);
                            break;
                        case ITypeDescriptor referenced: Expose(referenced); break;
                    }
                }
            }
        }

        void ExposeConstructor(ModuleDefinition caller, IMethodDescriptor target, bool existingValue)
        {
            if (target.Name != ".ctor" || target.Signature is not { HasThis: true, GenericParameterCount: 0 } signature
                || signature.ReturnType.ElementType != ElementType.Void || signature.CallingConvention != CallingConventionAttributes.Default
                || target.DeclaringType == null) return;
            var generic = (target.DeclaringType as TypeSpecification)?.Signature as GenericInstanceTypeSignature;
            if ((generic?.GenericType ?? target.DeclaringType) is not ITypeDefOrRef reference) return;
            var assembly = Scope(reference);
            if (assembly == null || !framework.TryGetValue(assembly, out var definitions)
                || !definitions.TryGetValue(reference.FullName, out var owner) || owner.IsInterface || owner.IsAbstract || owner.IsImport
                // ILSpy represents a value constructor call through ldloca as
                // new T(...). Reference constructors on existing objects need
                // a bridge that retains the original receiver instead.
                || existingValue && owner.BaseType?.FullName != "System.ValueType"
                || owner.GenericParameters.Count != (generic?.TypeArguments.Count ?? 0)
                || !caller.Assembly!.CustomAttributes.Any(attribute => attribute.Constructor?.DeclaringType?.FullName ==
                    "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute"
                    && attribute.Signature?.FixedArguments is [var value] && value.Element?.ToString() == assembly)) return;
            var context = new GenericContext(generic, null);
            var candidates = owner.Methods.Where(method => method.Name == ".ctor" && !method.IsStatic && !method.IsVirtual && !method.IsAbstract
                && method.Signature is { HasThis: true, GenericParameterCount: 0 } definition
                && SignatureComparer.Default.Equals(definition.InstantiateGenericTypes(context), signature.InstantiateGenericTypes(context))).ToArray();
            if (candidates is not [var constructor] || constructor.IsPublic) return;
            CSharpFrameworkAccess.Record(constructor);
            constructor.IsPublic = true;
            report.Add($"{assembly}: {constructor.FullName}: exposed exact invoked constructor only in the compiler reference graph");
        }

        void Expose(ITypeDescriptor type)
        {
            switch (type)
            {
                case GenericInstanceTypeSignature generic:
                    Expose(generic.GenericType);
                    foreach (var argument in generic.TypeArguments) Expose(argument);
                    return;
                case TypeSpecification specification:
                    if (specification.Signature != null) Expose(specification.Signature);
                    return;
                case TypeSpecificationSignature specification:
                    if (specification.BaseType != null) Expose(specification.BaseType);
                    return;
                case CorLibTypeSignature primitive: Expose(primitive.Type); return;
                case TypeDefOrRefSignature signature: Expose(signature.Type); return;
                case not ITypeDefOrRef: return;
            }
            var referenced = (ITypeDefOrRef)type;
            var assembly = Scope(referenced);
            if (assembly == null || !framework.TryGetValue(assembly, out var definitions)
                || !definitions.TryGetValue(referenced.FullName, out var declaration)) return;
            for (var current = declaration; current != null; current = current.DeclaringType)
            {
                if (current.IsPublic || current.IsNestedPublic) continue;
                CSharpFrameworkAccess.Record(current);
                if (current.DeclaringType == null) current.IsPublic = true;
                else current.IsNestedPublic = true;
                report.Add($"{assembly}: {current.FullName}: exposed original framework type name only in the compiler reference graph");
            }
        }
    }

    private static string? Scope(ITypeDefOrRef type)
    {
        var scope = type.Scope;
        while (scope is TypeReference parent) scope = parent.Scope;
        return scope switch
        {
            AssemblyReference reference => reference.Name!.ToString(),
            ModuleDefinition definition => definition.Assembly!.Name!.ToString(),
            _ => null,
        };
    }
}
