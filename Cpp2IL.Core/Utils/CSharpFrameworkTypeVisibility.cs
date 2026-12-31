using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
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
            var scope = referenced.Scope;
            while (scope is TypeReference parent) scope = parent.Scope;
            var assembly = scope switch
            {
                AssemblyReference reference => reference.Name!.ToString(),
                ModuleDefinition definition => definition.Assembly!.Name!.ToString(),
                _ => null,
            };
            if (assembly == null || !framework.TryGetValue(assembly, out var definitions)
                || !definitions.TryGetValue(referenced.FullName, out var declaration)) return;
            for (var current = declaration; current != null; current = current.DeclaringType)
            {
                if (current.IsPublic || current.IsNestedPublic) continue;
                if (current.DeclaringType == null) current.IsPublic = true;
                else current.IsNestedPublic = true;
                report.Add($"{assembly}: {current.FullName}: exposed original framework type name only in the compiler reference graph");
            }
        }
    }
}
