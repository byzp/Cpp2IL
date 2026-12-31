using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils;

// Keep a constructor invocation on existing generic framework storage as a
// direct CIL call. Replacing the call in the source reference graph also avoids
// C#'s unnameable .ctor member without introducing another allocation.
internal static class CSharpGenericObjectConstructors
{
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, List<string> report)
    {
        var framework = modules.Where(module => CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!))
            .ToDictionary(module => module.Assembly!.Name!.ToString());
        var roots = framework.Where(pair => pair.Key is "mscorlib" or "System.Private.CoreLib")
            .SelectMany(pair => pair.Value.GetAllTypes()).Where(type => type.FullName == "System.Object"
                && type.BaseType == null && type.GenericParameters.Count == 0 && type.IsPublic && !type.IsInterface).ToArray();
        var bridges = new Dictionary<MethodDefinition, MethodDefinition>();
        foreach (var module in modules.Where(module => !ReferenceEquals(module, storage)
                     && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody == null) continue;
            // A class directly inheriting the exact runtime Object cannot have
            // a generic framework this/base constructor. Calls on its other
            // receivers still need the existing-storage bridge. Keep derived
            // constructor chains outside this transformation.
            if (method.Name == ".ctor" && (method.DeclaringType?.BaseType is not { } parent
                || !roots.Any(root => SignatureComparer.Default.Equals(parent, root)))) continue;
            foreach (var instruction in method.CilMethodBody.Instructions)
            {
                if (instruction.OpCode != CilOpCodes.Call || instruction.Operand is not IMethodDescriptor { Name: var name, Signature: { } signature } target
                    || name != ".ctor" || !signature.HasThis || signature.GenericParameterCount != 0
                    || signature.CallingConvention != CallingConventionAttributes.Default || signature.ReturnType.ElementType != ElementType.Void
                    || target.DeclaringType is not TypeSpecification { Signature: GenericInstanceTypeSignature generic }
                    || Scope(generic.GenericType) is not { } assembly || !framework.TryGetValue(assembly, out var source)) continue;
                var owner = source.GetAllTypes().SingleOrDefault(type => type.FullName == generic.GenericType.FullName);
                if (owner == null || !owner.IsPublic || owner.DeclaringType != null || owner.IsAbstract || owner.IsInterface || owner.IsImport
                    || owner.BaseType?.FullName is "System.ValueType" or "System.Enum" or "System.Delegate" or "System.MulticastDelegate"
                    || owner.GenericParameters.Count == 0 || owner.GenericParameters.Count != generic.TypeArguments.Count) continue;
                var context = new GenericContext(generic, null);
                var candidates = owner.Methods.Where(candidate => candidate.Name == ".ctor" && candidate.IsPublic && !candidate.IsStatic
                    && candidate.Signature is { HasThis: true, GenericParameterCount: 0 } definition
                    && SignatureComparer.Default.Equals(definition.InstantiateGenericTypes(context), signature.InstantiateGenericTypes(context))).ToArray();
                if (candidates.Length != 1) continue;
                var constructor = candidates[0];
                if (!CSharpFrameworkAccess.CanInvoke(module, constructor)) continue;
                CSharpFrameworkAccess.PreservePermission(module, storage, constructor);
                if (!bridges.TryGetValue(constructor, out var bridge))
                {
                    bridge = Create(constructor, storage);
                    bridges.Add(constructor, bridge);
                    report.Add($"{storage.Name}: {constructor.FullName}: preserved existing generic receiver constructor call in a reference DLL");
                }
                instruction.Operand = module.DefaultImporter.ImportMethod(bridge.MakeGenericInstanceMethod(generic.TypeArguments.ToArray()));
            }
        }
    }

    private static MethodDefinition Create(MethodDefinition constructor, ModuleDefinition storage)
    {
        var helper = storage.GetAllTypes().SingleOrDefault(type => type.FullName == CSharpExistingObjectConstructors.HelperType);
        if (helper == null)
        {
            helper = new TypeDefinition("Cpp2ILInjected", "NativeConstructorCalls", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed,
                storage.CorLibTypeFactory.Object.Type);
            storage.TopLevelTypes.Add(helper);
        }
        var owner = constructor.DeclaringType!;
        var arguments = owner.GenericParameters.Select((_, index) => (TypeSignature)new GenericParameterSignature(GenericParameterType.Method, index)).ToArray();
        var receiver = new GenericInstanceTypeSignature(storage.DefaultImporter.ImportType(owner), false, arguments);
        var context = new GenericContext(receiver, null);
        TypeSignature Import(TypeSignature type) => storage.DefaultImporter.ImportTypeSignature(type.InstantiateGenericTypes(context));
        var signature = MethodSignature.CreateStatic(storage.CorLibTypeFactory.Void, arguments.Length,
            new TypeSignature[] { receiver }.Concat(constructor.Signature!.ParameterTypes.Select(Import)));
        var name = "Generic_" + CSharpExistingObjectConstructors.BridgeName(owner.DeclaringModule!.Assembly!.FullName + "\0" + owner.FullName,
            constructor.Signature.ParameterTypes.Select(type => type.FullName));
        if (helper.Methods.SingleOrDefault(method => method.Name == name) is { } existing)
        {
            if (!SignatureComparer.Default.Equals(existing.Signature, signature)) throw new InvalidOperationException("Generic constructor bridge signature collision.");
            return existing;
        }
        var bridge = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature);
        helper.Methods.Add(bridge);
        foreach (var parameter in owner.GenericParameters)
        {
            var copy = new GenericParameter(parameter.Name, parameter.Attributes & ~GenericParameterAttributes.VarianceMask);
            foreach (var constraint in parameter.Constraints)
                if (constraint.Constraint != null) copy.Constraints.Add(new GenericParameterConstraint(Import(constraint.Constraint.ToTypeSignature(false)).ToTypeDefOrRef()));
            bridge.GenericParameters.Add(copy);
        }
        bridge.ParameterDefinitions.Add(new ParameterDefinition(1, "receiver", 0));
        foreach (var parameter in constructor.ParameterDefinitions.Where(parameter => parameter.Sequence != 0))
        {
            var copy = new ParameterDefinition(checked((ushort)(parameter.Sequence + 1)), parameter.Name,
                parameter.Attributes & ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional));
            foreach (var attribute in parameter.CustomAttributes)
                if (attribute.Constructor != null) copy.CustomAttributes.Add(new CustomAttribute((ICustomAttributeType)storage.DefaultImporter.ImportMethod(attribute.Constructor), attribute.Signature));
            bridge.ParameterDefinitions.Add(copy);
        }
        bridge.CilMethodBody = new CilMethodBody();
        for (var index = 0; index < signature.ParameterTypes.Count; index++) bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, bridge.Parameters[index]);
        bridge.CilMethodBody.Instructions.Add(CilOpCodes.Call, new MemberReference(receiver.ToTypeDefOrRef(), constructor.Name,
            storage.DefaultImporter.ImportMethodSignature(constructor.Signature)));
        bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        return bridge;
    }

    private static string? Scope(ITypeDefOrRef type) => type switch
    {
        TypeDefinition definition => definition.DeclaringModule?.Assembly?.Name,
        TypeReference { Scope: AssemblyReference assembly } => assembly.Name,
        TypeReference { Scope: ITypeDefOrRef parent } => Scope(parent),
        _ => null,
    };
}
