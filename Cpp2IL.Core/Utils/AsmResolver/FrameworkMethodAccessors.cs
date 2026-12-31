using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils.AsmResolver;

// Keep calls to framework implementation members as exact CIL in a reference
// assembly. Static bridges preserve receiver timing, dispatch and byref aliases
// without adding members to the framework or decompiling its private calls.
internal static class FrameworkMethodAccessors
{
    internal const string AssemblyName = "System.Cpp2IL.FrameworkMethods";
    private const string DirectKey = "FrameworkDirectMethodAccessor";
    private const string VirtualKey = "FrameworkVirtualMethodAccessor";

    internal static void PrepareAssembly(ApplicationAnalysisContext app)
    {
        if (app.AssembliesByName.ContainsKey(AssemblyName))
            throw new DecompilerException("The framework method reference assembly already exists");
        app.InjectAssembly(AssemblyName, new Version(1, 0, 0, 0))
            .InjectType("Cpp2ILInjected", "FrameworkMethods", app.SystemTypes.SystemObjectType,
                System.Reflection.TypeAttributes.Public | System.Reflection.TypeAttributes.Abstract | System.Reflection.TypeAttributes.Sealed);
    }

    internal static void Prepare(ApplicationAnalysisContext app)
    {
        if (!app.AssembliesByName.TryGetValue(AssemblyName, out var assembly)
            || assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly") is not { ManifestModule: { } module }) return;
        var owner = module.GetAllTypes().Single(type => type.FullName == "Cpp2ILInjected.FrameworkMethods");
        var ordinal = owner.NestedTypes.Count;
        foreach (var target in app.AllTypes.SelectMany(type => type.Methods))
        {
            if (target.GetExtraData<MethodDefinition>("AsmResolverMethod") is not { Signature: { } signature } original
                || original.IsPublic || original.Name is null || original.Name.ToString().StartsWith(".", StringComparison.Ordinal)
                || original.DeclaringModule == module
                || !CsRecoveryOutputFormat.IsFrameworkAssembly(original.DeclaringModule!.Assembly!.Name!)
                || signature.CallingConvention != CallingConventionAttributes.Default) continue;
            AllowAccess(module, original.DeclaringModule.Assembly!.Name!);
            if (original.DeclaringModule.Assembly.Name == "mscorlib") AllowAccess(module, "System.Private.CoreLib");
            if (!original.IsAbstract) Create(target, original, false);
            if (!original.IsStatic) Create(target, original, true);
        }

        void Create(MethodAnalysisContext target, MethodDefinition original, bool virtualCall)
        {
            var key = virtualCall ? VirtualKey : DirectKey;
            if (target.GetExtraData<MethodDefinition>(key) is { DeclaringModule: var existing } && existing == module) return;
            var bridgeOwner = target.GetExtraData<MethodDefinition>(DirectKey)?.DeclaringType
                ?? target.GetExtraData<MethodDefinition>(VirtualKey)?.DeclaringType;
            if (bridgeOwner == null)
            {
                bridgeOwner = new TypeDefinition("", "Method_" + ordinal++, TypeAttributes.NestedPublic | TypeAttributes.Abstract | TypeAttributes.Sealed,
                    module.CorLibTypeFactory.Object.Type);
                owner.NestedTypes.Add(bridgeOwner);
            }
            var declaration = original.DeclaringType!;
            var typeArguments = declaration.GenericParameters.Select((_, index) =>
                (TypeSignature)new GenericParameterSignature(GenericParameterType.Method, index)).ToArray();
            var methodArguments = original.GenericParameters.Select((_, index) =>
                (TypeSignature)new GenericParameterSignature(GenericParameterType.Method, typeArguments.Length + index)).ToArray();
            var importedOwner = module.DefaultImporter.ImportType(declaration);
            var genericOwner = typeArguments.Length == 0 ? null
                : new GenericInstanceTypeSignature(importedOwner, target.DeclaringType!.IsValueType, typeArguments);
            var genericContext = new GenericContext(genericOwner,
                methodArguments.Length == 0 ? null : new GenericInstanceMethodSignature(methodArguments));
            TypeSignature Import(TypeSignature type) => module.DefaultImporter.ImportTypeSignature(type.InstantiateGenericTypes(genericContext));
            var receiver = genericOwner ?? importedOwner.ToTypeSignature(target.DeclaringType!.IsValueType);
            var parameters = original.Signature!.ParameterTypes.Select(Import);
            if (!original.IsStatic) parameters = new[] { target.DeclaringType!.IsValueType ? receiver.MakeByReferenceType() : receiver }.Concat(parameters);
            var bridge = new MethodDefinition(virtualCall ? "InvokeVirtual" : "Invoke", MethodAttributes.Private | MethodAttributes.Static,
                MethodSignature.CreateStatic(Import(original.Signature.ReturnType), typeArguments.Length + methodArguments.Length, parameters));
            bridgeOwner.Methods.Add(bridge);
            foreach (var parameter in declaration.GenericParameters.Concat(original.GenericParameters))
            {
                var copy = new GenericParameter(parameter.Name, parameter.Attributes & ~GenericParameterAttributes.VarianceMask);
                foreach (var constraint in parameter.Constraints)
                    if (constraint.Constraint != null)
                        copy.Constraints.Add(new GenericParameterConstraint(Import(constraint.Constraint.ToTypeSignature(false)).ToTypeDefOrRef()));
                bridge.GenericParameters.Add(copy);
            }
            foreach (var parameter in original.ParameterDefinitions)
            {
                var sequence = parameter.Sequence == 0 ? 0 : parameter.Sequence + (original.IsStatic ? 0 : 1);
                var copy = new ParameterDefinition(checked((ushort)sequence), parameter.Name,
                    parameter.Attributes & ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional));
                foreach (var attribute in parameter.CustomAttributes)
                    if (attribute.Constructor != null)
                        copy.CustomAttributes.Add(new CustomAttribute((ICustomAttributeType)module.DefaultImporter.ImportMethod(attribute.Constructor), attribute.Signature));
                bridge.ParameterDefinitions.Add(copy);
            }
            if (!original.IsStatic && target.DeclaringType!.IsValueType)
            {
                var parameter = new ParameterDefinition(1, "receiver", ParameterAttributes.In);
                var marker = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "IsReadOnlyAttribute");
                parameter.CustomAttributes.Add(new CustomAttribute(marker.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))));
                bridge.ParameterDefinitions.Add(parameter);
            }
            IMethodDefOrRef destination = genericOwner == null ? module.DefaultImporter.ImportMethod(original)
                : new MemberReference(genericOwner.ToTypeDefOrRef(), original.Name, module.DefaultImporter.ImportMethodSignature(original.Signature));
            IMethodDescriptor call = methodArguments.Length == 0 ? destination : destination.MakeGenericInstanceMethod(methodArguments);
            bridge.CilMethodBody = new CilMethodBody
            {
                ComputeMaxStackOnBuild = true,
                MaxStack = Math.Max(1, bridge.Signature!.ParameterTypes.Count),
            };
            foreach (var parameter in bridge.Parameters) bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, parameter);
            if (virtualCall && target.DeclaringType!.IsValueType)
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Constrained, receiver.ToTypeDefOrRef());
            bridge.CilMethodBody.Instructions.Add(virtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call, call);
            bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            target.PutExtraData(key, bridge);
        }
    }

    internal static IMethodDescriptor? GetDescriptor(MethodAnalysisContext target, bool virtualCall)
    {
        var declaration = target is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : target;
        if (declaration.GetExtraData<MethodDefinition>(virtualCall ? VirtualKey : DirectKey) is not { } bridge) return null;
        IMethodDescriptor descriptor = bridge;
        if (bridge.GenericParameters.Count != 0)
        {
            if (target is not ConcreteGenericMethodAnalysisContext closed) return null;
            var arguments = closed.TypeGenericParameters.Concat(closed.MethodGenericParameters).Select(type => type.ToTypeSignature()).ToArray();
            if (arguments.Length != bridge.GenericParameters.Count) return null;
            descriptor = bridge.MakeGenericInstanceMethod(arguments);
        }
        // The reference image is written after callers. Only used bridges
        // expose signature types to C# metadata restoration.
        bridge.IsPublic = true;
        return descriptor;
    }

    internal static void PrepareCallerAccess(ApplicationAnalysisContext app)
    {
        if (!app.AssembliesByName.TryGetValue(AssemblyName, out var assembly)
            || assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly") is not { ManifestModule: { } bridge }) return;
        AllowAccess(bridge, "System.Private.CoreLib");
        var targets = app.Assemblies.Where(candidate => candidate.Name != AssemblyName && CsRecoveryOutputFormat.IsFrameworkAssembly(candidate.Name))
            .Select(candidate => candidate.Name).Concat(bridge.AssemblyReferences.Select(reference => reference.Name!.ToString()))
            .Concat(new[] { "System.Private.CoreLib" }).Distinct().ToArray();
        foreach (var caller in app.Assemblies.Where(candidate => !CsRecoveryOutputFormat.IsFrameworkAssembly(candidate.Name)
                     && candidate.Types.Any(type => type.Methods.Count != 0)))
            if (caller.GetExtraData<AssemblyDefinition>("AsmResolverAssembly") is { ManifestModule: { } module })
                AllowCallerAccess(module, bridge, targets);
    }

    internal static void AllowCallerAccess(ModuleDefinition caller, ModuleDefinition bridge, IEnumerable<string> targets)
    {
        // Public signatures can carry a private framework value type. Its
        // caller may then use array/field instructions naming that type. Keep
        // the original visibility and allow those same inlined accesses.
        const string name = "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute";
        var constructor = bridge.GetAllTypes().Single(type => type.FullName == name).Methods.Single(method => method.Name == ".ctor");
        foreach (var target in targets)
            if (!caller.Assembly!.CustomAttributes.Any(attribute => attribute.Constructor?.DeclaringType?.FullName == name
                    && attribute.Signature?.FixedArguments is [var argument] && argument.Element?.ToString() == target))
                caller.Assembly.CustomAttributes.Add(new CustomAttribute((ICustomAttributeType)caller.DefaultImporter.ImportMethod(constructor),
                    new CustomAttributeSignature(new CustomAttributeArgument(caller.CorLibTypeFactory.String, target))));
    }

    internal static void AllowAccess(ModuleDefinition module, string assemblyName)
    {
        const string name = "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute";
        var attribute = module.GetAllTypes().SingleOrDefault(type => type.FullName == name);
        if (attribute == null)
        {
            attribute = new TypeDefinition("System.Runtime.CompilerServices", "IgnoresAccessChecksToAttribute", TypeAttributes.Public | TypeAttributes.Sealed,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Attribute"));
            module.TopLevelTypes.Add(attribute);
            var usage = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "AttributeUsageAttribute");
            var targets = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "AttributeTargets");
            attribute.CustomAttributes.Add(new CustomAttribute(usage.CreateMemberReference(".ctor",
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [targets.ToTypeSignature(true)])),
                new CustomAttributeSignature([new CustomAttributeArgument(targets.ToTypeSignature(true), 1)],
                    [new CustomAttributeNamedArgument(CustomAttributeArgumentMemberType.Property, "AllowMultiple", module.CorLibTypeFactory.Boolean,
                        new CustomAttributeArgument(module.CorLibTypeFactory.Boolean, true))])));
            var constructor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
            attribute.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Call, attribute.BaseType!.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        if (!module.Assembly!.CustomAttributes.Any(custom => custom.Constructor?.DeclaringType?.FullName == name
            && custom.Signature?.FixedArguments is [var argument] && argument.Element?.ToString() == assemblyName))
            module.Assembly.CustomAttributes.Add(new CustomAttribute(attribute.Methods.Single(method => method.Name == ".ctor"),
                new CustomAttributeSignature(new CustomAttributeArgument(module.CorLibTypeFactory.String, assemblyName))));
    }
}
