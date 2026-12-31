using System;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils.AsmResolver;

// Keep symbolic framework storage in the reference image. Returning its
// managed address preserves aliases and mutable value receivers across GC.
internal static class FrameworkFieldAccessors
{
    private const string ReadKey = "FrameworkFieldReadAccessor";
    private const string AddressKey = "FrameworkFieldAddressAccessor";

    internal static void Prepare(ApplicationAnalysisContext app)
    {
        if (!app.AssembliesByName.TryGetValue(FrameworkMethodAccessors.AssemblyName, out var assembly)
            || assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly") is not { ManifestModule: { } module }) return;
        var owner = module.GetAllTypes().Single(type => type.FullName == "Cpp2ILInjected.FrameworkMethods");
        var ordinal = owner.NestedTypes.Count;
        // Preserve existing framework bridge identities as new storage owners
        // are added to the reference image.
        foreach (var field in app.AllTypes.SelectMany(type => type.Fields).OrderByDescending(field =>
                     CsRecoveryOutputFormat.IsFrameworkAssembly(field.DeclaringType.DeclaringAssembly.Name)))
        {
            if (field.GetExtraData<FieldDefinition>("AsmResolverField") is not { Signature: { } signature, DeclaringType: { } declaration } original
                || original.IsPublic || original.IsLiteral || original.DeclaringModule == module
                || signature.FieldType is CustomModifierTypeSignature or ByReferenceTypeSignature) continue;
            // An owner-side method cannot publicly expose internal storage
            // types to C# in another assembly. Keep those operations in the
            // reference image, while retaining their original named types.
            if (!CsRecoveryOutputFormat.IsFrameworkAssembly(original.DeclaringModule!.Assembly!.Name!)
                && (NativePropertyFieldReads.HasPublicStorageType(field.FieldType)
                    || !NativePropertyFieldReads.HasAssemblyStorageType(field.FieldType, original.DeclaringModule.Assembly))) continue;
            FrameworkMethodAccessors.AllowAccess(module, original.DeclaringModule.Assembly!.Name!);
            if (original.DeclaringModule.Assembly.Name == "mscorlib") FrameworkMethodAccessors.AllowAccess(module, "System.Private.CoreLib");
            if (field.GetExtraData<MethodDefinition>(ReadKey) is { DeclaringModule: var installed } && installed == module) continue;
            var bridgeOwner = new TypeDefinition("", "Field_" + ordinal++, TypeAttributes.NestedPublic | TypeAttributes.Abstract | TypeAttributes.Sealed,
                module.CorLibTypeFactory.Object.Type);
            owner.NestedTypes.Add(bridgeOwner);
            var arguments = declaration.GenericParameters.Select((_, index) =>
                (TypeSignature)new GenericParameterSignature(GenericParameterType.Method, index)).ToArray();
            var importedOwner = module.DefaultImporter.ImportType(declaration);
            var genericOwner = arguments.Length == 0 ? null : new GenericInstanceTypeSignature(importedOwner, field.DeclaringType.IsValueType, arguments);
            var context = new GenericContext(genericOwner, null);
            TypeSignature Import(TypeSignature type) => module.DefaultImporter.ImportTypeSignature(type.InstantiateGenericTypes(context));
            var receiver = genericOwner ?? importedOwner.ToTypeSignature(field.DeclaringType.IsValueType);
            IFieldDescriptor storage = genericOwner == null ? module.DefaultImporter.ImportField(original)
                : new MemberReference(genericOwner.ToTypeDefOrRef(), original.Name, module.DefaultImporter.ImportFieldSignature(signature));
            Create(false);
            if (!original.IsInitOnly) Create(true);

            void Create(bool address)
            {
                var result = Import(signature.FieldType);
                if (address) result = result.MakeByReferenceType();
                var bridge = new MethodDefinition(address ? "Address" : "Read", MethodAttributes.Private | MethodAttributes.Static,
                    MethodSignature.CreateStatic(result, arguments.Length, original.IsStatic ? []
                        : [field.DeclaringType.IsValueType ? receiver.MakeByReferenceType() : receiver]));
                bridgeOwner.Methods.Add(bridge);
                foreach (var parameter in declaration.GenericParameters)
                {
                    var copy = new GenericParameter(parameter.Name, parameter.Attributes & ~GenericParameterAttributes.VarianceMask);
                    foreach (var constraint in parameter.Constraints)
                        if (constraint.Constraint != null)
                            copy.Constraints.Add(new GenericParameterConstraint(Import(constraint.Constraint.ToTypeSignature(false)).ToTypeDefOrRef()));
                    bridge.GenericParameters.Add(copy);
                }
                if (!original.IsStatic && field.DeclaringType.IsValueType)
                {
                    // The bridge consumes the existing receiver reference. An
                    // in signature also accepts readonly caller storage without
                    // introducing a defensive copy before returning its alias.
                    var parameter = new ParameterDefinition(1, "receiver", ParameterAttributes.In);
                    var marker = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "IsReadOnlyAttribute");
                    parameter.CustomAttributes.Add(new CustomAttribute(marker.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))));
                    bridge.ParameterDefinitions.Add(parameter);
                }
                bridge.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = true, MaxStack = 1 };
                if (!original.IsStatic) bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                bridge.CilMethodBody.Instructions.Add(original.IsStatic ? address ? CilOpCodes.Ldsflda : CilOpCodes.Ldsfld
                    : address ? CilOpCodes.Ldflda : CilOpCodes.Ldfld, storage);
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                field.PutExtraData(address ? AddressKey : ReadKey, bridge);
            }
        }
    }

    internal static IMethodDescriptor? GetDescriptor(FieldAnalysisContext field, bool address)
    {
        var declaration = field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field;
        if (declaration.GetExtraData<MethodDefinition>(address ? AddressKey : ReadKey) is not { } bridge) return null;
        IMethodDescriptor descriptor = bridge;
        if (bridge.GenericParameters.Count != 0)
        {
            if (field.DeclaringType is not GenericInstanceTypeAnalysisContext owner || owner.GenericArguments.Count != bridge.GenericParameters.Count) return null;
            descriptor = bridge.MakeGenericInstanceMethod(owner.GenericArguments.Select(type => type.ToTypeSignature()).ToArray());
        }
        bridge.IsPublic = true;
        return descriptor;
    }
}
