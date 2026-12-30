using System;
using System.Collections.Generic;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils;

// Automatic properties retain the original compiler-named backing field, but
// C# cannot name or address that field. Keep the exact field-address operation
// in the reference image rather than copying a property's value or invoking
// a virtual accessor. Original raw images and field metadata remain intact.
internal static class CSharpAutomaticPropertyStorage
{
    internal const string HelperType = "Cpp2ILInjected.AutomaticPropertyStorage";

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storageModule, List<string> report)
    {
        var sources = modules.Where(module => !ReferenceEquals(module, storageModule)
            && !OutputFormats.CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)).ToArray();
        var fields = sources
            .SelectMany(module => module.GetAllTypes()).SelectMany(type => type.Fields)
            .Where(field => IsBackingField(field.Name!) && !field.IsLiteral && field.Signature is { FieldType: not ByReferenceTypeSignature })
            .ToDictionary(field => Key(field.DeclaringModule!.Assembly!.Name!, field.DeclaringType!.FullName, field.Name!));
        var used = new HashSet<FieldDefinition>();
        var callers = new HashSet<ModuleDefinition>();
        var readonlyAddresses = new List<(ModuleDefinition Module, CilInstruction Instruction, FieldDefinition Field, ITypeDescriptor Owner)>();
        foreach (var module in sources)
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody == null) continue;
            foreach (var instruction in method.CilMethodBody.Instructions)
            {
                var code = instruction.OpCode;
                if (code != CilOpCodes.Ldfld && code != CilOpCodes.Ldflda
                    && code != CilOpCodes.Stfld && code != CilOpCodes.Ldsfld && code != CilOpCodes.Ldsflda && code != CilOpCodes.Stsfld
                    || instruction.Operand is not IFieldDescriptor { DeclaringType: { } owner, Signature: { } signature } operand
                    || !IsBackingField(operand.Name!)) continue;
                var declaration = owner switch
                {
                    TypeSpecification { Signature: GenericInstanceTypeSignature generic } => generic.GenericType,
                    GenericInstanceTypeSignature generic => generic.GenericType,
                    _ => owner,
                };
                var scope = declaration.Scope;
                while (scope is TypeReference enclosing) scope = enclosing.Scope;
                var assembly = scope switch
                {
                    AssemblyReference reference => reference.Name,
                    ModuleDefinition definition => definition.Assembly!.Name,
                    _ => null,
                };
                if (assembly is null || !fields.TryGetValue(Key(assembly, declaration.FullName, operand.Name!), out var field)
                    || !SignatureComparer.Default.Equals(field.Signature, signature)) continue;
                used.Add(field); callers.Add(module);
                if (field.IsInitOnly && (code == CilOpCodes.Ldflda || code == CilOpCodes.Ldsflda))
                    readonlyAddresses.Add((module, instruction, field, owner));
            }
        }
        if (used.Count == 0) return;
        var helper = storageModule.GetAllTypes().SingleOrDefault(type => type.FullName == HelperType);
        if (helper == null)
        {
            helper = new TypeDefinition("Cpp2ILInjected", "AutomaticPropertyStorage",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit,
                storageModule.CorLibTypeFactory.Object.Type);
            storageModule.TopLevelTypes.Add(helper);
        }
        var installed = new HashSet<string>(helper.Methods.Select(method => method.Name!.ToString()));
        foreach (var field in used.OrderBy(field => field.FullName, StringComparer.Ordinal))
        {
            var owner = field.DeclaringType!;
            var name = BridgeName(field.DeclaringModule!.Assembly!.Name!, owner.FullName, field.Name!);
            if (!installed.Add(name)) continue;
            var typeArguments = owner.GenericParameters.Select((_, index) =>
                (TypeSignature)new GenericParameterSignature(GenericParameterType.Method, index)).ToArray();
            var importedOwner = storageModule.DefaultImporter.ImportType(owner);
            var receiver = typeArguments.Length == 0 ? importedOwner.ToTypeSignature(owner.IsValueType)
                : new GenericInstanceTypeSignature(importedOwner, owner.IsValueType, typeArguments);
            var genericContext = typeArguments.Length == 0 ? default
                : new GenericContext((GenericInstanceTypeSignature)receiver, null);
            var fieldType = storageModule.DefaultImporter.ImportTypeSignature(field.Signature!.FieldType.InstantiateGenericTypes(genericContext));
            var signature = MethodSignature.CreateStatic(fieldType.MakeByReferenceType(), typeArguments.Length,
                field.IsStatic ? [] : [owner.IsValueType ? receiver.MakeByReferenceType() : receiver]);
            var bridge = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature);
            helper.Methods.Add(bridge);
            if (!field.IsStatic && owner.IsValueType) ReadonlyReceiver(bridge, storageModule);
            foreach (var parameter in owner.GenericParameters)
            {
                var copy = new GenericParameter(parameter.Name, parameter.Attributes & ~GenericParameterAttributes.VarianceMask);
                foreach (var constraint in parameter.Constraints)
                    if (constraint.Constraint != null)
                        copy.Constraints.Add(new GenericParameterConstraint(storageModule.DefaultImporter.ImportTypeSignature(
                            constraint.Constraint.ToTypeSignature(false).InstantiateGenericTypes(genericContext)).ToTypeDefOrRef()));
                bridge.GenericParameters.Add(copy);
            }
            bridge.CilMethodBody = new CilMethodBody();
            if (!field.IsStatic) bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            IFieldDescriptor target = typeArguments.Length == 0 ? storageModule.DefaultImporter.ImportField(field)
                : new MemberReference(receiver.ToTypeDefOrRef(), field.Name, storageModule.DefaultImporter.ImportFieldSignature(field.Signature));
            bridge.CilMethodBody.Instructions.Add(field.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, target);
            bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            // A store evaluates its receiver and value before the field can
            // fault. Do not introduce an early null check by putting Address
            // on the left-hand side of a C# assignment.
            var writer = new MethodDefinition("Write_" + name["Address_".Length..], MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(fieldType, typeArguments.Length, signature.ParameterTypes.Append(fieldType)));
            helper.Methods.Add(writer);
            if (!field.IsStatic && owner.IsValueType) ReadonlyReceiver(writer, storageModule);
            foreach (var parameter in bridge.GenericParameters)
            {
                var copy = new GenericParameter(parameter.Name, parameter.Attributes);
                foreach (var constraint in parameter.Constraints) copy.Constraints.Add(new GenericParameterConstraint(constraint.Constraint));
                writer.GenericParameters.Add(copy);
            }
            writer.CilMethodBody = new CilMethodBody();
            if (!field.IsStatic) writer.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            writer.CilMethodBody.Instructions.Add(field.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, target);
            writer.CilMethodBody.Instructions.Add(field.IsStatic ? CilOpCodes.Ldarg_0 : CilOpCodes.Ldarg_1);
            writer.CilMethodBody.Instructions.Add(CilOpCodes.Stobj, fieldType.ToTypeDefOrRef());
            writer.CilMethodBody.Instructions.Add(field.IsStatic ? CilOpCodes.Ldarg_0 : CilOpCodes.Ldarg_1);
            writer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            AllowOriginalFieldAccess(storageModule, field.DeclaringModule.Assembly!.Name!);
            report.Add($"{storageModule.Name}: {field.FullName}: preserved automatic-property field address in a reference DLL");
        }
        var marker = storageModule.GetAllTypes().SingleOrDefault(type => type.FullName == "Cpp2ILInjected.AutomaticPropertyStorageAttribute");
        if (marker == null)
        {
            marker = new TypeDefinition("Cpp2ILInjected", "AutomaticPropertyStorageAttribute", TypeAttributes.Public | TypeAttributes.Sealed,
                storageModule.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Attribute"));
            storageModule.TopLevelTypes.Add(marker);
            var constructor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(storageModule.CorLibTypeFactory.Void));
            marker.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Call, marker.BaseType!.CreateMemberReference(".ctor",
                MethodSignature.CreateInstance(storageModule.CorLibTypeFactory.Void)));
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        foreach (var module in callers)
        {
            if (!module.AssemblyReferences.Any(reference => reference.Name == storageModule.Assembly!.Name))
                module.AssemblyReferences.Add(new AssemblyReference(storageModule.Assembly!));
            // Unused AssemblyRef rows can disappear when serializing metadata.
            // A module annotation makes this source-only dependency explicit
            // without changing a method body or its original backing field.
            if (!module.CustomAttributes.Any(attribute => attribute.Constructor?.DeclaringType?.FullName == marker.FullName))
                module.CustomAttributes.Add(new CustomAttribute(module.DefaultImporter.ImportMethod(marker.Methods.Single(method => method.Name == ".ctor"))));
        }
        // ILSpy may infer a readonly local from ldflda of an init-only field,
        // even though the original CIL passes that reference to a mutating
        // call. Replace only that exact address operation in the reference
        // copy, before decompilation can insert a defensive value copy.
        // Explicit ldobj/stloc copies in the original CIL are left intact.
        var addresses = helper.Methods.Where(method => method.Name!.ToString().StartsWith("Address_", StringComparison.Ordinal))
            .ToDictionary(method => method.Name!.ToString());
        foreach (var (module, instruction, field, owner) in readonlyAddresses)
        {
            var name = BridgeName(field.DeclaringModule!.Assembly!.Name!, field.DeclaringType!.FullName, field.Name!);
            var address = module.DefaultImporter.ImportMethod(addresses[name]);
            IMethodDescriptor target = address;
            if (field.DeclaringType.GenericParameters.Count != 0)
            {
                var arguments = owner switch
                {
                    TypeSpecification { Signature: GenericInstanceTypeSignature instance } => instance.TypeArguments,
                    GenericInstanceTypeSignature instance => instance.TypeArguments,
                    _ => field.DeclaringType.GenericParameters.Select((_, index) => (TypeSignature)new GenericParameterSignature(GenericParameterType.Type, index)).ToArray(),
                };
                target = address.MakeGenericInstanceMethod(arguments.Select(module.DefaultImporter.ImportTypeSignature));
            }
            instruction.OpCode = CilOpCodes.Call;
            instruction.Operand = target;
            report.Add($"{module.Name}: {field.FullName}: retained writable CIL field alias before readonly inference");
        }
    }

    internal static bool IsBackingField(string name) => name.StartsWith("<", StringComparison.Ordinal)
        && name.EndsWith(">k__BackingField", StringComparison.Ordinal);

    internal static string BridgeName(string assembly, string owner, string field)
    {
        using var sha = SHA256.Create();
        return "Address_" + BitConverter.ToString(sha.ComputeHash(Encoding.UTF8.GetBytes(Key(assembly, owner.Replace('+', '/'), field)))).Replace("-", "");
    }

    private static string Key(string assembly, string owner, string field) => assembly + "\0" + owner + "\0" + field;

    private static void ReadonlyReceiver(MethodDefinition method, ModuleDefinition module)
    {
        // Borrow the original struct storage, including readonly this/in
        // parameters. The bridge returns the same writable field reference;
        // it does not copy the owner or change its readonly metadata.
        var parameter = new ParameterDefinition(1, "receiver", ParameterAttributes.In);
        var attribute = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "IsReadOnlyAttribute");
        parameter.CustomAttributes.Add(new CustomAttribute(attribute.CreateMemberReference(".ctor",
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))));
        method.ParameterDefinitions.Add(parameter);
    }

    private static void AllowOriginalFieldAccess(ModuleDefinition module, string assemblyName)
    {
        // The CLR recognizes this assembly attribute by name. The bridge only
        // performs operations that already had owner-side access in the input.
        const string attributeName = "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute";
        var attribute = module.GetAllTypes().SingleOrDefault(type => type.FullName == attributeName);
        if (attribute == null)
        {
            attribute = new TypeDefinition("System.Runtime.CompilerServices", "IgnoresAccessChecksToAttribute",
                TypeAttributes.NotPublic | TypeAttributes.Sealed,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Attribute"));
            module.TopLevelTypes.Add(attribute);
            var constructor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
            attribute.Methods.Add(constructor);
            constructor.CilMethodBody = new CilMethodBody();
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Call, attribute.BaseType!.CreateMemberReference(".ctor",
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        if (module.Assembly!.CustomAttributes.Any(custom => custom.Constructor?.DeclaringType?.FullName == attributeName
            && custom.Signature?.FixedArguments is [var argument] && argument.Element?.ToString() == assemblyName)) return;
        module.Assembly.CustomAttributes.Add(new CustomAttribute(attribute.Methods.Single(method => method.Name == ".ctor"),
            new CustomAttributeSignature(new CustomAttributeArgument(module.CorLibTypeFactory.String, assemblyName))));
    }
}
