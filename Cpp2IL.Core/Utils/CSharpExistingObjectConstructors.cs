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
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils;

// C# cannot call a constructor on storage already allocated by native code.
// A public framework constructor can still be called by exact CIL, retaining
// the receiver and argument order instead of allocating a replacement object.
internal static class CSharpExistingObjectConstructors
{
    internal const string HelperType = "Cpp2ILInjected.NativeConstructorCalls";

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storageModule, List<string> report)
    {
        var coreName = storageModule.CorLibTypeFactory.CorLibScope switch
        {
            AssemblyReference reference => reference.Name,
            ModuleDefinition definition => definition.Assembly!.Name,
            _ => throw new InvalidOperationException("Constructor bridge requires a known core library."),
        };
        var corlib = modules.Single(module => module.Assembly!.Name == coreName);
        var types = corlib.GetAllTypes().ToDictionary(type => type.FullName);
        var framework = modules.Where(module => CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!))
            .ToDictionary(module => module.Assembly!.Name!.ToString(), module => module.GetAllTypes().ToDictionary(type => type.FullName));
        var definitions = modules.ToDictionary(module => module.Assembly!.Name!.ToString(), module => module.GetAllTypes().ToDictionary(type => type.FullName));
        var constructors = framework.Values.SelectMany(dictionary => dictionary.Values).Where(type => type.IsPublic && !type.IsInterface && !type.IsAbstract && !type.IsImport
                && type.DeclaringType == null
                && type.GenericParameters.Count == 0 && type.FullName != "System.String"
                && type.BaseType?.FullName is not ("System.ValueType" or "System.Enum" or "System.Delegate" or "System.MulticastDelegate"))
            .SelectMany(type => type.Methods).Where(method => method.Name == ".ctor" && method.IsPublic && !method.IsStatic
                && method.Signature is { HasThis: true, GenericParameterCount: 0 } signature
                && signature.CallingConvention == CallingConventionAttributes.Default && signature.ReturnType.ElementType == ElementType.Void
                && signature.ParameterTypes.All(type => PublicParameter(type, types)))
            .GroupBy(method => method.FullName).ToDictionary(group => group.Key, group => group.ToArray());
        var used = new HashSet<MethodDefinition>();
        var calls = new List<(ModuleDefinition Module, CilInstruction Instruction, MethodDefinition Constructor)>();
        foreach (var module in modules.Where(module => module != storageModule && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody == null) continue;
            foreach (var instruction in method.CilMethodBody.Instructions)
                if (instruction.OpCode == CilOpCodes.Call && instruction.Operand is IMethodDescriptor target
                    && constructors.TryGetValue(target.FullName, out var matches))
                    foreach (var constructor in matches)
                        if (SignatureComparer.Default.Equals(target, constructor) && CSharpFrameworkAccess.CanInvoke(module, constructor)
                            && !IsConstructorChain(method, constructor.DeclaringType!, definitions))
                        {
                            CSharpFrameworkAccess.PreservePermission(module, storageModule, constructor);
                            used.Add(constructor); calls.Add((module, instruction, constructor));
                        }
        }
        if (used.Count == 0) return;
        var helper = storageModule.GetAllTypes().SingleOrDefault(type => type.FullName == HelperType);
        if (helper == null)
        {
            helper = new TypeDefinition("Cpp2ILInjected", "NativeConstructorCalls",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, storageModule.CorLibTypeFactory.Object.Type);
            storageModule.TopLevelTypes.Add(helper);
        }
        var bridges = new Dictionary<MethodDefinition, MethodDefinition>();
        foreach (var constructor in used.OrderBy(method => method.DeclaringModule!.Assembly!.FullName + "\0" + method.FullName, StringComparer.Ordinal))
        {
            var signature = MethodSignature.CreateStatic(storageModule.CorLibTypeFactory.Void,
                new[] { storageModule.DefaultImporter.ImportTypeSignature(constructor.DeclaringType!.ToTypeSignature(false)) }
                    .Concat(constructor.Signature!.ParameterTypes.Select(storageModule.DefaultImporter.ImportTypeSignature)));
            var name = BridgeName(constructor.DeclaringModule!.Assembly!.FullName + "\0" + constructor.DeclaringType!.FullName,
                constructor.Signature!.ParameterTypes.Select(type => type.FullName));
            var existing = helper.Methods.FirstOrDefault(method => method.Name == name);
            if (existing != null)
            {
                if (!SignatureComparer.Default.Equals(existing.Signature, signature)) throw new InvalidOperationException("Constructor bridge signature collision.");
                bridges.Add(constructor, existing);
                continue;
            }
            var bridge = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature);
            helper.Methods.Add(bridge);
            bridge.ParameterDefinitions.Add(new ParameterDefinition(1, "receiver", 0));
            for (var index = 0; index < constructor.Signature.ParameterTypes.Count; index++)
                bridge.ParameterDefinitions.Add(new ParameterDefinition((ushort)(index + 2), "arg" + index, 0));
            bridge.CilMethodBody = new CilMethodBody();
            for (var index = 0; index < signature.ParameterTypes.Count; index++)
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, bridge.Parameters[index]);
            bridge.CilMethodBody.Instructions.Add(CilOpCodes.Call, storageModule.DefaultImporter.ImportMethod(constructor));
            bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            bridges.Add(constructor, bridge);
            report.Add($"{storageModule.Name}: {constructor.FullName}: preserved existing receiver constructor call in a reference DLL");
        }
        foreach (var (module, instruction, constructor) in calls)
            instruction.Operand = module.DefaultImporter.ImportMethod(bridges[constructor]);
    }

    internal static string BridgeName(string owner, IEnumerable<string> parameters)
    {
        using var sha = SHA256.Create();
        return "Initialize_" + BitConverter.ToString(sha.ComputeHash(Encoding.UTF8.GetBytes(owner + "\0" + string.Join("\0", parameters)))).Replace("-", "");
    }

    private static bool PublicParameter(TypeSignature signature, Dictionary<string, TypeDefinition> types) => signature switch
    {
        CorLibTypeSignature => true,
        SzArrayTypeSignature array => PublicParameter(array.BaseType, types),
        ArrayTypeSignature array => PublicParameter(array.BaseType, types),
        TypeDefOrRefSignature type => types.TryGetValue(type.FullName, out var definition) && definition.IsPublic
            && SignatureComparer.Default.Equals(type.Type, definition)
            && definition.GenericParameters.Count == 0,
        _ => false,
    };

    internal static bool IsConstructorChain(MethodDefinition caller, TypeDefinition target,
        Dictionary<string, Dictionary<string, TypeDefinition>> definitions)
    {
        if (caller.Name != ".ctor") return false;
        ITypeDefOrRef? current = caller.DeclaringType;
        for (var depth = 0; current != null && depth < 64; depth++)
        {
            var generic = (current as TypeSpecification)?.Signature as GenericInstanceTypeSignature;
            var reference = generic?.GenericType ?? current;
            if (SignatureComparer.Default.Equals(reference, target)) return true;
            TypeDefinition? definition = reference as TypeDefinition;
            if (definition == null)
            {
                var scope = reference.Scope;
                while (scope is TypeReference parent) scope = parent.Scope;
                var assembly = scope switch { AssemblyReference value => value.Name!.ToString(), ModuleDefinition value => value.Assembly!.Name!.ToString(), _ => null };
                if (assembly == null || !definitions.TryGetValue(assembly, out var module) || !module.TryGetValue(reference.FullName, out definition)
                    || !SignatureComparer.Default.Equals(reference, definition)) return true;
            }
            if (definition.BaseType == null) return false;
            // Named base types already carry the original module/assembly
            // identity. ToTypeSignature can replace core names with host core
            // signatures; instantiate only an actual type specification.
            current = generic != null && definition.BaseType is TypeSpecification { Signature: { } signature }
                ? signature.InstantiateGenericTypes(new GenericContext(generic, null)).ToTypeDefOrRef()
                : definition.BaseType;
        }
        return true;
    }
}
