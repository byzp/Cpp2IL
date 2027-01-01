using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Utils;

// Explicit interface properties have no callable C# member name. Keep an
// owner-side access helper's exact body call in its reference image instead.
internal static class CSharpExplicitPropertyCalls
{
    internal const string HelperType = "Cpp2ILInjected.NativeExplicitPropertyCalls";

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, List<string> report)
    {
        var declarations = modules.SelectMany(module => module.GetAllTypes()).ToLookup(type => type.FullName, StringComparer.Ordinal);
        var bridges = new Dictionary<(MethodDefinition Method, bool Virtual), MethodDefinition>();
        foreach (var module in modules.Where(module => module != storage && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var owner in module.GetAllTypes())
        {
            if (owner.GenericParameters.Count != 0 || owner.IsInterface || owner.BaseType?.FullName is "System.ValueType" or "System.Enum") continue;
            var accessors = owner.Properties.Where(property => property.Name?.ToString().Contains('.') == true && property.Signature!.ParameterTypes.Count == 0)
                .SelectMany(property => property.Semantics).Select(semantics => semantics.Method).OfType<MethodDefinition>()
                .Where(method => method.IsPrivate && method.IsVirtual && method.IsFinal && !method.IsStatic
                    && method.Signature is { HasThis: true, GenericParameterCount: 0 } signature
                    && signature.ReturnType is not ByReferenceTypeSignature && signature.ReturnType is not PointerTypeSignature
                    && signature.ParameterTypes.All(type => type is not ByReferenceTypeSignature && type is not PointerTypeSignature)
                    && owner.MethodImplementations.Any(implementation => ReferenceEquals(implementation.Body, method))
                    && CSharpEquivalentBaseConstructors.ContextIndependent(method, declarations, new HashSet<MethodDefinition>())).ToArray();
            if (accessors.Length == 0) continue;
            foreach (var method in owner.Methods.ToArray())
            {
                if (method.IsStatic || !Generated(method.Name?.ToString()) || method.Signature is not { HasThis: true, GenericParameterCount: 0 }
                    || method.CilMethodBody is not { ExceptionHandlers.Count: 0, LocalVariables.Count: 0 } body) continue;
                var instructions = body.Instructions.Where(instruction => instruction.OpCode != CilOpCodes.Nop).ToArray();
                if (instructions.Length != method.Signature.ParameterTypes.Count + 3 || instructions[0].OpCode != CilOpCodes.Ldarg_0
                    || instructions[^1].OpCode != CilOpCodes.Ret || instructions[^2].OpCode != CilOpCodes.Call && instructions[^2].OpCode != CilOpCodes.Callvirt
                    || instructions[^2].Operand is not IMethodDescriptor called) continue;
                var targets = accessors.Where(target => SignatureComparer.Default.Equals(target, called)
                    && SignatureComparer.Default.Equals(method.Signature, target.Signature)).ToArray();
                if (targets is not [var target]) continue;
                var parameters = method.Parameters.Where(parameter => !ReferenceEquals(parameter, method.Parameters.ThisParameter)).ToArray();
                if (parameters.Where((parameter, index) => instructions[index + 1].OpCode != CilOpCodes.Ldarg
                    || !ReferenceEquals(instructions[index + 1].Operand, parameter)).Any()) continue;
                var virtualCall = instructions[^2].OpCode == CilOpCodes.Callvirt;
                if (!bridges.TryGetValue((target, virtualCall), out var bridge))
                {
                    var helper = storage.GetAllTypes().SingleOrDefault(type => type.FullName == HelperType);
                    if (helper == null)
                    {
                        helper = new TypeDefinition("Cpp2ILInjected", "NativeExplicitPropertyCalls", TypeAttributes.Public | TypeAttributes.Abstract
                            | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, storage.CorLibTypeFactory.Object.Type);
                        storage.TopLevelTypes.Add(helper);
                    }
                    var name = "Invoke_" + (virtualCall ? "Virtual_" : "Direct_") + CSharpExistingObjectConstructors.BridgeName(owner.DeclaringModule!.Assembly!.FullName + "\0" + owner.FullName, [target.FullName]);
                    var signature = MethodSignature.CreateStatic(storage.DefaultImporter.ImportTypeSignature(target.Signature!.ReturnType),
                        new[] { storage.CorLibTypeFactory.Object }.Concat(target.Signature.ParameterTypes.Select(storage.DefaultImporter.ImportTypeSignature)).ToArray());
                    bridge = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature); helper.Methods.Add(bridge);
                    bridge.CilMethodBody = new CilMethodBody(); bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                    bridge.CilMethodBody.Instructions.Add(CilOpCodes.Castclass, storage.DefaultImporter.ImportType(owner));
                    foreach (var parameter in bridge.Parameters.Skip(1)) bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, parameter);
                    bridge.CilMethodBody.Instructions.Add(virtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call, storage.DefaultImporter.ImportMethod(target));
                    bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                    FrameworkMethodAccessors.AllowAccess(storage, owner.DeclaringModule!.Assembly!.Name!);
                    bridges.Add((target, virtualCall), bridge);
                }
                instructions[^2].OpCode = CilOpCodes.Call; instructions[^2].Operand = module.DefaultImporter.ImportMethod(bridge);
                report.Add($"{module.Name}: {method.FullName}: preserved exact explicit property call in a reference DLL");
            }
        }
    }

    private static bool Generated(string? name)
    {
        var prefix = name?.StartsWith("Cpp2IL_InvokeMethod_", StringComparison.Ordinal) == true ? "Cpp2IL_InvokeMethod_"
            : name?.StartsWith("Cpp2IL_InvokeVirtualMethod_", StringComparison.Ordinal) == true ? "Cpp2IL_InvokeVirtualMethod_" : null;
        if (prefix == null) return false;
        var suffix = name!.Substring(prefix.Length);
        return suffix.Length >= 8 && suffix.Take(8).All(character => character is >= '0' and <= '9' or >= 'A' and <= 'F')
            && (suffix.Length == 8 || suffix[8] == '_' && suffix.Length > 9 && suffix.Skip(9).All(character => character is >= '0' and <= '9'));
    }
}
