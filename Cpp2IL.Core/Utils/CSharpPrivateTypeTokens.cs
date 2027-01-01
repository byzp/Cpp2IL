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

// C# cannot name another owner's private nested type. An exact ldtoken may
// return its public RuntimeTypeHandle without constructing or exposing it.
internal static class CSharpPrivateTypeTokens
{
    internal const string HelperType = "Cpp2ILInjected.NativePrivateTypeTokens";

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, List<string> report)
    {
        var types = modules.SelectMany(module => module.GetAllTypes()).ToLookup(type => type.FullName, StringComparer.Ordinal);
        var handles = new Dictionary<TypeDefinition, MethodDefinition>();
        foreach (var module in modules.Where(module => module != storage && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody is not { } body) continue;
            foreach (var instruction in body.Instructions)
            {
                if (instruction.OpCode != CilOpCodes.Ldtoken || instruction.Operand is not ITypeDefOrRef token || token is TypeSpecification) continue;
                var matches = types[token.FullName].Where(type => SignatureComparer.Default.Equals(token, type)).ToArray();
                if (matches is not [var target] || !Inaccessible(target, method.DeclaringType!)) continue;
                if (!handles.TryGetValue(target, out var handle))
                {
                    var helper = storage.GetAllTypes().SingleOrDefault(type => type.FullName == HelperType);
                    if (helper == null)
                    {
                        helper = new TypeDefinition("Cpp2ILInjected", "NativePrivateTypeTokens", TypeAttributes.Public | TypeAttributes.Abstract
                            | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, storage.CorLibTypeFactory.Object.Type);
                        storage.TopLevelTypes.Add(helper);
                    }
                    var runtimeHandle = new TypeReference(storage.CorLibTypeFactory.CorLibScope, "System", "RuntimeTypeHandle").ToTypeSignature(true);
                    var name = "Get_" + CSharpExistingObjectConstructors.BridgeName(target.DeclaringModule!.Assembly!.FullName, [target.FullName]);
                    handle = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(runtimeHandle));
                    helper.Methods.Add(handle); handle.CilMethodBody = new CilMethodBody();
                    handle.CilMethodBody.Instructions.Add(CilOpCodes.Ldtoken, storage.DefaultImporter.ImportType(target));
                    handle.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                    FrameworkMethodAccessors.AllowAccess(storage, target.DeclaringModule!.Assembly!.Name!);
                    handles.Add(target, handle);
                }
                instruction.OpCode = CilOpCodes.Call; instruction.Operand = module.DefaultImporter.ImportMethod(handle);
                report.Add($"{module.Name}: {method.FullName}: preserved exact private type token {target.FullName} in a reference DLL");
            }
        }
    }

    private static bool Inaccessible(TypeDefinition type, TypeDefinition caller)
    {
        for (var current = type; current != null; current = current.DeclaringType)
            if (current.GenericParameters.Count != 0) return false;
        for (var current = type; current != null; current = current.DeclaringType)
        {
            if (current.IsNestedPrivate && !Within(caller, current.DeclaringType!)) return true;
        }
        return false;

        static bool Within(TypeDefinition caller, TypeDefinition owner)
        {
            for (var current = caller; current != null; current = current.DeclaringType)
                if (ReferenceEquals(current, owner)) return true;
            return false;
        }
    }
}
