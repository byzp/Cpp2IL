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

// C# cannot name Finalize in a generated owner-side access helper. Keep the
// exact call/callvirt in the reference DLL; leave actual finalizers intact.
internal static class CSharpFinalizerCalls
{
    internal const string HelperType = "Cpp2ILInjected.NativeFinalizerCalls";

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, List<string> report)
    {
        var bridges = new Dictionary<(MethodDefinition Target, bool Virtual), MethodDefinition>();
        foreach (var module in modules.Where(module => !ReferenceEquals(module, storage)
                     && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var owner in module.GetAllTypes())
        foreach (var method in owner.Methods.ToArray())
        {
            if (method.IsStatic || !AccessorName(method.Name?.ToString())
                || method.Signature is not { HasThis: true, GenericParameterCount: 0, ParameterTypes.Count: 0 } signature
                || signature.ReturnType.ElementType != ElementType.Void || signature.CallingConvention != CallingConventionAttributes.Default
                || method.CilMethodBody is not { ExceptionHandlers.Count: 0, LocalVariables.Count: 0 } body) continue;
            var instructions = body.Instructions.Where(instruction => instruction.OpCode != CilOpCodes.Nop).ToArray();
            if (instructions is not [{ OpCode: var load }, var call, { OpCode: var end }]
                || load != CilOpCodes.Ldarg_0 || end != CilOpCodes.Ret
                || call.OpCode != CilOpCodes.Call && call.OpCode != CilOpCodes.Callvirt
                || call.Operand is not IMethodDefOrRef { Name: var name, Signature: { } called } target || name != "Finalize"
                || called is not { HasThis: true, GenericParameterCount: 0, ParameterTypes.Count: 0 }
                || called.ReturnType.ElementType != ElementType.Void || called.CallingConvention != CallingConventionAttributes.Default) continue;
            var generic = (target.DeclaringType as TypeSpecification)?.Signature as GenericInstanceTypeSignature;
            if (!SignatureComparer.Default.Equals(generic?.GenericType ?? target.DeclaringType, owner)) continue;
            var matches = owner.Methods.Where(candidate => candidate.Name == "Finalize" && !candidate.IsStatic && !candidate.IsAbstract
                && SignatureComparer.Default.Equals(candidate.Signature, called)).ToArray();
            if (matches is not [var finalizer]) continue;
            var arguments = generic?.TypeArguments.ToArray()
                ?? owner.GenericParameters.Select((_, index) => (TypeSignature)new GenericParameterSignature(GenericParameterType.Type, index)).ToArray();
            if (arguments.Length != owner.GenericParameters.Count) continue;
            var virtualCall = call.OpCode == CilOpCodes.Callvirt;
            // A generic instance direct call obtains its type context from this
            // after entering the callee. A static bridge can fail earlier on
            // null, skipping a callee's finally, even through a managed entry.
            if (!virtualCall && arguments.Length != 0) continue;
            if (!bridges.TryGetValue((finalizer, virtualCall), out var bridge))
            {
                bridge = Create(finalizer, virtualCall, storage);
                bridges.Add((finalizer, virtualCall), bridge);
                report.Add($"{storage.Name}: {finalizer.FullName}: preserved {(virtualCall ? "virtual" : "direct")} finalizer access call in a reference DLL");
            }
            call.OpCode = CilOpCodes.Call;
            call.Operand = module.DefaultImporter.ImportMethod(arguments.Length == 0 ? bridge : bridge.MakeGenericInstanceMethod(arguments));
        }
    }

    private static MethodDefinition Create(MethodDefinition target, bool virtualCall, ModuleDefinition storage)
    {
        var helper = storage.GetAllTypes().SingleOrDefault(type => type.FullName == HelperType);
        if (helper == null)
        {
            helper = new TypeDefinition("Cpp2ILInjected", "NativeFinalizerCalls",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, storage.CorLibTypeFactory.Object.Type);
            storage.TopLevelTypes.Add(helper);
        }
        var owner = target.DeclaringType!;
        var parameters = owner.GenericParameters.Select((_, index) => (TypeSignature)new GenericParameterSignature(GenericParameterType.Method, index)).ToArray();
        var receiver = parameters.Length == 0 ? storage.DefaultImporter.ImportType(owner)
            : new GenericInstanceTypeSignature(storage.DefaultImporter.ImportType(owner), false, parameters).ToTypeDefOrRef();
        var signature = MethodSignature.CreateStatic(storage.CorLibTypeFactory.Void, parameters.Length, [storage.CorLibTypeFactory.Object]);
        var name = (virtualCall ? "Virtual_" : "Direct_") + CSharpExistingObjectConstructors.BridgeName(
            owner.DeclaringModule!.Assembly!.FullName + "\0" + owner.FullName, [target.FullName]);
        if (helper.Methods.SingleOrDefault(method => method.Name == name) is { } existing)
        {
            if (!SignatureComparer.Default.Equals(existing.Signature, signature)) throw new InvalidOperationException("Finalizer bridge signature collision.");
            return existing;
        }
        var bridge = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature);
        helper.Methods.Add(bridge);
        var context = parameters.Length == 0 ? default : new GenericContext((GenericInstanceTypeSignature)((TypeSpecification)receiver).Signature!, null);
        foreach (var parameter in owner.GenericParameters)
        {
            var copy = new GenericParameter(parameter.Name, parameter.Attributes & ~GenericParameterAttributes.VarianceMask);
            foreach (var constraint in parameter.Constraints)
                if (constraint.Constraint is { } type)
                    copy.Constraints.Add(new GenericParameterConstraint(storage.DefaultImporter.ImportTypeSignature(
                        type.ToTypeSignature(false).InstantiateGenericTypes(context)).ToTypeDefOrRef()));
            bridge.GenericParameters.Add(copy);
        }
        bridge.ParameterDefinitions.Add(new ParameterDefinition(1, "receiver", 0));
        bridge.CilMethodBody = new CilMethodBody();
        bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        bridge.CilMethodBody.Instructions.Add(CilOpCodes.Castclass, receiver);
        bridge.CilMethodBody.Instructions.Add(virtualCall ? CilOpCodes.Callvirt : CilOpCodes.Call,
            new MemberReference(receiver, target.Name, storage.DefaultImporter.ImportMethodSignature(target.Signature!)));
        bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        // The original helper belongs to this owner and already has access.
        // Its reference bridge needs that same permission to make the exact call.
        FrameworkMethodAccessors.AllowAccess(storage, owner.DeclaringModule!.Assembly!.Name!);
        return bridge;
    }

    private static bool AccessorName(string? name)
    {
        if (name == null) return false;
        var prefix = name.StartsWith("Cpp2IL_InvokeMethod_", StringComparison.Ordinal) ? "Cpp2IL_InvokeMethod_"
            : name.StartsWith("Cpp2IL_InvokeVirtualMethod_", StringComparison.Ordinal) ? "Cpp2IL_InvokeVirtualMethod_" : null;
        if (prefix == null) return false;
        var token = name.Substring(prefix.Length);
        return token.Length >= 8 && token.Take(8).All(character => character is >= '0' and <= '9' or >= 'A' and <= 'F')
            && (token.Length == 8 || token[8] == '_' && token.Length > 9 && token.Skip(9).All(character => character is >= '0' and <= '9'));
    }
}
