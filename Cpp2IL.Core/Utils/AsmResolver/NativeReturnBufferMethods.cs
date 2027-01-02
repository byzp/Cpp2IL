using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Analysis;
using AssetRipper.CIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils.AsmResolver;

// Keep the native return address and writes through it in a separate managed
// entry point. The original method signature remains the value-returning API.
internal static class NativeReturnBufferMethods
{
    private const string Key = "NativeReturnBufferMethod";

    internal static bool UsesBuffer(MethodAnalysisContext method) => method.AppContext.Binary.PointerSizeBytes == 8
        && method.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(method) == true;

    internal static MethodDefinition GetDefinition(MethodAnalysisContext method)
    {
        if (method.GetExtraData<MethodDefinition>(Key) is { } existing) return existing;
        if (method.GetExtraData<string>("NativeReturnBufferUnavailable") is { } reason) throw new DecompilerException(reason);
        if (!UsesBuffer(method)) throw new DecompilerException("Method has no known native return buffer");
        var original = method.GetExtraData<MethodDefinition>("AsmResolverMethod")
            ?? throw new DecompilerException("Native return-buffer method has no emitted declaration");
        var signature = original.Signature!;
        var bufferType = signature.ReturnType.MakeByReferenceType();
        var parameters = new[] { bufferType }.Concat(signature.ParameterTypes).ToArray();
        var nativeSignature = signature.HasThis
            ? MethodSignature.CreateInstance(bufferType, signature.GenericParameterCount, parameters)
            : MethodSignature.CreateStatic(bufferType, signature.GenericParameterCount, parameters);
        var attributes = (original.Attributes & ~(MethodAttributes.MemberAccessMask | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName))
            | MethodAttributes.Public;
        var definition = new MethodDefinition(Name(original), attributes, nativeSignature);
        definition.ParameterDefinitions.Add(new ParameterDefinition(1, "__returnBuffer", 0));
        foreach (var parameter in original.ParameterDefinitions.Where(parameter => parameter.Sequence != 0))
            definition.ParameterDefinitions.Add(new ParameterDefinition(checked((ushort)(parameter.Sequence + 1)), parameter.Name,
                parameter.Attributes & ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional)));
        foreach (var parameter in original.GenericParameters)
        {
            var copy = new GenericParameter(parameter.Name, parameter.Attributes);
            foreach (var constraint in parameter.Constraints) copy.Constraints.Add(new GenericParameterConstraint(constraint.Constraint));
            definition.GenericParameters.Add(copy);
        }
        original.DeclaringType!.Methods.Add(definition);
        method.PutExtraData(Key, definition);
        return definition;
    }

    internal static IMethodDescriptor GetDescriptor(MethodAnalysisContext method)
    {
        if (method is not ConcreteGenericMethodAnalysisContext concrete) return SelfDescriptor(GetDefinition(method));
        var definition = GetDefinition(concrete.BaseMethodContext);
        var reference = new MemberReference(concrete.TypeGenericParameters.Count == 0 ? definition.DeclaringType
            : concrete.DeclaringType!.ToTypeSignature().ToTypeDefOrRef(), definition.Name, definition.Signature);
        return concrete.MethodGenericParameters.Count == 0 ? reference
            : reference.MakeGenericInstanceMethod(concrete.MethodGenericParameters.Select(type => type.ToTypeSignature()));
    }

    private static IMethodDefOrRef SelfDescriptor(MethodDefinition definition)
    {
        var owner = definition.DeclaringType!;
        if (owner.GenericParameters.Count == 0) return definition;
        // A call within a generic owner still needs that owner's type arguments.
        // A bare MethodDef makes the decompiler target the unbound definition.
        var receiver = new GenericInstanceTypeSignature(owner, owner.IsValueType,
            owner.GenericParameters.Select((_, index) => new GenericParameterSignature(GenericParameterType.Type, index)));
        return new MemberReference(receiver.ToTypeDefOrRef(), definition.Name, definition.Signature);
    }

    internal static void Prepare(ApplicationAnalysisContext app, Func<MethodDefinition, bool> shouldRecover)
    {
        var methods = app.Assemblies.SelectMany(assembly => assembly.Types).SelectMany(type => type.Methods).Where(UsesBuffer).ToArray();
        foreach (var method in methods)
        {
            if (method.GetExtraData<MethodDefinition>("AsmResolverMethod") is not { } original) continue;
            if (!shouldRecover(original) || !original.IsAbstract && !original.IsManagedMethodWithBody())
                method.PutExtraData("NativeReturnBufferUnavailable", "Native return-buffer target has no recovered managed implementation");
            else _ = GetDefinition(method);
        }
        foreach (var method in methods)
        {
            if (method.GetExtraData<MethodDefinition>(Key) is not { } native) continue;
            foreach (var declaration in method.Overrides)
            {
                var baseMethod = declaration is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : declaration;
                if (baseMethod.GetExtraData<MethodDefinition>(Key) == null) continue;
                native.DeclaringType!.MethodImplementations.Add(new MethodImplementation((IMethodDefOrRef)GetDescriptor(declaration), native));
            }
        }
    }

    internal static void Generate(MethodAnalysisContext method, MethodDefinition original)
    {
        if (method.GetExtraData<MethodDefinition>("AsmResolverMethod") == null) method.PutExtraData("AsmResolverMethod", original);
        var native = GetDefinition(method);
        var register = method.AppContext.InstructionSet.CallingConventionResolver!.HiddenReturnBufferRegister(method)!.Value;
        var buffer = method.Locals.FirstOrDefault(local => local.Register.Number == register.Number && local.Register.Version == -1)
            ?? throw new DecompilerException("Cannot bind the native return-buffer input");
        var valueType = method.ReturnType;
        var referenceType = new ByRefTypeAnalysisContext(valueType);
        var aliases = new HashSet<LocalVariable> { buffer };
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var instruction in method.ControlFlowGraph!.Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] }
                    && aliases.Contains(source) && destination.Type?.FullName == valueType.FullName)
                    changed |= aliases.Add(destination);
        }
        var snapshot = method.Locals.ToDictionary(local => local, local => (local.Type, local.ParameterIndex));
        var oldReturnType = method.OverrideReturnType;
        try
        {
            foreach (var local in method.Locals)
            {
                if (local.ParameterIndex is { } index) local.ParameterIndex = index + 1;
                if (aliases.Contains(local)) local.Type = referenceType;
            }
            buffer.ParameterIndex = 0;
            method.OverrideReturnType = referenceType;
            try { IlGenerator.GenerateIlDirect(method, native); }
            catch
            {
                // Generation can fail before branch labels are bound. Keep the
                // original failure status; never serialize that partial body.
                native.CilMethodBody = null;
                throw;
            }
        }
        finally
        {
            method.OverrideReturnType = oldReturnType;
            foreach (var pair in snapshot)
            {
                pair.Key.Type = pair.Value.Type;
                pair.Key.ParameterIndex = pair.Value.ParameterIndex;
            }
        }
        if (!NativeReturnBufferInitialization.HasCompleteValueOutput(method))
        {
            var issues = method.GetExtraData<string[]>("IlGenerationIssues") ?? [];
            method.PutExtraData("IlGenerationIssues", issues.Append("Native value-returning API has unproven buffer initialization; native callers retain the original buffer seed").Distinct().ToArray());
        }
        var body = new CilMethodBody { InitializeLocals = true, ComputeMaxStackOnBuild = true };
        original.CilMethodBody = body;
        var value = new CilLocalVariable(original.Signature!.ReturnType); body.LocalVariables.Add(value);
        var il = body.Instructions;
        if (original.Signature.HasThis) il.Add(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Ldloca, value);
        foreach (var parameter in original.Parameters.Where(parameter => !ReferenceEquals(parameter, original.Parameters.ThisParameter))) il.Add(CilOpCodes.Ldarg, parameter);
        IMethodDescriptor target = SelfDescriptor(native);
        if (method.GenericParameters.Count != 0) target = ((IMethodDefOrRef)target).MakeGenericInstanceMethod(method.GenericParameters.Select(parameter => parameter.ToTypeSignature()));
        var explicitDeclaration = method.Overrides.FirstOrDefault(declaration => declaration.Name != method.Name
            && (declaration is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : declaration).GetExtraData<MethodDefinition>(Key) != null);
        if (explicitDeclaration != null)
        {
            target = GetDescriptor(explicitDeclaration);
            if (method.GenericParameters.Count != 0 && target is not MethodSpecification)
                target = ((IMethodDefOrRef)target).MakeGenericInstanceMethod(method.GenericParameters.Select(parameter => parameter.ToTypeSignature()));
        }
        il.Add(explicitDeclaration != null ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
        il.Add(CilOpCodes.Ldobj, original.Signature.ReturnType.ToTypeDefOrRef());
        il.Add(CilOpCodes.Ret);
    }

    private static string Name(MethodDefinition method)
    {
        var hash = 2166136261u;
        foreach (var character in method.Signature!.ReturnType.FullName) hash = unchecked((hash ^ character) * 16777619);
        var name = method.Name!.ToString();
        var separator = name.LastIndexOf('.');
        var explicitName = separator >= 0 && method.DeclaringType!.MethodImplementations.Any(implementation => ReferenceEquals(implementation.Body, method));
        return (explicitName ? name.Substring(0, separator + 1) : "")
            + "__Cpp2ILNative_" + (explicitName ? name.Substring(separator + 1) : name.Replace('.', '_')) + "_" + hash.ToString("X8");
    }
}
