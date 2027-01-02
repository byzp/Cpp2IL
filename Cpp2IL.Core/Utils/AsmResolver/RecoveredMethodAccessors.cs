using System;
using System.Linq;
using AssetRipper.CIL;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils.AsmResolver;

// Native calls can cross access boundaries after inlining. Forward the exact
// resolved method inside its owner without changing its original visibility,
// signature, dispatch, or byref arguments.
internal static class RecoveredMethodAccessors
{
    private const string DirectKey = "RecoveredDirectMethodAccessor";
    private const string VirtualKey = "RecoveredVirtualMethodAccessor";

    internal static void Prepare(ApplicationAnalysisContext app)
    {
        FrameworkMethodAccessors.Prepare(app);
        FrameworkFieldAccessors.Prepare(app);
        FrameworkMethodAccessors.PrepareCallerAccess(app);
        foreach (var method in app.AllTypes.SelectMany(type => type.Methods))
        {
            var original = method.GetExtraData<MethodDefinition>("AsmResolverMethod");
            if (original == null || original.IsPublic || original.Name is null || original.Name.ToString().StartsWith(".", StringComparison.Ordinal)) continue;
            _ = Create(method, original, false);
            if (!original.IsStatic) _ = Create(method, original, true);
        }
    }

    internal static IMethodDescriptor GetDescriptor(MethodAnalysisContext target, MethodDefinition caller, bool virtualCall,
        MethodAnalysisContext? context = null, Instruction? instruction = null)
    {
        if (NativeSingleRoundingRecovery.IsTarget(target)) return NativeSingleRoundingEmitter.GetPrepared(caller.DeclaringModule!);
        if (NativeDoubleRoundingRecovery.IsDoubleTarget(target)) return NativeSingleRoundingEmitter.GetPreparedDouble(caller.DeclaringModule!);
        if (NativeDoubleRoundingRecovery.IsIntegerTarget(target)) return NativeSingleRoundingEmitter.GetPreparedInteger(caller.DeclaringModule!);
        if (NativeSequenceEqualProof.TryProve(target)) return NativeSequenceEqualEmitter.GetPrepared(caller.DeclaringModule!);
        var declaration = target is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : target;
        var original = declaration.GetExtraData<MethodDefinition>("AsmResolverMethod");
        if (original == null || !RequiresAccessor(original, caller) || original.Name == ".ctor") return target.ToMethodDescriptor();
        if (context != null && instruction != null
            && (original.IsFamily || original.IsFamilyOrAssembly || original.IsFamilyAndAssembly && original.DeclaringModule?.Assembly == caller.DeclaringModule?.Assembly)
            && context.DeclaringType!.IsAssignableTo(target.DeclaringType!)
            && instruction.Operands.Count > (instruction.OpCode == OpCode.Call ? 2 : 1)
            && MetadataValueProof.Origin(instruction.Operands[instruction.OpCode == OpCode.Call ? 2 : 1],
                MetadataValueProof.Definitions(context.ControlFlowGraph!.Instructions)) is LocalVariable { IsThis: true })
            return target.ToMethodDescriptor();
        // C# can insert callvirt at an instance invocation. Preserve the native
        // timing of a null failure by requiring the receiver to be non-null
        // before adding an instance accessor for a direct reference-type call.
        var requiresReceiverProof = !original.IsStatic && !target.DeclaringType!.IsValueType && !virtualCall;
        var receiverProven = !requiresReceiverProof || context != null && instruction != null && ProveReceiver(context, instruction);
        if (receiverProven && context != null && instruction != null
            && CsRecoveryOutputFormat.IsFrameworkAssembly(original.DeclaringModule!.Assembly!.Name!)
            && ObjectAllocationRecovery.IsInitializedBefore(context, instruction, target.DeclaringType!)
            && NativePropertyFieldReads.HasAssemblyStorageType(target.DeclaringType!, caller.DeclaringModule!.Assembly!)
            && NativePublicMethodForwarders.Find(target) is { } forwarder)
            return forwarder.ToMethodDescriptor();
        // A reference-type constrained invocation consumes a managed address,
        // rather than the value accepted by an ordinary static bridge.
        var receiverIndex = instruction?.OpCode == OpCode.Call ? 2 : 1;
        var constrainedReceiver = virtualCall && !original.IsStatic && !target.DeclaringType!.IsValueType
            && instruction != null && instruction.Operands.Count > receiverIndex
            && instruction.Operands[receiverIndex] is AddressOf or LocalVariable { Type: ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext or { IsValueType: true } };
        if (!constrainedReceiver && FrameworkMethodAccessors.GetDescriptor(target, virtualCall) is { } frameworkAccessor)
            return frameworkAccessor;
        if (!receiverProven)
            throw new DecompilerException($"Cannot prove non-null receiver timing for inaccessible method {target.FullName}");
        var accessor = declaration.GetExtraData<MethodDefinition>(virtualCall ? VirtualKey : DirectKey);
        if (accessor == null || accessor.DeclaringType != original.DeclaringType
            || accessor.IsAssembly && accessor.DeclaringModule?.Assembly != caller.DeclaringModule?.Assembly
            || !NativePropertyFieldReads.HasAccessibleStorageType(target.DeclaringType!, caller))
            throw new DecompilerException($"Cannot recover inaccessible method {target.FullName} with a prepared owner-side accessor");
        if (target is not ConcreteGenericMethodAnalysisContext closed) return accessor;
        var reference = new MemberReference(closed.TypeGenericParameters.Count == 0 ? accessor.DeclaringType
            : closed.DeclaringType!.ToTypeSignature().ToTypeDefOrRef(), accessor.Name, accessor.Signature);
        return closed.MethodGenericParameters.Count == 0 ? reference
            : reference.MakeGenericInstanceMethod(closed.MethodGenericParameters.Select(type => type.ToTypeSignature()));
    }

    private static bool RequiresAccessor(MethodDefinition method, MethodDefinition caller)
    {
        if (method.IsPublic || (method.IsAssembly || method.IsFamilyOrAssembly) && method.DeclaringModule?.Assembly == caller.DeclaringModule?.Assembly) return false;
        for (var current = caller.DeclaringType; current != null; current = current.DeclaringType)
            if (ReferenceEquals(current, method.DeclaringType)) return false;
        return true;
    }

    private static bool ProveReceiver(MethodAnalysisContext context, Instruction call)
    {
        var receiverIndex = call.OpCode == OpCode.Call ? 2 : 1;
        if (call.Operands.Count <= receiverIndex || call.Operands[receiverIndex] is not LocalVariable receiver) return false;
        return NonNullReceiverProof.Prove(context, call, receiver);
    }

    private static MethodDefinition? Create(MethodAnalysisContext context, MethodDefinition original, bool virtualCall)
    {
        var owner = original.DeclaringType!;
        var key = virtualCall ? VirtualKey : DirectKey;
        if (context.GetExtraData<MethodDefinition>(key) is { } existing && existing.DeclaringType == owner) return existing;
        if (!virtualCall && (original.IsAbstract || original.IsVirtual && !original.IsFinal && !owner.IsSealed)
            || owner.IsInterface || CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringModule!.Assembly!.Name!)) return null;
        var signatureTypes = context.Parameters.Select(parameter => parameter.ParameterType).Append(context.ReturnType)
            .Concat(context.GenericParameters.SelectMany(parameter => parameter.ConstraintTypes)).ToArray();
        var publicSignature = signatureTypes.All(NativePropertyFieldReads.HasPublicStorageType);
        // An internal signature can be forwarded within its assembly without
        // exposing the state type or making the original method public.
        if (!publicSignature && !signatureTypes.All(type => NativePropertyFieldReads.HasAssemblyStorageType(type, owner.DeclaringModule!.Assembly!))) return null;
        var name = "Cpp2IL_" + (virtualCall ? "InvokeVirtual" : "Invoke") + "Method_" + context.Token.ToString("X8");
        var suffix = 0;
        while (owner.Methods.Any(method => method.Name == name + (suffix == 0 ? "" : "_" + suffix))) suffix++;
        var accessor = new MethodDefinition(name + (suffix == 0 ? "" : "_" + suffix),
            (publicSignature ? MethodAttributes.Public : MethodAttributes.Assembly) | (original.IsStatic ? MethodAttributes.Static : 0), original.Signature);
        foreach (var parameter in original.ParameterDefinitions)
            accessor.ParameterDefinitions.Add(new ParameterDefinition(parameter.Sequence, parameter.Name,
                parameter.Attributes & ~(ParameterAttributes.HasDefault | ParameterAttributes.Optional)));
        foreach (var parameter in original.GenericParameters)
        {
            var copy = new GenericParameter(parameter.Name, parameter.Attributes);
            foreach (var constraint in parameter.Constraints) copy.Constraints.Add(new GenericParameterConstraint(constraint.Constraint));
            accessor.GenericParameters.Add(copy);
        }
        owner.Methods.Add(accessor);
        accessor.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = true };
        var il = accessor.CilMethodBody.Instructions;
        if (accessor.Signature!.HasThis) il.Add(CilOpCodes.Ldarg_0);
        foreach (var parameter in accessor.Parameters.Where(parameter => !ReferenceEquals(parameter, accessor.Parameters.ThisParameter)))
            il.Add(CilOpCodes.Ldarg, parameter);
        IMethodDefOrRef destination = original;
        ITypeDefOrRef receiverType = owner;
        if (owner.GenericParameters.Count != 0)
        {
            receiverType = new GenericInstanceTypeSignature(owner, context.DeclaringType!.IsValueType,
                owner.GenericParameters.Select((_, index) => new GenericParameterSignature(GenericParameterType.Type, index))).ToTypeDefOrRef();
            destination = new MemberReference(receiverType, original.Name, original.Signature);
        }
        // A callvirt to an explicit implementation is not a named C# member
        // invocation. Use its exact interface declaration only when a sealed
        // owner and the MethodImpl row prove that dispatch selects this body.
        // An unsealed owner can reimplement the interface in a derived type.
        // For structs, keep the exact body token. Representing it as an
        // interface cast in C# would box a copy of the mutable receiver.
        var interfaceDeclaration = !context.DeclaringType!.IsValueType && !original.IsStatic && original.IsVirtual && original.IsFinal && owner.IsSealed
            ? context.Overrides.FirstOrDefault(declaration => declaration.DeclaringType?.IsInterface == true
                && owner.MethodImplementations.Any(implementation => ReferenceEquals(implementation.Body, original)
                    && SignatureComparer.Default.Equals(implementation.Declaration, declaration.ToMethodDescriptor())))
            : null;
        if (interfaceDeclaration != null)
            destination = (IMethodDefOrRef)interfaceDeclaration.ToMethodDescriptor();
        IMethodDescriptor call = accessor.GenericParameters.Count == 0 ? destination
            : destination.MakeGenericInstanceMethod(accessor.GenericParameters.Select((_, index) => new GenericParameterSignature(GenericParameterType.Method, index)));
        // A value-type this is a managed reference. Constrain callvirt to its
        // actual (possibly open generic) owner instead of treating it as an object.
        if ((virtualCall || interfaceDeclaration != null) && context.DeclaringType!.IsValueType)
            il.Add(CilOpCodes.Constrained, receiverType);
        il.Add(virtualCall || interfaceDeclaration != null ? CilOpCodes.Callvirt : CilOpCodes.Call, call);
        il.Add(CilOpCodes.Ret);
        context.PutExtraData(key, accessor);
        return accessor;
    }
}
