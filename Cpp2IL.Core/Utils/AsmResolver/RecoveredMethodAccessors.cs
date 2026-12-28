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
using Cpp2IL.Core.Graphs;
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
        if (!original.IsStatic && !target.DeclaringType!.IsValueType && !virtualCall
            && (context == null || instruction == null || !ProveReceiver(context, instruction)))
            throw new DecompilerException($"Cannot prove non-null receiver timing for inaccessible method {target.FullName}");
        var accessor = declaration.GetExtraData<MethodDefinition>(virtualCall ? VirtualKey : DirectKey);
        if (accessor == null || accessor.DeclaringType != original.DeclaringType)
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
        for (var owner = method.DeclaringType; owner != null; owner = owner.DeclaringType)
            if (ReferenceEquals(current, owner)) return false;
        return true;
    }

    private static bool ProveReceiver(MethodAnalysisContext context, Instruction call)
    {
        var receiverIndex = call.OpCode == OpCode.Call ? 2 : 1;
        if (call.Operands.Count <= receiverIndex || call.Operands[receiverIndex] is not LocalVariable receiver) return false;
        var graph = context.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(graph.Instructions);
        var canonical = MetadataValueProof.Origin(receiver, definitions) as LocalVariable ?? receiver;
        var values = new[] { receiver, canonical };
        if (values.Any(local => graph.Instructions.Count(instruction => ReferenceEquals(instruction.Destination, local))
                > (local.ParameterIndex != null || local.IsThis ? 0 : 1))
            || graph.Instructions.Any(instruction => instruction.Operands.Any(operand => operand is AddressOf { Target: LocalVariable local } && values.Contains(local)))) return false;
        var block = graph.FindBlockByInstruction(call)!;
        if (CastClassRecovery.IsDominatedByNonNullCheck(graph, definitions, receiver, block)) return true;
        var dominators = new DominatorInfo(graph);
        foreach (var predecessor in graph.Blocks.Where(candidate => dominators.Dominates(candidate, block)))
        foreach (var previous in predecessor.Instructions.TakeWhile(instruction => !ReferenceEquals(instruction, call)))
        {
            if (previous.OpCode == OpCode.NullCheck && previous.Operands.Count != 0 && Same(previous.Operands[0])) return true;
            if (previous.OpCode == OpCode.Move && previous.Operands.Count == 2
                && previous.Operands[1] is FieldReference { Field.IsStatic: false } field && Same(field.Local)) return true;
        }
        return false;

        bool Same(IOperand operand) => ReferenceEquals(MetadataValueProof.Origin(operand, definitions), canonical);
    }

    private static MethodDefinition? Create(MethodAnalysisContext context, MethodDefinition original, bool virtualCall)
    {
        var owner = original.DeclaringType!;
        var key = virtualCall ? VirtualKey : DirectKey;
        if (context.GetExtraData<MethodDefinition>(key) is { } existing && existing.DeclaringType == owner) return existing;
        if (!virtualCall && (original.IsAbstract || original.IsVirtual && !original.IsFinal && !owner.IsSealed)
            || owner.IsInterface || CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringModule!.Assembly!.Name!)
            || !NativePropertyFieldReads.HasPublicStorageType(context.ReturnType)
            || context.Parameters.Any(parameter => !NativePropertyFieldReads.HasPublicStorageType(parameter.ParameterType))
            || context.GenericParameters.SelectMany(parameter => parameter.ConstraintTypes).Any(type => !NativePropertyFieldReads.HasPublicStorageType(type))) return null;
        var name = "Cpp2IL_" + (virtualCall ? "InvokeVirtual" : "Invoke") + "Method_" + context.Token.ToString("X8");
        var suffix = 0;
        while (owner.Methods.Any(method => method.Name == name + (suffix == 0 ? "" : "_" + suffix))) suffix++;
        var accessor = new MethodDefinition(name + (suffix == 0 ? "" : "_" + suffix),
            MethodAttributes.Public | (original.IsStatic ? MethodAttributes.Static : 0), original.Signature);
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
        if (owner.GenericParameters.Count != 0)
            destination = new MemberReference(new GenericInstanceTypeSignature(owner, context.DeclaringType!.IsValueType,
                owner.GenericParameters.Select((_, index) => new GenericParameterSignature(GenericParameterType.Type, index))).ToTypeDefOrRef(), original.Name, original.Signature);
        // A callvirt to an explicit implementation is not a named C# member
        // invocation. Use its exact interface declaration only when a sealed
        // owner and the MethodImpl row prove that dispatch selects this body.
        // An unsealed owner can reimplement the interface in a derived type.
        var interfaceDeclaration = !original.IsStatic && original.IsVirtual && original.IsFinal && owner.IsSealed
            ? context.Overrides.FirstOrDefault(declaration => declaration.DeclaringType?.IsInterface == true
                && owner.MethodImplementations.Any(implementation => ReferenceEquals(implementation.Body, original)
                    && SignatureComparer.Default.Equals(implementation.Declaration, declaration.ToMethodDescriptor())))
            : null;
        if (interfaceDeclaration != null)
            destination = (IMethodDefOrRef)interfaceDeclaration.ToMethodDescriptor();
        IMethodDescriptor call = accessor.GenericParameters.Count == 0 ? destination
            : destination.MakeGenericInstanceMethod(accessor.GenericParameters.Select((_, index) => new GenericParameterSignature(GenericParameterType.Method, index)));
        il.Add(virtualCall || interfaceDeclaration != null ? CilOpCodes.Callvirt : CilOpCodes.Call, call);
        il.Add(CilOpCodes.Ret);
        context.PutExtraData(key, accessor);
        return accessor;
    }
}
