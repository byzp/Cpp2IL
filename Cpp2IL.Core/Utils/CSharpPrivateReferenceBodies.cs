using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Collections;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Utils;

// Represent inaccessible reference locals as object. Exact reference-image
// operations retain their original casts, fields and method body targets.
internal static class CSharpPrivateReferenceBodies
{
    internal const string HelperType = "Cpp2ILInjected.NativePrivateReferenceOperations";

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, List<string> report)
    {
        var declarations = modules.SelectMany(module => module.GetAllTypes()).ToLookup(type => type.FullName, StringComparer.Ordinal);
        var bridges = new Dictionary<string, MethodDefinition>(StringComparer.Ordinal);
        foreach (var module in modules.Where(module => module != storage && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody is not { ExceptionHandlers.Count: 0 } body || method.Signature == null || method.Name == ".ctor"
                || method.Signature.GenericParameterCount != 0 || method.DeclaringType!.GenericParameters.Count != 0) continue;
            var hidden = body.LocalVariables.SelectMany(local => Types(local.VariableType))
                .Concat(body.Instructions.SelectMany(instruction => instruction.Operand switch
                {
                    // Unrelated static fields must keep compiler delegate-cache patterns intact.
                    IFieldDescriptor field => (instruction.OpCode.Code is CilCode.Ldfld or CilCode.Stfld or CilCode.Ldflda
                        ? Types(field.DeclaringType) : []).Concat(Types(field.Signature?.FieldType)),
                    MethodSpecification specification => Types(specification.Method?.DeclaringType)
                        .Concat(Types(specification.Method?.Signature?.ReturnType))
                        .Concat(specification.Method?.Signature?.ParameterTypes.SelectMany(Types) ?? [])
                        .Concat(specification.Signature?.TypeArguments.SelectMany(Types) ?? []),
                    IMethodDescriptor called => Types(called.DeclaringType).Concat(Types(called.Signature?.ReturnType))
                        .Concat(called.Signature?.ParameterTypes.SelectMany(Types) ?? []),
                    ITypeDescriptor type => Types(type),
                    _ => [],
                })).Select(Resolve)
                .OfType<TypeDefinition>().Where(type => Private(type, method.DeclaringType)).Distinct().ToArray();
            if (hidden.Length == 0 || hidden.Any(type => Parents(type).Any(parent => parent.GenericParameters.Count != 0)
                || type.BaseType?.FullName is "System.ValueType" or "System.Enum")) continue;
            bool Erased(TypeSignature type) => hidden.Any(target => SignatureComparer.Default.Equals(type, target));
            bool Mention(TypeSignature type) => hidden.Any(target => type.FullName.Contains(target.FullName));
            bool Supported(TypeSignature type) => !Mention(type) || Erased(type);
            bool Closed(TypeSignature type) => !Mention(type) && type.ElementType is not (ElementType.Var or ElementType.MVar or ElementType.ByRef or ElementType.Ptr)
                && (type is not GenericInstanceTypeSignature generic || generic.TypeArguments.All(Closed))
                && (Resolve(type) is not { } definition || !Private(definition, method.DeclaringType));
            TypeSignature LocalType(TypeSignature type) => Erased(type) ? module.CorLibTypeFactory.Object : type;
            TypeSignature Import(TypeSignature type) => storage.DefaultImporter.ImportTypeSignature(LocalType(type));
            if (method.Signature.ParameterTypes.Append(method.Signature.ReturnType).Any(Mention)
                || body.LocalVariables.Any(local => !Supported(local.VariableType))) continue;
            var instructions = body.Instructions.ToArray();
            var plans = new Dictionary<CilInstruction, (CilOpCode Opcode, object? Operand, IMethodDescriptor? Spill, TypeSignature? Cast)>();
            var invalid = false;
            CilInstruction? rejected = null;
            foreach (var instruction in instructions)
            {
                rejected = instruction;
                var opcode = instruction.OpCode;
                if (opcode.Code is CilCode.Calli or CilCode.Jmp or CilCode.Ldvirtftn or CilCode.Tailcall or CilCode.Constrained
                    or CilCode.Volatile or CilCode.Unaligned or CilCode.Readonly or CilCode.Starg or CilCode.Starg_S) { invalid = true; break; }
                if (opcode == CilOpCodes.Ldftn && (instruction.Operand is not IMethodDescriptor function
                    || hidden.Any(target => SignatureComparer.Default.Equals(function.DeclaringType, target))
                    || function.Signature == null || function.Signature.ParameterTypes.Append(function.Signature.ReturnType).Any(Mention))) { invalid = true; break; }
                if (instruction.Operand is ITypeDescriptor type && hidden.Any(target => SignatureComparer.Default.Equals(type, target)))
                {
                    if (opcode != CilOpCodes.Castclass && opcode != CilOpCodes.Isinst) { invalid = true; break; }
                    var originalType = storage.DefaultImporter.ImportType((ITypeDefOrRef)type);
                    var bridge = Bridge("type\0" + opcode.Code + "\0" + Scope(type), storage.CorLibTypeFactory.Object, [storage.CorLibTypeFactory.Object], (il, parameters) =>
                    {
                        il.Add(CilOpCodes.Ldarg_0); il.Add(opcode, originalType); il.Add(CilOpCodes.Ret);
                    }, Resolve(type)!);
                    plans.Add(instruction, (CilOpCodes.Call, module.DefaultImporter.ImportMethod(bridge), null, null));
                }
                else if (instruction.Operand is IFieldDescriptor field && opcode.Code is CilCode.Ldfld or CilCode.Stfld or CilCode.Ldflda or CilCode.Ldsfld or CilCode.Stsfld or CilCode.Ldsflda)
                {
                    var owner = Resolve(field.DeclaringType); var signature = field.Signature?.FieldType;
                    if (owner == null || signature == null || !Supported(signature) || opcode.Code is CilCode.Ldflda or CilCode.Ldsflda && Erased(signature)) { invalid = true; break; }
                    var instance = opcode.Code is CilCode.Ldfld or CilCode.Stfld or CilCode.Ldflda;
                    if (!instance && !hidden.Contains(owner) && !Mention(signature)) continue;
                    if (instance && owner.BaseType?.FullName is "System.ValueType" or "System.Enum") { invalid = true; break; }
                    var write = opcode.Code is CilCode.Stfld or CilCode.Stsfld;
                    var address = opcode.Code is CilCode.Ldflda or CilCode.Ldsflda;
                    var result = write ? storage.CorLibTypeFactory.Void : address ? new ByReferenceTypeSignature(Import(signature)) : Import(signature);
                    var arguments = new List<TypeSignature>(); if (instance) arguments.Add(storage.CorLibTypeFactory.Object); if (write) arguments.Add(Import(signature));
                    var bridge = Bridge("field\0" + opcode.Code + "\0" + Scope(field.DeclaringType!) + "\0" + field.FullName + "\0" + Scope(signature), result, arguments, (il, parameters) =>
                    {
                        var index = 0;
                        if (instance) { il.Add(CilOpCodes.Ldarg, parameters.GetBySignatureIndex(index++)); il.Add(CilOpCodes.Castclass, storage.DefaultImporter.ImportType(owner)); }
                        if (write)
                        {
                            il.Add(CilOpCodes.Ldarg, parameters.GetBySignatureIndex(index));
                            if (Erased(signature)) il.Add(CilOpCodes.Castclass, storage.DefaultImporter.ImportTypeSignature(signature).ToTypeDefOrRef());
                        }
                        il.Add(opcode, storage.DefaultImporter.ImportField(field)); il.Add(CilOpCodes.Ret);
                    }, owner);
                    plans.Add(instruction, (CilOpCodes.Call, module.DefaultImporter.ImportMethod(bridge), null, null));
                }
                else if (opcode == CilOpCodes.Call || opcode == CilOpCodes.Callvirt || opcode == CilOpCodes.Newobj)
                {
                    if (instruction.Operand is MethodSpecification genericCall && genericCall.Method?.Signature is { HasThis: false } genericSignature
                        && genericCall.Signature is { } genericInstance && genericInstance.TypeArguments.All(Closed)
                        && genericSignature.ParameterTypes.Append(genericSignature.ReturnType).All(type => !Mention(type))
                        && genericSignature.ParameterTypes.All(type => type.ElementType == ElementType.Object
                            || type is GenericParameterSignature { ParameterType: GenericParameterType.Method } parameter && parameter.Index < genericInstance.TypeArguments.Count
                                && genericInstance.TypeArguments[parameter.Index].ElementType == ElementType.Object
                            || type.ElementType is ElementType.Boolean or ElementType.Char or ElementType.I1 or ElementType.U1 or ElementType.I2 or ElementType.U2
                                or ElementType.I4 or ElementType.U4 or ElementType.I8 or ElementType.U8 or ElementType.R4 or ElementType.R8 or ElementType.I or ElementType.U)
                        && Resolve(genericCall.DeclaringType) is { } genericOwner && !Private(genericOwner, method.DeclaringType))
                    {
                        plans.Add(instruction, (opcode, genericCall, null, null));
                        continue;
                    }
                    if (instruction.Operand is not IMethodDescriptor called || called.Signature is not { GenericParameterCount: 0 } signature
                        || signature.CallingConvention != CallingConventionAttributes.Default || !Supported(signature.ReturnType)
                        || signature.ParameterTypes.Any(type => !Supported(type))) { invalid = true; break; }
                    var owner = Resolve(called.DeclaringType);
                    if (owner != null && hidden.Contains(owner) || signature.ParameterTypes.Append(signature.ReturnType).Any(Erased))
                    {
                        if (owner == null || owner.GenericParameters.Count != 0 || owner.BaseType?.FullName is "System.ValueType" or "System.Enum") { invalid = true; break; }
                        var definitions = owner.Methods.Where(candidate => SignatureComparer.Default.Equals(candidate, called)).ToArray();
                        if (definitions is not [var definition] || !CSharpEquivalentBaseConstructors.ContextIndependent(definition, declarations, new HashSet<MethodDefinition>())
                            || (opcode == CilOpCodes.Newobj || !signature.HasThis) && owner.Methods.Where(candidate => candidate.Name == ".cctor")
                                .Any(initializer => !CSharpEquivalentBaseConstructors.ContextIndependent(initializer, declarations, new HashSet<MethodDefinition>()))) { invalid = true; break; }
                        var instance = opcode != CilOpCodes.Newobj && signature.HasThis;
                        var result = opcode == CilOpCodes.Newobj ? Import(owner.ToTypeSignature(false)) : Import(signature.ReturnType);
                        var arguments = new List<TypeSignature>(); if (instance) arguments.Add(storage.CorLibTypeFactory.Object);
                        arguments.AddRange(signature.ParameterTypes.Select(Import));
                        var bridge = Bridge("method\0" + opcode.Code + "\0" + Scope(called.DeclaringType!) + "\0" + called.FullName
                            + "\0" + Scope(signature.ReturnType) + "\0" + string.Join("\0", signature.ParameterTypes.Select(Scope)), result, arguments, (il, parameters) =>
                        {
                            var index = 0;
                            if (instance) { il.Add(CilOpCodes.Ldarg, parameters.GetBySignatureIndex(index++)); il.Add(CilOpCodes.Castclass, storage.DefaultImporter.ImportType(owner)); }
                            foreach (var parameter in signature.ParameterTypes)
                            {
                                il.Add(CilOpCodes.Ldarg, parameters.GetBySignatureIndex(index++));
                                if (Erased(parameter)) il.Add(CilOpCodes.Castclass, storage.DefaultImporter.ImportTypeSignature(parameter).ToTypeDefOrRef());
                            }
                            il.Add(opcode, storage.DefaultImporter.ImportMethod(called)); il.Add(CilOpCodes.Ret);
                        }, owner);
                        plans.Add(instruction, (CilOpCodes.Call, module.DefaultImporter.ImportMethod(bridge), null, null));
                    }
                    else
                    {
                        var delegateOwner = owner ?? (called.DeclaringType is TypeSpecification { Signature: GenericInstanceTypeSignature generic } ? Resolve(generic.GenericType) : null);
                        var coreDelegate = called.DeclaringType is TypeSpecification { Signature: GenericInstanceTypeSignature { IsValueType: false } delegateType }
                            && (delegateType.GenericType.FullName.StartsWith("System.Func`", StringComparison.Ordinal) || delegateType.GenericType.FullName.StartsWith("System.Action`", StringComparison.Ordinal))
                            && delegateType.GenericType.Scope?.GetAssembly()?.Name?.ToString() is "System.Private.CoreLib" or "System.Runtime" or "mscorlib";
                        if (signature.HasThis && opcode != CilOpCodes.Newobj && (delegateOwner == null && !coreDelegate || delegateOwner?.BaseType?.FullName is "System.ValueType" or "System.Enum")) { invalid = true; break; }
                        var delegateConstruction = opcode == CilOpCodes.Newobj && (coreDelegate || delegateOwner?.BaseType?.FullName is "System.Delegate" or "System.MulticastDelegate");
                        plans.Add(instruction, (opcode, called, delegateConstruction ? null : called, null));
                    }
                }
                else if (Local(instruction, body) is { } local)
                {
                    if (opcode.Code is CilCode.Ldloca or CilCode.Ldloca_S && Erased(local.VariableType)) { invalid = true; break; }
                    if (opcode.Code is CilCode.Stloc or CilCode.Stloc_S or CilCode.Stloc_0 or CilCode.Stloc_1 or CilCode.Stloc_2 or CilCode.Stloc_3
                        && Reference(local.VariableType) && !Erased(local.VariableType)) plans.Add(instruction, (opcode, instruction.Operand, null, local.VariableType));
                }
                else if (opcode == CilOpCodes.Ret && Reference(method.Signature.ReturnType))
                    plans.Add(instruction, (opcode, instruction.Operand, null, method.Signature.ReturnType));
            }
            if (invalid)
            {
                report.Add($"{module.Name}: {method.FullName}: kept private reference body because an exact operation was not proven: {rejected}");
                continue;
            }
            var first = new Dictionary<CilInstruction, CilInstruction>(); var rewritten = new List<CilInstruction>();
            foreach (var instruction in instructions)
            {
                var before = rewritten.Count;
                if (plans.TryGetValue(instruction, out var plan))
                {
                    if (plan.Cast != null && plan.Cast.ElementType != ElementType.Object) rewritten.Add(new CilInstruction(CilOpCodes.Castclass, plan.Cast.ToTypeDefOrRef()));
                    if (plan.Spill != null)
                    {
                        var signature = plan.Spill.Signature!;
                        var expected = new List<TypeSignature>();
                        if (signature.HasThis && instruction.OpCode != CilOpCodes.Newobj) expected.Add(((ITypeDefOrRef)plan.Spill.DeclaringType!).ToTypeSignature(false));
                        expected.AddRange(signature.ParameterTypes);
                        var locals = expected.Select(type => new CilLocalVariable(Reference(type) ? module.CorLibTypeFactory.Object : type)).ToArray();
                        foreach (var local in locals) body.LocalVariables.Add(local);
                        foreach (var local in locals.AsEnumerable().Reverse()) rewritten.Add(new CilInstruction(CilOpCodes.Stloc, local));
                        for (var index = 0; index < locals.Length; index++)
                        {
                            rewritten.Add(new CilInstruction(CilOpCodes.Ldloc, locals[index]));
                            if (Reference(expected[index]) && expected[index].ElementType != ElementType.Object)
                                rewritten.Add(new CilInstruction(CilOpCodes.Castclass, expected[index].ToTypeDefOrRef()));
                        }
                        rewritten.Add(instruction);
                        foreach (var (local, index) in locals.Select((local, index) => (local, index)).Where(pair => Reference(expected[pair.index])))
                        { rewritten.Add(new CilInstruction(CilOpCodes.Ldnull)); rewritten.Add(new CilInstruction(CilOpCodes.Stloc, local)); }
                    }
                    else { instruction.OpCode = plan.Opcode; instruction.Operand = plan.Operand; rewritten.Add(instruction); }
                }
                else rewritten.Add(instruction);
                first.Add(instruction, rewritten[before]);
            }
            foreach (var instruction in rewritten)
            {
                if (instruction.Operand is CilInstructionLabel { Instruction: { } target }) instruction.Operand = first[target].CreateLabel();
                else if (instruction.Operand is IList<ICilLabel> labels)
                    instruction.Operand = labels.Select(label => label is CilInstructionLabel { Instruction: { } target } ? first[target].CreateLabel() : label).ToArray();
            }
            foreach (var local in body.LocalVariables.Where(local => Erased(local.VariableType))) local.VariableType = module.CorLibTypeFactory.Object;
            body.Instructions.Clear(); foreach (var instruction in rewritten) body.Instructions.Add(instruction);
            body.Instructions.ExpandMacros();
            report.Add($"{module.Name}: {method.FullName}: represented exact private reference operations through object locals");

            MethodDefinition Bridge(string key, TypeSignature result, IEnumerable<TypeSignature> arguments, Action<CilInstructionCollection, ParameterCollection> emit, TypeDefinition owner)
            {
                var parameters = arguments.ToArray();
                var signature = MethodSignature.CreateStatic(result, parameters);
                key += "\0" + Scope(result) + "\0" + string.Join("\0", parameters.Select(Scope));
                if (bridges.TryGetValue(key, out var existing))
                {
                    if (!SignatureComparer.Default.Equals(existing.Signature, signature))
                        throw new InvalidOperationException("Private reference bridge signature collision.");
                    return existing;
                }
                var helper = storage.GetAllTypes().SingleOrDefault(type => type.FullName == HelperType);
                if (helper == null)
                {
                    helper = new TypeDefinition("Cpp2ILInjected", "NativePrivateReferenceOperations", TypeAttributes.Public | TypeAttributes.Abstract
                        | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, storage.CorLibTypeFactory.Object.Type); storage.TopLevelTypes.Add(helper);
                }
                var name = CSharpExistingObjectConstructors.BridgeName(key, []);
                var bridge = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature);
                helper.Methods.Add(bridge); bridge.CilMethodBody = new CilMethodBody(); emit(bridge.CilMethodBody.Instructions, bridge.Parameters);
                FrameworkMethodAccessors.AllowAccess(storage, owner.DeclaringModule!.Assembly!.Name!); bridges.Add(key, bridge); return bridge;
            }
        }
        TypeDefinition? Resolve(ITypeDescriptor? type) => type == null ? null : declarations[type.FullName].SingleOrDefault(candidate => SignatureComparer.Default.Equals(type, candidate));
        IEnumerable<ITypeDescriptor> Types(ITypeDescriptor? type)
        {
            if (type == null) yield break;
            yield return type;
            if (type is TypeSpecification specification)
                foreach (var item in Types(specification.Signature)) yield return item;
            if (type is GenericInstanceTypeSignature generic)
            {
                foreach (var item in Types(generic.GenericType)) yield return item;
                foreach (var argument in generic.TypeArguments)
                    foreach (var item in Types(argument)) yield return item;
            }
            if (type is TypeSpecificationSignature wrapper)
                foreach (var item in Types(wrapper.BaseType)) yield return item;
        }
    }

    private static bool Reference(TypeSignature type) => type.ElementType is ElementType.Object or ElementType.String or ElementType.Class or ElementType.Array or ElementType.SzArray
        || type is GenericInstanceTypeSignature { IsValueType: false };
    private static string Scope(ITypeDescriptor? type) => type switch
    {
        null => "null",
        TypeSpecification specification => Scope(specification.Signature),
        GenericInstanceTypeSignature generic => Scope(generic.GenericType) + "\0<" + string.Join("\0", generic.TypeArguments.Select(Scope)) + ">",
        TypeSpecificationSignature wrapper => wrapper.ElementType + "\0" + wrapper.FullName + "\0" + Scope(wrapper.BaseType),
        _ => type.Scope?.GetAssembly()?.FullName + "\0" + type.FullName,
    };
    private static CilLocalVariable? Local(CilInstruction instruction, CilMethodBody body) => instruction.Operand as CilLocalVariable
        ?? (instruction.OpCode.Code switch { CilCode.Ldloc_0 or CilCode.Stloc_0 => 0, CilCode.Ldloc_1 or CilCode.Stloc_1 => 1, CilCode.Ldloc_2 or CilCode.Stloc_2 => 2, CilCode.Ldloc_3 or CilCode.Stloc_3 => 3, _ => -1 } is var index
            && index >= 0 && index < body.LocalVariables.Count ? body.LocalVariables[index] : null);
    private static bool Private(TypeDefinition type, TypeDefinition caller)
    {
        for (var current = type; current != null; current = current.DeclaringType)
            if (current.IsNestedPrivate && !Parents(caller).Contains(current.DeclaringType)) return true;
        return false;
    }
    private static IEnumerable<TypeDefinition> Parents(TypeDefinition type) { for (var current = type; current != null; current = current.DeclaringType) yield return current; }
}
