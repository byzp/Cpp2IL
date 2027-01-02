using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils;

// C# cannot express a call to a constructor on an existing object. Keep the
// exact CIL target in a reference DLL, after proving that its complete call
// graph, including generic base bodies, cannot inspect the added frame.
internal static class CSharpRecoveredObjectConstructors
{
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, List<string> report)
    {
        var declarations = modules.SelectMany(module => module.GetAllTypes()).ToLookup(type => type.FullName, StringComparer.Ordinal);
        var definitions = modules.ToDictionary(module => module.Assembly!.Name!.ToString(), module => module.GetAllTypes().ToDictionary(type => type.FullName));
        var proof = new BodyProof(declarations, storage);
        var targets = modules.Where(module => module != storage && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!))
            .SelectMany(module => module.GetAllTypes()).Where(type => Public(type) && !type.IsAbstract && !type.IsInterface && !type.IsImport
                && type.BaseType?.FullName is not ("System.ValueType" or "System.Enum" or "System.Delegate" or "System.MulticastDelegate"))
            .SelectMany(type => type.Methods).Where(method => method.Name == ".ctor" && method.IsPublic && !method.IsStatic && !method.IsSynchronized
                && method.Signature is { HasThis: true, GenericParameterCount: 0, ReturnType.ElementType: ElementType.Void, CallingConvention: CallingConventionAttributes.Default } signature
                && signature.ParameterTypes.All(type => Visible(type, declarations)))
            .ToLookup(method => method.FullName, StringComparer.Ordinal);
        var calls = new List<(ModuleDefinition Module, CilInstruction Instruction, MethodDefinition Target)>();
        foreach (var module in modules.Where(module => module != storage && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var caller in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (caller.CilMethodBody == null) continue;
            foreach (var instruction in caller.CilMethodBody.Instructions)
            {
                if (instruction.OpCode != CilOpCodes.Call || instruction.Operand is not IMethodDescriptor target) continue;
                var candidates = targets[target.FullName].Where(candidate => SignatureComparer.Default.Equals(target, candidate)).ToArray();
                if (candidates is not [var constructor] || !CSharpFrameworkAccess.CanInvoke(module, constructor)
                    || CSharpExistingObjectConstructors.IsConstructorChain(caller, constructor.DeclaringType!, definitions)
                    || !proof.SafeConstructor(constructor)) continue;
                calls.Add((module, instruction, constructor));
            }
        }
        if (calls.Count == 0) return;
        var helper = storage.GetAllTypes().SingleOrDefault(type => type.FullName == CSharpExistingObjectConstructors.HelperType);
        if (helper == null)
        {
            helper = new TypeDefinition("Cpp2ILInjected", "NativeConstructorCalls", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit,
                storage.CorLibTypeFactory.Object.Type);
            storage.TopLevelTypes.Add(helper);
        }
        var bridges = new Dictionary<MethodDefinition, MethodDefinition>();
        foreach (var target in calls.Select(call => call.Target).Distinct().OrderBy(method => method.DeclaringModule!.Assembly!.FullName + "\0" + method.FullName, StringComparer.Ordinal))
        {
            var signature = MethodSignature.CreateStatic(storage.CorLibTypeFactory.Void,
                new TypeSignature[] { new TypeDefOrRefSignature(storage.DefaultImporter.ImportType(target.DeclaringType!), false) }
                    .Concat(target.Signature!.ParameterTypes.Select(storage.DefaultImporter.ImportTypeSignature)));
            var name = "Initialize_Recovered_" + CSharpExistingObjectConstructors.BridgeName(Scope(target.DeclaringType), target.Signature.ParameterTypes.Select(Scope));
            var bridge = helper.Methods.SingleOrDefault(method => method.Name == name);
            if (bridge != null)
            {
                if (!SignatureComparer.Default.Equals(signature, bridge.Signature)) throw new InvalidOperationException("Recovered constructor bridge signature collision.");
            }
            else
            {
                bridge = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature);
                helper.Methods.Add(bridge);
                bridge.ParameterDefinitions.Add(new ParameterDefinition(1, "receiver", 0));
                for (var index = 0; index < target.Signature.ParameterTypes.Count; index++)
                    bridge.ParameterDefinitions.Add(new ParameterDefinition(checked((ushort)(index + 2)), "arg" + index, 0));
                bridge.CilMethodBody = new CilMethodBody();
                foreach (var parameter in bridge.Parameters) bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, parameter);
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Call, storage.DefaultImporter.ImportMethod(target));
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                report.Add($"{storage.Name}: {target.FullName}: preserved proven recovered constructor call on existing storage");
            }
            bridges.Add(target, bridge);
        }
        foreach (var (module, instruction, target) in calls)
        {
            CSharpFrameworkAccess.PreservePermission(module, storage, target);
            instruction.Operand = module.DefaultImporter.ImportMethod(bridges[target]);
        }
    }

    private static bool Public(TypeDefinition type)
    {
        for (var owner = type; owner != null; owner = owner.DeclaringType)
            if (owner.GenericParameters.Count != 0 || !(owner.IsPublic || owner.IsNestedPublic)) return false;
        return true;
    }

    private static bool Visible(TypeSignature type, ILookup<string, TypeDefinition> declarations) => type switch
    {
        CorLibTypeSignature => true,
        TypeDefOrRefSignature named => declarations[named.Type.FullName].Any(definition => Public(definition) && SignatureComparer.Default.Equals(named.Type, definition)),
        GenericInstanceTypeSignature generic => declarations[generic.GenericType.FullName].Any(definition => PublicGeneric(definition) && SignatureComparer.Default.Equals(generic.GenericType, definition))
            && generic.TypeArguments.All(argument => Visible(argument, declarations)),
        SzArrayTypeSignature array => Visible(array.BaseType, declarations),
        ArrayTypeSignature array => Visible(array.BaseType, declarations),
        _ => false,
    };

    private static bool PublicGeneric(TypeDefinition type)
    {
        for (var owner = type; owner != null; owner = owner.DeclaringType)
            if (!(owner.IsPublic || owner.IsNestedPublic)) return false;
        return true;
    }

    private static string Scope(ITypeDescriptor? type) => type switch
    {
        null => "null",
        TypeSpecification specification => Scope(specification.Signature),
        GenericInstanceTypeSignature generic => Scope(generic.GenericType) + "\0<" + string.Join("\0", generic.TypeArguments.Select(Scope)) + ">",
        TypeSpecificationSignature wrapper => wrapper.ElementType + "\0" + wrapper.FullName + "\0" + Scope(wrapper.BaseType),
        _ => type.Scope?.GetAssembly()?.FullName + "\0" + type.FullName,
    };

    private sealed class BodyProof(ILookup<string, TypeDefinition> declarations, ModuleDefinition storage)
    {
        private sealed record Entry(MethodDefinition Method, GenericInstanceTypeSignature? Owner) { internal int State; }
        private readonly Dictionary<MethodDefinition, List<Entry>> entries = [];
        private readonly AssemblyReference core = storage.CorLibTypeFactory.CorLibScope switch
        {
            AssemblyReference reference => reference,
            ModuleDefinition module => new AssemblyReference(module.Assembly!),
            _ => throw new InvalidOperationException("Recovered constructor proof requires a known core library."),
        };

        internal bool SafeConstructor(MethodDefinition method) => Initialize(method.DeclaringType, new GenericContext(null, null)) && Prove(method, null);

        private bool Prove(MethodDefinition method, GenericInstanceTypeSignature? owner)
        {
            if (!entries.TryGetValue(method, out var contexts)) entries.Add(method, contexts = []);
            var existing = contexts.FirstOrDefault(entry => SignatureComparer.Default.Equals(entry.Owner, owner));
            if (existing != null) return existing.State == 1;
            var entry = new Entry(method, owner); contexts.Add(entry);
            var result = Body(method, owner); entry.State = result ? 1 : -1; return result;
        }

        private bool Body(MethodDefinition method, GenericInstanceTypeSignature? owner)
        {
            if (!method.IsIL || method.IsInternalCall || method.IsPInvokeImpl || method.IsSynchronized
                || method.CilMethodBody is not { } body || body.Instructions.Count == 0
                || method.Signature is not { CallingConvention: CallingConventionAttributes.Default, GenericParameterCount: 0 }
                || method.Name == "NoteDecompilerIssue") return false;
            var context = new GenericContext(owner, null);
            for (var index = 0; index < body.Instructions.Count; index++)
            {
                var instruction = body.Instructions[index];
                if (instruction.OpCode.Code is CilCode.Calli or CilCode.Jmp or CilCode.Ldftn or CilCode.Ldvirtftn or CilCode.Tailcall or CilCode.Localloc) return false;
                if (instruction.OpCode == CilOpCodes.Ldstr && instruction.Operand is string text && text.StartsWith("Decompilation failed:", StringComparison.Ordinal)) return false;
                if (instruction.Operand is IFieldDescriptor field && instruction.OpCode.Code is CilCode.Ldsfld or CilCode.Ldsflda or CilCode.Stsfld)
                    if (!Initialize(field.DeclaringType, context)) return false;
                if (instruction.OpCode.Code is not (CilCode.Call or CilCode.Callvirt or CilCode.Newobj)) continue;
                if (instruction.Operand is not IMethodDescriptor target || target is MethodSpecification || target.DeclaringType == null) return false;
                var resolved = Resolve(target.DeclaringType, context);
                if (resolved == null) return false;
                var (definition, generic) = resolved.Value;
                var calledContext = new GenericContext(generic, null);
                var signature = target.Signature?.InstantiateGenericTypes(calledContext);
                var candidates = definition.Methods.Where(candidate => candidate.Name == target.Name && candidate.Signature != null
                    && SignatureComparer.Default.Equals(candidate.Signature.InstantiateGenericTypes(calledContext), signature)).ToArray();
                if (candidates is not [var called]) return false;
                // callvirt also supplies a null check for nonvirtual methods.
                // Keep that instruction, proving only dispatch that cannot
                // select an unexamined override on another receiver type.
                if (instruction.OpCode == CilOpCodes.Callvirt
                    && (called.IsStatic || called.IsAbstract || called.Name == ".ctor" || called.Name == ".cctor"
                        || called.IsVirtual && !called.IsFinal && !definition.IsSealed)) return false;
                if (Core(definition))
                {
                    if (KnownCall(called)) continue;
                    if (definition.FullName == "System.Runtime.CompilerServices.RuntimeHelpers" && called.Name == "RunClassConstructor"
                        && called.Signature is { HasThis: false, GenericParameterCount: 0, ReturnType.ElementType: ElementType.Void, ParameterTypes: [var handle] }
                        && handle.FullName == "System.RuntimeTypeHandle" && index != 0
                        && body.Instructions[index - 1] is { OpCode.Code: CilCode.Ldtoken, Operand: ITypeDefOrRef initialized }
                        && Initialize(initialized, context)) continue;
                    return false;
                }
                if (CsRecoveryOutputFormat.IsFrameworkAssembly(definition.DeclaringModule!.Assembly!.Name!)
                    || !Initialize(target.DeclaringType, context) || !Prove(called, generic)) return false;
            }
            return true;
        }

        private static bool KnownCall(MethodDefinition method)
        {
            if (method.Signature is not { CallingConvention: CallingConventionAttributes.Default, GenericParameterCount: 0, ReturnType.ElementType: ElementType.Void, ParameterTypes.Count: 0 } signature) return false;
            if (!signature.HasThis) return method.DeclaringType!.FullName == "System.Threading.Thread" && method.Name == "MemoryBarrier";
            return method.Name == ".ctor" && method.DeclaringType!.FullName is "System.Object" or "System.Exception" or "System.NullReferenceException"
                or "System.Collections.Generic.List`1" or "System.Collections.Generic.Dictionary`2";
        }

        private bool Initialize(ITypeDescriptor? type, GenericContext context)
        {
            var resolved = Resolve(type, context); if (resolved == null) return false;
            var (definition, generic) = resolved.Value;
            if (Core(definition)) return definition.FullName is "System.Object" or "System.Exception" or "System.NullReferenceException"
                or "System.Collections.Generic.List`1" or "System.Collections.Generic.Dictionary`2";
            return !CsRecoveryOutputFormat.IsFrameworkAssembly(definition.DeclaringModule!.Assembly!.Name!)
                && !definition.DeclaringModule.TopLevelTypes.Any(type => type.Name == "<Module>" && type.Methods.Any(method => method.Name == ".cctor"))
                && definition.Methods.Where(method => method.Name == ".cctor").All(method => Prove(method, generic));
        }

        private (TypeDefinition Definition, GenericInstanceTypeSignature? Generic)? Resolve(ITypeDescriptor? type, GenericContext context)
        {
            GenericInstanceTypeSignature? generic = null;
            if (type is TypeSignature signature) type = signature.InstantiateGenericTypes(context).ToTypeDefOrRef();
            if (type is TypeSpecification specification)
            {
                if (specification.Signature?.InstantiateGenericTypes(context) is not GenericInstanceTypeSignature instance) return null;
                generic = instance; type = instance.GenericType;
            }
            if (type == null) return null;
            var matches = declarations[type.FullName].Where(definition => SignatureComparer.Default.Equals(type, definition)).ToArray();
            return matches is [var candidate] && candidate.GenericParameters.Count == (generic?.TypeArguments.Count ?? 0) ? (candidate, generic) : null;
        }

        private bool Core(TypeDefinition definition) => SignatureComparer.Default.Equals(new AssemblyReference(definition.DeclaringModule!.Assembly!), core);
    }
}
