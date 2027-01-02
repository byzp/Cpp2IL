using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Cloning;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Restores metadata required by C# that IL2CPP can strip while preserving CLR-valid IL.
/// Changes are made to a separate reference graph, never to the raw recovered assemblies.
/// </summary>
public static class CSharpMetadataRestorer
{
    public static void Restore(string assembliesRoot, string referencesRoot, bool preserveMethodBodies = false)
    {
        Directory.CreateDirectory(referencesRoot);
        var modules = Directory.GetFiles(assembliesRoot, "*.dll").OrderBy(p => p, StringComparer.Ordinal)
            .Select(p => ModuleDefinition.FromFile(p)).ToList();
        // Resolve and validate CIL tokens against the input tables. In particular,
        // a raw zero token is non-null but cannot identify a callable member.
        if (preserveMethodBodies)
            foreach (var method in modules.SelectMany(module => module.GetAllTypes()).SelectMany(type => type.Methods))
                if (method.CilMethodBody is { } body)
                    foreach (var instruction in body.Instructions)
                        if (instruction.OpCode.OperandType is CilOperandType.InlineMethod or CilOperandType.InlineField
                            or CilOperandType.InlineType or CilOperandType.InlineTok or CilOperandType.InlineSig
                            && instruction.Operand is null or MetadataToken)
                            throw new InvalidOperationException($"Cannot preserve {method.FullName}: unresolved member token at IL_{instruction.Offset:X4} ({instruction.OpCode}).");
        var report = new List<string>();
        var renamed = new Dictionary<(string Type, string Name), List<(MethodSignature Signature, string Name)>>();
        var corlib = modules.Single(m => m.Assembly!.Name == "mscorlib");
        RestoreCompilerAttributes(corlib, report);
        RestoreNativeReferenceApis(modules, report);
        if (preserveMethodBodies && modules.FirstOrDefault(module => module.Assembly!.Name == "System.Cpp2IL.FrameworkMethods") is { } numericStorage)
            CSharpNumericFrameworkCalls.Restore(modules, numericStorage, report);
        if (preserveMethodBodies)
            CSharpFrameworkTypeVisibility.Restore(modules, report);
        if (preserveMethodBodies)
            CSharpValueTypeMethodAccessors.Restore(modules, report);
        if (preserveMethodBodies)
            CSharpPointerFieldWrites.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            // Prove the original bodies before other passes bridge constructor calls.
            CSharpEquivalentBaseConstructors.Restore(modules, report);
        if (preserveMethodBodies)
            CSharpRecoveredObjectConstructors.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            CSharpGenericObjectConstructors.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            CSharpExistingObjectConstructors.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            CSharpFinalizerCalls.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            CSharpExplicitPropertyCalls.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            CSharpPrivateTypeTokens.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            CSharpPrivateReferenceBodies.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            // Host imports can make CorLibTypeFactory infer another core library.
            // Array data and its RuntimeFieldHandle retain the input graph's
            // original framework identity, including its full assembly scope.
            CSharpArrayInitializerData.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report,
                new AssemblyReference(modules.Single(module => module.Assembly!.Name == "mscorlib").Assembly!));
        if (preserveMethodBodies)
            CSharpAutomaticPropertyStorage.Restore(modules, modules.Single(module => module.Assembly!.Name == "Cpp2IL.NativeReferences"), report);
        if (preserveMethodBodies)
            CSharpEventStorage.Restore(modules, report);
        if (preserveMethodBodies)
            CSharpAccessAttributeIdentity.Restore(modules, report);
        var uniqueTypes = modules.SelectMany(m => m.GetAllTypes()).GroupBy(t => t.FullName)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var sourceNames = modules.Select(m => m.Assembly!.Name!.ToString())
            .Where(n => !CsRecoveryOutputFormat.IsFrameworkAssembly(n)).ToList();

        foreach (var module in modules)
        {
            if (!CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!))
                foreach (var friend in sourceNames)
                    AddStringAttribute(module, module.Assembly.CustomAttributes,
                        "System.Runtime.CompilerServices", "InternalsVisibleToAttribute", friend);

            foreach (var type in module.GetAllTypes())
            {
                NormalizeParameterMetadata(type, report);
                RenamePrivateReturnOverloads(type, module, report);
                if (preserveMethodBodies)
                    RestoreUnpairedOperators(type, module, corlib, report);
                foreach (var method in type.Methods.Where(m => m.IsSpecialName && m.Name!.ToString().StartsWith("op_", StringComparison.Ordinal)
                             && m.Signature!.ParameterTypes.Any(p => p is ByReferenceTypeSignature)))
                {
                    var oldName = method.Name!.ToString();
                    var key = (type.FullName, oldName);
                    if (!renamed.TryGetValue(key, out var entries)) renamed[key] = entries = [];
                    method.Name = "Cpp2IL_" + oldName;
                    method.Attributes &= ~MethodAttributes.SpecialName;
                    entries.Add((method.Signature!, method.Name));
                    report.Add($"{module.Name}: {type.FullName}.{oldName}: represented CLR ref/out operator as named method");
                }
                foreach (var property in type.Properties.Where(p => p.Signature!.ParameterTypes.Any(s => s is ByReferenceTypeSignature)).ToList())
                {
                    // CLR properties may take managed references, but C# indexers may
                    // not. Keep the accessor methods and their signatures verbatim.
                    foreach (var semantics in property.Semantics.ToList())
                        semantics.Method!.Attributes &= ~MethodAttributes.SpecialName;
                    property.Semantics.Clear();
                    type.Properties.Remove(property);
                    report.Add($"{module.Name}: {type.FullName}.{property.Name}: represented ref/out indexer as accessor methods");
                }
                var indexers = type.Properties.Where(p => p.Signature!.ParameterTypes.Count != 0).ToList();
                var indexer = indexers.FirstOrDefault(p => !p.Name!.ToString().Contains('.')) ?? indexers.FirstOrDefault();
                if (indexer != null && !type.CustomAttributes.Any(a => a.Constructor?.DeclaringType?.FullName == "System.Reflection.DefaultMemberAttribute"))
                {
                    var indexerName = indexer.Name!.ToString();
                    indexerName = indexerName[(indexerName.LastIndexOf('.') + 1)..];
                    AddStringAttribute(module, type.CustomAttributes, "System.Reflection", "DefaultMemberAttribute", indexerName);
                    report.Add($"{module.Name}: {type.FullName}: restored indexer DefaultMember({indexer.Name})");
                }

                if (!preserveMethodBodies)
                {
                    AddComplementaryEqualityOperators(type, uniqueTypes, report);
                    RestoreImplicitConstructor(type, report);
                }
                foreach (var method in type.Methods)
                {
                    if (module.Assembly!.Name == "__Generated" && type.IsInterface && !method.IsStatic && method.IsVirtual
                        && (!method.IsAbstract || method.CilMethodBody != null))
                    {
                        method.IsAbstract = true;
                        method.CilMethodBody = null;
                        report.Add($"{module.Name}: {method.FullName}: restored generated interface contract");
                        continue;
                    }
                    if (preserveMethodBodies)
                    {
                        if (method.CilMethodBody != null) method.CilMethodBody.ComputeMaxStackOnBuild = false;
                        continue;
                    }
                    RepairMethodTermination(method, report);
                }
            }
        }

        // Native hotfix bridges can publicly expose private nested implementation
        // types. C# requires those signature types to be at least as accessible.
        // Only widen types actually mentioned by externally accessible signatures.
        var exposed = new HashSet<TypeDefinition>();
        foreach (var type in modules.SelectMany(m => m.GetAllTypes()).ToList())
        {
            // These source-only bridges must not make their original private
            // owners or field types public merely by mentioning them.
            foreach (var method in type.FullName is CSharpAutomaticPropertyStorage.HelperType or CSharpPointerFieldWrites.HelperType
                         ? Enumerable.Empty<MethodDefinition>() : type.Methods.Where(m => !m.IsPrivate))
            {
                if (method.Signature is { } signature)
                {
                    ExposeSignatureType(signature.ReturnType, uniqueTypes, exposed, report);
                    foreach (var parameter in signature.ParameterTypes)
                        ExposeSignatureType(parameter, uniqueTypes, exposed, report);
                }
                foreach (var constraint in method.GenericParameters.SelectMany(p => p.Constraints))
                    if (constraint.Constraint != null)
                        ExposeSignatureType(constraint.Constraint.ToTypeSignature(false), uniqueTypes, exposed, report);
            }
            foreach (var field in type.Fields.Where(f => !f.IsPrivate && f.Signature != null))
                ExposeSignatureType(field.Signature!.FieldType, uniqueTypes, exposed, report);
            if (type.IsPublic || type.IsNestedPublic)
                ExposeSignatureType(type.ToTypeSignature(), uniqueTypes, exposed, report);
        }

        foreach (var derived in preserveMethodBodies ? Enumerable.Empty<TypeDefinition>() : modules.SelectMany(m => m.GetAllTypes()))
        {
            if (derived.BaseType == null)
                continue;
            var baseName = derived.BaseType is TypeSpecification { Signature: GenericInstanceTypeSignature genericBase }
                ? genericBase.GenericType.FullName : derived.BaseType.FullName;
            uniqueTypes.TryGetValue(baseName, out var baseType);
            if (baseType == null || baseType.IsInterface || baseType.BaseType?.FullName is "System.ValueType" or "System.Enum" or "System.MulticastDelegate")
                continue;
            var zero = baseType.Methods.FirstOrDefault(m => m.Name == ".ctor" && m.Signature!.ParameterTypes.Count == 0);
            if (zero != null)
            {
                if (zero.IsPrivate)
                    zero.Attributes = (zero.Attributes & ~MethodAttributes.MemberAccessMask) | MethodAttributes.Family;
                continue;
            }
            var constructor = new MethodDefinition(".ctor", MethodAttributes.Family | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(baseType.DeclaringModule!.CorLibTypeFactory.Void));
            baseType.Methods.Add(constructor);
            constructor.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = false, MaxStack = 1 };
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
            report.Add($"{baseType.DeclaringModule.Name}: {baseType.FullName}: restored missing parameterless base constructor with throwing body");
        }

        foreach (var module in modules)
        {
            foreach (var reference in module.GetImportedMemberReferences())
                if (reference.DeclaringType != null && renamed.TryGetValue((reference.DeclaringType.FullName, reference.Name!), out var entries)
                    && reference.Signature is MethodSignature signature)
                {
                    var entry = entries.FirstOrDefault(e => SignatureComparer.Default.Equals(e.Signature, signature));
                    if (entry.Name != null) reference.Name = entry.Name;
                }
            module.Write(Path.Combine(referencesRoot, module.Name!));
        }
        File.WriteAllLines(Path.Combine(referencesRoot, "metadata-restoration.txt"), report);
    }

    private static void ExposeSignatureType(TypeSignature signature, Dictionary<string, TypeDefinition> types, HashSet<TypeDefinition> exposed, List<string> report)
    {
        if (signature is GenericInstanceTypeSignature generic)
        {
            ExposeSignatureType(new TypeDefOrRefSignature(generic.GenericType, generic.IsValueType), types, exposed, report);
            foreach (var argument in generic.TypeArguments)
                ExposeSignatureType(argument, types, exposed, report);
            return;
        }
        if (signature is TypeSpecificationSignature specification)
        {
            ExposeSignatureType(specification.BaseType, types, exposed, report);
            return;
        }
        var type = signature is TypeDefOrRefSignature { Type: TypeDefinition definition } ? definition
            : types.TryGetValue(signature.FullName, out var unique) ? unique : null;
        if (type == null)
            return;
        for (var current = type; current != null; current = current.DeclaringType)
        {
            if (!exposed.Add(current))
                continue;
            if (current.BaseType != null)
                ExposeSignatureType(current.BaseType.ToTypeSignature(false), types, exposed, report);
            foreach (var implemented in current.Interfaces)
                if (implemented.Interface != null)
                    ExposeSignatureType(implemented.Interface.ToTypeSignature(false), types, exposed, report);
            foreach (var constraint in current.GenericParameters.SelectMany(p => p.Constraints))
                if (constraint.Constraint != null)
                    ExposeSignatureType(constraint.Constraint.ToTypeSignature(false), types, exposed, report);
            var visibility = current.DeclaringType == null ? TypeAttributes.Public : TypeAttributes.NestedPublic;
            if ((current.Attributes & TypeAttributes.VisibilityMask) == visibility)
                continue;
            current.Attributes = (current.Attributes & ~TypeAttributes.VisibilityMask) | visibility;
            report.Add($"{current.DeclaringModule!.Name}: {current.FullName}: exposed type required by CLR member signature for C#");
        }
    }

    private static void RestoreUnpairedOperators(TypeDefinition type, ModuleDefinition module, ModuleDefinition corlib, List<string> report)
    {
        // Reference-only framework DLLs can expose a single CLR operator;
        // C# imposes pairing on source declarations, not referenced methods.
        if (CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)) return;
        var operators = type.Methods.Where(method => method.IsSpecialName && method.IsPublic && method.IsStatic).ToArray();
        foreach (var method in operators)
        {
            var partner = method.Name!.ToString() switch
            {
                "op_Equality" => "op_Inequality",
                "op_Inequality" => "op_Equality",
                "op_LessThan" => "op_GreaterThan",
                "op_GreaterThan" => "op_LessThan",
                "op_LessThanOrEqual" => "op_GreaterThanOrEqual",
                "op_GreaterThanOrEqual" => "op_LessThanOrEqual",
                "op_True" => "op_False",
                "op_False" => "op_True",
                _ => null,
            };
            if (partner == null || method.Signature is not { GenericParameterCount: 0 } signature
                || signature.ParameterTypes.Count != (partner is "op_True" or "op_False" ? 1 : 2)
                || signature.ParameterTypes.Any(parameter => parameter is ByReferenceTypeSignature)
                || signature.ReturnType is ByReferenceTypeSignature
                || operators.Any(candidate => candidate.Name == partner && SignatureComparer.Default.Equals(candidate.Signature, signature)))
                continue;

            // An explicit SpecialName attribute lets C# emit the original CLR
            // flag on the named method. Keep its name, signature, body and all
            // call tokens; do not infer behavior for a stripped partner.
            method.IsSpecialName = false;
            if (!method.CustomAttributes.Any(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.SpecialNameAttribute"))
            {
                var attributeType = new TypeReference(module, new AssemblyReference(corlib.Assembly!),
                    "System.Runtime.CompilerServices", "SpecialNameAttribute");
                method.CustomAttributes.Add(new CustomAttribute(attributeType.CreateMemberReference(".ctor",
                    MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))));
            }
            report.Add($"{module.Name}: {method.FullName}: represented unpaired CLR operator as original named method");
        }
    }

    private static void NormalizeParameterMetadata(TypeDefinition type, List<string> report)
    {
        foreach (var method in type.Methods)
        {
            var names = new HashSet<string>();
            foreach (var parameter in method.ParameterDefinitions.Where(p => p.Sequence != 0))
            {
                var name = parameter.Name?.ToString() ?? "";
                if (name.Length == 0 || !names.Add(name))
                {
                    name = "arg" + parameter.Sequence;
                    while (!names.Add(name)) name += "_";
                    parameter.Name = name;
                }
            }
            var parameters = method.ParameterDefinitions.Where(p => p.Sequence != 0).OrderBy(p => p.Sequence).ToList();
            var lastRequired = parameters.FindLastIndex(p => (p.Attributes & ParameterAttributes.Optional) == 0);
            for (var i = 0; i < lastRequired; i++)
                if ((parameters[i].Attributes & ParameterAttributes.Optional) != 0)
                {
                    parameters[i].Attributes &= ~(ParameterAttributes.Optional | ParameterAttributes.HasDefault);
                    parameters[i].Constant = null;
                    report.Add($"{type.DeclaringModule!.Name}: {method.FullName}: removed non-trailing optional default for C#");
                }
        }
    }

    private static void RenamePrivateReturnOverloads(TypeDefinition type, ModuleDefinition module, List<string> report)
    {
        foreach (var group in type.Methods.Where(m => m.IsPrivate && m.Name != ".ctor" && m.Name != ".cctor")
                     .GroupBy(m => m.Name!.ToString()).Where(g => g.Count() > 1))
        {
            var seen = new List<MethodDefinition>();
            var ordinal = 0;
            foreach (var method in group)
            {
                ordinal++;
                if (!seen.Any(m => m.Signature!.GenericParameterCount == method.Signature!.GenericParameterCount
                    && m.Signature.ParameterTypes.Count == method.Signature.ParameterTypes.Count
                    && m.Signature.ParameterTypes.Zip(method.Signature.ParameterTypes, (a, b) => SignatureComparer.Default.Equals(a, b)).All(x => x)))
                {
                    seen.Add(method);
                    continue;
                }
                var oldName = method.Name!.ToString();
                var newName = oldName + "__Cpp2IL_" + ordinal;
                foreach (var reference in module.GetImportedMemberReferences().Where(r => r.Name == oldName && r.DeclaringType?.FullName == type.FullName
                             && r.Signature is MethodSignature s && SignatureComparer.Default.Equals(s, method.Signature)))
                    reference.Name = newName;
                method.Name = newName;
                report.Add($"{module.Name}: {type.FullName}.{oldName}: renamed private CLR return-only overload to {newName}");
            }
        }
    }

    private static void RestoreNativeReferenceApis(List<ModuleDefinition> modules, List<string> report)
    {
        // The C# decompiler synthesizes this CLR reference-to-pointer API for
        // native address comparisons. Its declaration can be stripped even
        // when other Unsafe APIs survive. Add only the missing exact overload.
        var helper = modules.SelectMany(module => module.GetAllTypes()).Where(type => type.FullName == "System.Runtime.CompilerServices.Unsafe")
            .OrderBy(type => type.DeclaringModule?.Assembly?.Name == "System.Runtime.CompilerServices.Unsafe" ? 0 : type.IsPublic ? 1 : 2).FirstOrDefault();
        var corlib = helper?.DeclaringModule ?? modules.Single(module => module.Assembly!.Name == "mscorlib");
        if (helper == null)
        {
            helper = new TypeDefinition("System.Runtime.CompilerServices", "Unsafe",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, corlib.CorLibTypeFactory.Object.Type);
            corlib.TopLevelTypes.Add(helper);
        }
        var argument = new GenericParameterSignature(GenericParameterType.Method, 0).MakeByReferenceType();
        var signature = MethodSignature.CreateStatic(corlib.CorLibTypeFactory.Void.MakePointerType(), 1, [argument]);
        if (!helper.Methods.Any(method => method.Name == "AsPointer" && SignatureComparer.Default.Equals(method.Signature, signature)))
        {
            var method = new MethodDefinition("AsPointer", MethodAttributes.Public | MethodAttributes.Static, signature);
            method.GenericParameters.Add(new GenericParameter("T"));
            helper.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Conv_U);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            report.Add($"{corlib.Name}: {method.FullName}: restored native reference API");
        }
        // Keep surviving Unsafe overloads and their parameter contracts intact.
        // Source-only init-only writes need an explicit readonly input reference.
        // Ship the identity operation as a separate reference assembly. Adding
        // a type to mscorlib would make it unavailable on an ordinary CLR.
        var storageModule = modules.SingleOrDefault(module => module.Assembly!.Name == "Cpp2IL.NativeReferences");
        if (storageModule == null)
        {
            var assembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
            storageModule = new ModuleDefinition("Cpp2IL.NativeReferences.dll", new AssemblyReference(
                modules.Single(module => module.Assembly!.Name == "mscorlib").Assembly!));
            assembly.Modules.Add(storageModule);
            modules.Add(storageModule);
        }
        var storage = storageModule.GetAllTypes().FirstOrDefault(type => type.FullName == "Cpp2ILInjected.NativeReferenceStorage");
        if (storage == null)
        {
            storage = new TypeDefinition("Cpp2ILInjected", "NativeReferenceStorage",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, storageModule.CorLibTypeFactory.Object.Type);
            storageModule.TopLevelTypes.Add(storage);
        }
        RestoreNullReferenceApi(storage, report);
        RestoreReferenceArithmeticApis(storage, report);
        var writableSignature = MethodSignature.CreateStatic(argument, 1, [argument]);
        if (storage.Methods.Any(method => method.Name == "WritableReference" && SignatureComparer.Default.Equals(method.Signature, writableSignature))) return;
        var writable = new MethodDefinition("WritableReference", MethodAttributes.Public | MethodAttributes.Static, writableSignature);
        writable.GenericParameters.Add(new GenericParameter("T"));
        var parameter = new ParameterDefinition(1, "source", ParameterAttributes.In);
        var readonlyAttribute = modules.Single(module => module.Assembly!.Name == "mscorlib").GetAllTypes()
            .Single(type => type.FullName == "System.Runtime.CompilerServices.IsReadOnlyAttribute");
        parameter.CustomAttributes.Add(new CustomAttribute(storageModule.DefaultImporter.ImportMethod(
            readonlyAttribute.Methods.Single(method => method.Name == ".ctor" && method.Signature!.ParameterTypes.Count == 0))));
        writable.ParameterDefinitions.Add(parameter);
        storage.Methods.Add(writable);
        writable.CilMethodBody = new CilMethodBody();
        writable.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        writable.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        report.Add($"{storageModule.Name}: {writable.FullName}: restored writable managed reference API");
    }

    internal static void RestoreReferenceArithmeticApis(TypeDefinition storage, List<string> report)
    {
        var factory = storage.DeclaringModule!.CorLibTypeFactory;
        var input = new GenericParameterSignature(GenericParameterType.Method, 0);
        var output = new GenericParameterSignature(GenericParameterType.Method, 1);
        Add("Reinterpret", MethodSignature.CreateStatic(output.MakeByReferenceType(), 2, [input.MakeByReferenceType()]),
            [CilOpCodes.Ldarg_0, CilOpCodes.Ret]);
        foreach (var name in new[] { "Add", "Subtract", "AddByteOffset" })
        {
            var signature = MethodSignature.CreateStatic(input.MakeByReferenceType(), 1, [input.MakeByReferenceType(), factory.IntPtr]);
            var method = Add(name, signature, []);
            if (method == null) continue;
            var il = method.CilMethodBody!.Instructions;
            il.Add(CilOpCodes.Ldarg_0);
            il.Add(CilOpCodes.Ldarg_1);
            if (name != "AddByteOffset")
            {
                il.Add(CilOpCodes.Sizeof, input.ToTypeDefOrRef());
                il.Add(CilOpCodes.Conv_I);
                il.Add(CilOpCodes.Mul);
            }
            il.Add(name == "Subtract" ? CilOpCodes.Sub : CilOpCodes.Add);
            il.Add(CilOpCodes.Ret);
        }

        MethodDefinition? Add(string name, MethodSignature signature, CilOpCode[] instructions)
        {
            if (storage.Methods.Any(method => method.Name == name && SignatureComparer.Default.Equals(method.Signature, signature))) return null;
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, signature);
            for (var i = 0; i < signature.GenericParameterCount; i++) method.GenericParameters.Add(new GenericParameter(i == 0 ? "TFrom" : "TTo"));
            storage.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody();
            foreach (var instruction in instructions) method.CilMethodBody.Instructions.Add(instruction);
            report.Add($"{storage.DeclaringModule.Name}: {method.FullName}: restored managed reference arithmetic API");
            return method;
        }
    }

    internal static MethodDefinition RestoreNullReferenceApi(TypeDefinition storage, List<string> report)
    {
        var signature = MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0).MakeByReferenceType(), 1, []);
        var existing = storage.Methods.FirstOrDefault(method => method.Name == "NullReference" && SignatureComparer.Default.Equals(method.Signature, signature));
        if (existing != null) return existing;
        var method = new MethodDefinition("NullReference", MethodAttributes.Public | MethodAttributes.Static, signature);
        method.GenericParameters.Add(new GenericParameter("T"));
        storage.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody();
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_0);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Conv_U);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        report.Add($"{storage.DeclaringModule!.Name}: {method.FullName}: restored null managed reference API");
        return method;
    }

    private static void RestoreCompilerAttributes(ModuleDefinition corlib, List<string> report)
    {
        using var stream = typeof(CSharpMetadataRestorer).Assembly.GetManifestResourceStream("Cpp2IL.Core.Framework.mscorlib.dll")!;
        var framework = ModuleDefinition.FromStream(stream);
        var existing = new HashSet<string>(corlib.GetAllTypes().Select(t => t.FullName));
        var existingTypes = corlib.GetAllTypes().ToDictionary(t => t.FullName);
        var cloner = new MemberCloner(corlib, ctx => new CorlibReferenceImporter(ctx, existingTypes));
        foreach (var type in framework.TopLevelTypes)
        {
            var isAttribute = type.Name!.ToString().EndsWith("Attribute", StringComparison.Ordinal)
                              && type.Namespace!.ToString().StartsWith("System", StringComparison.Ordinal);
            var isCompilerEnum = type.FullName == "System.AttributeTargets" || type.BaseType?.FullName == "System.Enum"
                                 && type.Namespace is not null
                                 && (type.Namespace == "System.Runtime.InteropServices" || type.Namespace == "System.Reflection"
                                     || type.Namespace == "System.Runtime.CompilerServices");
            if (!existing.Contains(type.FullName) && (isAttribute || isCompilerEnum))
            {
                cloner.Include(type);
                report.Add($"{corlib.Name}: {type.FullName}: restored compiler metadata type from framework reference assembly");
            }
        }
        foreach (var type in cloner.Clone().ClonedTopLevelTypes)
        {
            // Reference-assembly security annotations can mention types stripped from
            // Unity's corlib. They do not affect the compiler metadata being restored.
            foreach (var attribute in type.CustomAttributes.Where(a => a.Constructor?.DeclaringType?.FullName != "System.AttributeUsageAttribute").ToList())
                type.CustomAttributes.Remove(attribute);
            type.SecurityDeclarations.Clear();
            foreach (var method in type.Methods)
            {
                method.CustomAttributes.Clear();
                method.SecurityDeclarations.Clear();
                foreach (var parameter in method.ParameterDefinitions)
                    parameter.CustomAttributes.Clear();
            }
            foreach (var field in type.Fields)
                field.CustomAttributes.Clear();
            foreach (var property in type.Properties)
                property.CustomAttributes.Clear();
            corlib.TopLevelTypes.Add(type);
        }
        // Cloning can leave an unused self-reference from an annotation. A corlib
        // must have no assembly references for C# to recognize its primitives.
        corlib.AssemblyReferences.Clear();
        // Unity can preserve an attribute type but strip its own AttributeUsage.
        // Copy those constraints as well, including AllowMultiple for friend assemblies.
        var targetTypes = corlib.GetAllTypes().ToDictionary(t => t.FullName);
        var importer = new CorlibReferenceImporter(new MemberCloneContext(corlib), targetTypes);
        // Recovery emits this standard CLR API for native class-init guards.
        // IL2CPP may strip its declaration even though the rebuilt source needs
        // to compile against it. Restore only its framework reference metadata.
        var runtimeHelpers = framework.GetAllTypes().Single(t => t.FullName == "System.Runtime.CompilerServices.RuntimeHelpers");
        if (!targetTypes.TryGetValue(runtimeHelpers.FullName, out var targetHelpers))
        {
            targetHelpers = new TypeDefinition(runtimeHelpers.Namespace, runtimeHelpers.Name, runtimeHelpers.Attributes, corlib.CorLibTypeFactory.Object.Type);
            corlib.TopLevelTypes.Add(targetHelpers);
            targetTypes.Add(targetHelpers.FullName, targetHelpers);
        }
        foreach (var sourceMethod in runtimeHelpers.Methods.Where(m => m.Name == "RunClassConstructor" && m.IsPublic && m.IsStatic
                     && m.Signature!.ParameterTypes.Count == 1 && m.Signature.ParameterTypes[0].FullName == "System.RuntimeTypeHandle"))
        {
            var signature = importer.ImportMethodSignature(sourceMethod.Signature!);
            if (targetHelpers.Methods.Any(m => m.Name == sourceMethod.Name && SignatureComparer.Default.Equals(m.Signature, signature))) continue;
            var methodCloner = new MemberCloner(corlib, context => new CorlibReferenceImporter(context, targetTypes));
            methodCloner.Include(sourceMethod);
            var restored = methodCloner.Clone().GetClonedMember(sourceMethod);
            restored.CustomAttributes.Clear();
            restored.SecurityDeclarations.Clear();
            targetHelpers.Methods.Add(restored);
            report.Add($"{corlib.Name}: {restored.FullName}: restored framework API reference for class initialization");
        }
        foreach (var sourceType in framework.TopLevelTypes)
        {
            if (!targetTypes.TryGetValue(sourceType.FullName, out var targetType))
                continue;
            foreach (var sourceField in sourceType.Fields.Where(f => f.IsLiteral && f.Constant != null))
            {
                if (targetType.Fields.Any(f => f.Name == sourceField.Name))
                    continue;
                var field = new FieldDefinition(sourceField.Name, sourceField.Attributes, importer.ImportFieldSignature(sourceField.Signature!))
                {
                    Constant = new Constant(sourceField.Constant!.Type, sourceField.Constant.Value!)
                };
                targetType.Fields.Add(field);
                report.Add($"{corlib.Name}: {targetType.FullName}.{field.Name}: restored framework constant");
            }
        }
        var targetsType = new TypeDefOrRefSignature(targetTypes["System.AttributeTargets"], true);
        var usageConstructor = targetTypes["System.AttributeUsageAttribute"].Methods
            .First(m => m.Name == ".ctor" && m.Signature!.ParameterTypes.Count == 1);
        foreach (var sourceType in framework.TopLevelTypes)
        {
            var usage = sourceType.CustomAttributes.FirstOrDefault(a => a.Constructor?.DeclaringType?.FullName == "System.AttributeUsageAttribute");
            if (usage == null || !targetTypes.TryGetValue(sourceType.FullName, out var targetType))
                continue;
            if (targetType.CustomAttributes.Any(a => a.Constructor?.DeclaringType?.FullName == "System.AttributeUsageAttribute"))
                continue;
            var signature = new CustomAttributeSignature(
                [new CustomAttributeArgument(targetsType, usage.Signature!.FixedArguments[0].Element)],
                usage.Signature.NamedArguments.Select(a => new CustomAttributeNamedArgument(a.MemberType, a.MemberName,
                    corlib.CorLibTypeFactory.Boolean, new CustomAttributeArgument(corlib.CorLibTypeFactory.Boolean, a.Argument.Element))));
            targetType.CustomAttributes.Add(new CustomAttribute(usageConstructor, signature));
        }
    }

    private sealed class CorlibReferenceImporter(MemberCloneContext context, Dictionary<string, TypeDefinition> existingTypes)
        : CloneContextAwareReferenceImporter(context)
    {
        protected override ITypeDefOrRef ImportType(TypeDefinition type)
        {
            if (existingTypes.TryGetValue(type.FullName, out var existing))
                return existing;
            if (type.DeclaringModule?.Assembly?.Name == "mscorlib")
                return new TypeReference(TargetModule, type.DeclaringType == null ? TargetModule : (IResolutionScope)ImportType(type.DeclaringType), type.Namespace, type.Name);
            return base.ImportType(type);
        }

        protected override ITypeDefOrRef ImportType(TypeReference type)
        {
            if (existingTypes.TryGetValue(type.FullName, out var existing))
                return existing;
            if (type.ContextModule?.Assembly?.Name == "mscorlib")
                return new TypeReference(TargetModule, type.Scope is TypeReference parent ? (IResolutionScope)ImportType(parent) : TargetModule, type.Namespace, type.Name);
            return base.ImportType(type);
        }
    }

    private static void RepairMethodTermination(MethodDefinition method, List<string> report)
    {
        if (method.CilMethodBody is not { } body || body.Instructions.Count == 0)
            return;
        var instructions = body.Instructions;
        body.ComputeMaxStackOnBuild = false;
        if (instructions[^1].OpCode.FlowControl is not CilFlowControl.Return and not CilFlowControl.Throw and not CilFlowControl.Branch)
        {
            instructions.Add(CilOpCodes.Ldnull);
            instructions.Add(CilOpCodes.Throw);
            report.Add($"{method.DeclaringModule!.Name}: {method.FullName}: invalid fall-through past end of recovered IL replaced with throw");
        }
        if (body.MaxStack == 0)
        {
            body.ComputeMaxStackOnBuild = false;
            body.MaxStack = Math.Min(ushort.MaxValue, instructions.Count);
        }
    }

    private static void RestoreImplicitConstructor(TypeDefinition type, List<string> report)
    {
        if (type.Name == "<Module>" || type.IsInterface || (type.IsAbstract && type.IsSealed)
            || type.BaseType?.FullName is "System.ValueType" or "System.Enum" or "System.MulticastDelegate" or "System.Delegate"
            || type.Methods.Any(m => m.Name == ".ctor"))
            return;

        var module = type.DeclaringModule!;
        var constructor = new MethodDefinition(".ctor",
            (type.IsAbstract ? MethodAttributes.Family : MethodAttributes.Public) | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        type.Methods.Add(constructor);
        constructor.CilMethodBody = new CilMethodBody();
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull);
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
        report.Add($"{module.Name}: {type.FullName}: restored stripped implicit constructor with throwing body");
    }

    private static void AddStringAttribute(ModuleDefinition module, IList<CustomAttribute> attributes, string ns, string name, string value)
    {
        var factory = module.CorLibTypeFactory;
        var constructor = factory.CorLibScope.CreateTypeReference(ns, name)
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(factory.Void, [factory.String]));
        attributes.Add(new CustomAttribute(constructor,
            new CustomAttributeSignature(new CustomAttributeArgument(factory.String, value))));
    }

    private static void AddComplementaryEqualityOperators(TypeDefinition type, Dictionary<string, TypeDefinition> types, List<string> report)
    {
        foreach (var method in type.Methods.ToList())
        {
            var partnerName = method.Name?.ToString() switch
            {
                "op_Equality" => "op_Inequality",
                "op_Inequality" => "op_Equality",
                "op_LessThan" => "op_GreaterThan",
                "op_GreaterThan" => "op_LessThan",
                "op_LessThanOrEqual" => "op_GreaterThanOrEqual",
                "op_GreaterThanOrEqual" => "op_LessThanOrEqual",
                _ => null,
            };
            var signature = method.Signature;
            if (partnerName == null || !method.IsStatic || signature == null || signature.ParameterTypes.Count != 2
                || type.Methods.Any(m => m.Name == partnerName && SignatureComparer.Default.Equals(m.Signature, signature)))
                continue;

            var equality = method.Name!.ToString() is "op_Equality" or "op_Inequality";
            MethodDefinition? target = method;
            MethodDefinition? negate = null;
            if (equality && signature.ReturnType.ElementType != ElementType.Boolean)
            {
                if (!types.TryGetValue(signature.ReturnType.FullName, out var resultType)) continue;
                negate = resultType.Methods.FirstOrDefault(m => m.Name == "op_LogicalNot" && m.Signature!.ParameterTypes.Count == 1
                    && SignatureComparer.Default.Equals(m.Signature.ParameterTypes[0], signature.ReturnType)
                    && SignatureComparer.Default.Equals(m.Signature.ReturnType, signature.ReturnType));
                if (negate == null) continue;
            }
            if (!equality)
            {
                target = type.Methods.FirstOrDefault(m => m.Name == method.Name && m.Signature!.ParameterTypes.Count == 2
                    && SignatureComparer.Default.Equals(m.Signature.ParameterTypes[0], signature.ParameterTypes[1])
                    && SignatureComparer.Default.Equals(m.Signature.ParameterTypes[1], signature.ParameterTypes[0])
                    && SignatureComparer.Default.Equals(m.Signature.ReturnType, signature.ReturnType));
                if (target == null) continue;
            }

            var complement = new MethodDefinition(partnerName, method.Attributes, signature);
            type.Methods.Add(complement);
            complement.CilMethodBody = new CilMethodBody();
            var instructions = complement.CilMethodBody.Instructions;
            instructions.Add(equality ? CilOpCodes.Ldarg_0 : CilOpCodes.Ldarg_1);
            instructions.Add(equality ? CilOpCodes.Ldarg_1 : CilOpCodes.Ldarg_0);
            instructions.Add(CilOpCodes.Call, target);
            if (negate != null)
                instructions.Add(CilOpCodes.Call, negate);
            else if (equality)
            {
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Ceq);
            }
            instructions.Add(CilOpCodes.Ret);
            report.Add($"{type.DeclaringModule!.Name}: {type.FullName}: inferred {partnerName} using {(equality ? "negation" : "reversed operands")} of {method.Name}");
        }
    }
}
