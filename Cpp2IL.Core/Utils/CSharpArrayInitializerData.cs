using System;
using System.Collections.Generic;
using System.Linq;
using System.Security.Cryptography;
using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils;

// C# cannot spell a field token when ILSpy cannot fold InitializeArray into an
// initializer. Keep the allocation and the framework call at their original
// locations. An independent reference DLL supplies a token for identical RVA
// data, without referring to the source compiler's hidden implementation type.
internal static class CSharpArrayInitializerData
{
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storageModule, List<string> report,
        IResolutionScope? originalCoreScope = null)
    {
        var coreScope = originalCoreScope ?? storageModule.CorLibTypeFactory.CorLibScope;
        var candidates = modules.Where(module => module != storageModule).SelectMany(module => module.GetAllTypes())
            .Where(type => type.Name == "<PrivateImplementationDetails>" && type.DeclaringType == null
                && type.IsSealed && type.GenericParameters.Count == 0 && !type.Methods.Any(method => method.Name == ".cctor"))
            .SelectMany(type => type.Fields)
            .Where(field => field.IsStatic && field.IsInitOnly && field.HasFieldRva && field.FieldRva is IReadableSegment)
            .ToDictionary(field => field, _ => new List<(ModuleDefinition Module, CilInstruction Instruction)>());
        if (candidates.Count == 0) return;
        var scalarReads = candidates.Keys.ToDictionary(field => field, _ => new List<(ModuleDefinition Module, CilInstruction Instruction)>());
        var scalarGetters = new Dictionary<MethodDefinition, FieldDefinition>();
        var getterCalls = new List<(ModuleDefinition Module, CilInstruction Instruction)>();
        var byName = candidates.Keys.GroupBy(field => field.FullName).ToDictionary(group => group.Key, group => group.ToArray());
        var rejected = new HashSet<FieldDefinition>();
        foreach (var module in modules)
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody is not { } body) continue;
            var instructions = body.Instructions;
            for (var index = 0; index < instructions.Count; index++)
            {
                var instruction = instructions[index];
                if (instruction.OpCode == CilOpCodes.Call && instruction.Operand is IMethodDescriptor { DeclaringType.Name: "<PrivateImplementationDetails>" })
                    getterCalls.Add((module, instruction));
                if (instruction.Operand is not IFieldDescriptor operand || !byName.TryGetValue(operand.FullName, out var fields)) continue;
                foreach (var field in fields)
                {
                    if (!SignatureComparer.Default.Equals(operand, field)) continue;
                    // An ordinary immutable primitive read observes the same
                    // typed bits. It does not expose the original data address.
                    if (instruction.OpCode == CilOpCodes.Ldsfld && field.Signature?.FieldType is CorLibTypeSignature primitive
                        && PrimitiveSize(primitive) != 0)
                    {
                        scalarReads[field].Add((module, instruction));
                        if (method.DeclaringType == field.DeclaringType && method.IsStatic && method.GenericParameters.Count == 0
                            && method.Signature is { HasThis: false, GenericParameterCount: 0, ParameterTypes.Count: 0 } signature
                            && SignatureComparer.Default.Equals(signature.ReturnType, field.Signature.FieldType)
                            && body.ExceptionHandlers.Count == 0 && instructions.Count == 2 && index == 0
                            && instructions[1].OpCode == CilOpCodes.Ret) scalarGetters[method] = field;
                        continue;
                    }
                    if (instruction.OpCode != CilOpCodes.Ldtoken || index + 1 == instructions.Count
                        || !IsInitializeArray(instructions[index + 1], coreScope)) rejected.Add(field);
                    else candidates[field].Add((module, instruction));
                }
            }
        }
        TypeDefinition? storage = null;
        var handles = new Dictionary<string, (MethodDefinition Method, byte[] Data)>();
        var readers = new Dictionary<(string Identity, ElementType Type), MethodDefinition>();
        var fieldReaders = new Dictionary<FieldDefinition, MethodDefinition>();
        foreach (var pair in candidates)
        {
            if (rejected.Contains(pair.Key) || pair.Value.Count == 0) continue;
            if (!HasExactDataSize(pair.Key, coreScope)) continue;
            var data = ((IReadableSegment)pair.Key.FieldRva!).ToArray();
            if (data.Length == 0) continue;
            storage ??= GetStorage(storageModule, coreScope);
            using var sha = SHA256.Create();
            var identity = BitConverter.ToString(sha.ComputeHash(data)).Replace("-", "");
            if (!handles.TryGetValue(identity, out var entry))
            {
                entry = (AddData(storageModule, storage, identity, data, coreScope), data);
                handles.Add(identity, entry);
            }
            else if (!data.SequenceEqual(entry.Data))
                throw new InvalidOperationException("Array initializer data hash collision.");
            foreach (var (module, instruction) in pair.Value)
            {
                // Retain the instruction object, including all branch/EH labels.
                instruction.OpCode = CilOpCodes.Call;
                instruction.Operand = module.DefaultImporter.ImportMethod(entry.Method);
            }
            if (scalarReads[pair.Key].Count != 0)
            {
                var primitive = (CorLibTypeSignature)pair.Key.Signature!.FieldType;
                var readerKey = (identity, primitive.ElementType);
                if (!readers.TryGetValue(readerKey, out var reader))
                {
                    reader = AddScalarReader(storageModule, storage, identity, data, primitive);
                    readers.Add(readerKey, reader);
                }
                fieldReaders.Add(pair.Key, reader);
                foreach (var (module, instruction) in scalarReads[pair.Key])
                {
                    instruction.OpCode = CilOpCodes.Call;
                    instruction.Operand = module.DefaultImporter.ImportMethod(reader);
                }
            }
            report.Add($"{pair.Key.DeclaringModule!.Name}: {pair.Key.FullName}: preserved {pair.Value.Count} array initializer tokens with {data.Length} bytes in a reference DLL");
        }
        var getterTargets = scalarGetters.Where(pair => fieldReaders.ContainsKey(pair.Value))
            .GroupBy(pair => pair.Key.FullName).ToDictionary(group => group.Key, group => group.ToArray());
        foreach (var (module, instruction) in getterCalls)
        {
            if (instruction.Operand is not IMethodDescriptor target || !getterTargets.TryGetValue(target.FullName, out var getters)) continue;
            foreach (var getter in getters)
                if (SignatureComparer.Default.Equals(target, getter.Key))
                {
                    instruction.Operand = module.DefaultImporter.ImportMethod(fieldReaders[getter.Value]);
                    break;
                }
        }
    }

    private static bool HasExactDataSize(FieldDefinition field, IResolutionScope scope)
    {
        var size = field.FieldRva!.GetPhysicalSize();
        if (field.Signature?.FieldType is CorLibTypeSignature primitive)
            return size == PrimitiveSize(primitive);
        return field.Signature?.FieldType is TypeDefOrRefSignature { IsValueType: true, Type: TypeDefinition type }
            && type.IsExplicitLayout && type.Fields.Count == 0 && type.GenericParameters.Count == 0
            && type.ClassLayout?.ClassSize == size
            && SignatureComparer.Default.Equals(type.BaseType,
                scope.CreateTypeReference("System", "ValueType"));
    }

    private static uint PrimitiveSize(CorLibTypeSignature primitive) => primitive.ElementType switch
    {
        ElementType.Boolean or ElementType.I1 or ElementType.U1 => 1u,
        ElementType.Char or ElementType.I2 or ElementType.U2 => 2u,
        ElementType.I4 or ElementType.U4 or ElementType.R4 => 4u,
        ElementType.I8 or ElementType.U8 or ElementType.R8 => 8u,
        _ => 0u,
    };

    private static MethodDefinition AddScalarReader(ModuleDefinition module, TypeDefinition storage, string identity, byte[] data, CorLibTypeSignature primitive)
    {
        var signature = module.DefaultImporter.ImportTypeSignature(primitive);
        var name = identity + "_" + primitive.ElementType;
        var field = new FieldDefinition("Scalar_" + name, FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRva,
            signature) { FieldRva = new DataSegment(data) };
        storage.Fields.Add(field);
        var reader = new MethodDefinition("Read_" + name, MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(signature));
        storage.Methods.Add(reader);
        reader.CilMethodBody = new CilMethodBody();
        reader.CilMethodBody.Instructions.Add(CilOpCodes.Ldsfld, field);
        reader.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        return reader;
    }

    private static bool IsInitializeArray(CilInstruction instruction, IResolutionScope scope)
        => instruction.OpCode == CilOpCodes.Call
            && instruction.Operand is IMethodDescriptor { Name: { } name, Signature: { } signature, DeclaringType: { } owner }
            && name == "InitializeArray" && !signature.HasThis && signature.GenericParameterCount == 0
            && signature.CallingConvention == CallingConventionAttributes.Default
            && signature.ReturnType.ElementType == ElementType.Void
            && signature.ParameterTypes.Count == 2
            && SignatureComparer.Default.Equals(signature.ParameterTypes[0], scope.CreateTypeReference("System", "Array").ToTypeSignature(false))
            && SignatureComparer.Default.Equals(signature.ParameterTypes[1], scope.CreateTypeReference("System", "RuntimeFieldHandle").ToTypeSignature(true))
            && SignatureComparer.Default.Equals(owner,
                scope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers"));

    private static TypeDefinition GetStorage(ModuleDefinition module, IResolutionScope scope)
    {
        if (module.GetAllTypes().Any(type => type.FullName == "Cpp2ILInjected.NativeArrayData"))
            throw new InvalidOperationException("Array initializer reference type already exists.");
        var storage = new TypeDefinition("Cpp2ILInjected", "NativeArrayData",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit,
            module.DefaultImporter.ImportType(scope.CreateTypeReference("System", "Object")));
        module.TopLevelTypes.Add(storage);
        return storage;
    }

    private static MethodDefinition AddData(ModuleDefinition module, TypeDefinition storage, string identity, byte[] data, IResolutionScope scope)
    {
        var sizeName = "Bytes_" + data.Length;
        var sizeType = storage.NestedTypes.FirstOrDefault(type => type.Name == sizeName);
        if (sizeType == null)
        {
            sizeType = new TypeDefinition("", sizeName, TypeAttributes.NestedPrivate | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout,
                module.DefaultImporter.ImportType(scope.CreateTypeReference("System", "ValueType")))
            { ClassLayout = new ClassLayout(1, (uint)data.Length) };
            storage.NestedTypes.Add(sizeType);
        }
        var field = new FieldDefinition("Data_" + identity, FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRva,
            sizeType.ToTypeSignature(true)) { FieldRva = new DataSegment(data) };
        storage.Fields.Add(field);
        var handle = new MethodDefinition("Handle_" + identity, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.DefaultImporter.ImportType(scope.CreateTypeReference("System", "RuntimeFieldHandle")).ToTypeSignature(true)));
        storage.Methods.Add(handle);
        handle.CilMethodBody = new CilMethodBody();
        handle.CilMethodBody.Instructions.Add(CilOpCodes.Ldtoken, field);
        handle.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        return handle;
    }
}
