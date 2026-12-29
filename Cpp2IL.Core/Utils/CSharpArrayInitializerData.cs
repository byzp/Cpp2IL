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
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storageModule, List<string> report)
    {
        var candidates = modules.Where(module => module != storageModule).SelectMany(module => module.GetAllTypes())
            .Where(type => type.Name == "<PrivateImplementationDetails>" && type.DeclaringType == null
                && type.IsSealed && type.GenericParameters.Count == 0 && !type.Methods.Any(method => method.Name == ".cctor"))
            .SelectMany(type => type.Fields)
            .Where(field => field.IsStatic && field.IsInitOnly && field.HasFieldRva && field.FieldRva is IReadableSegment)
            .ToDictionary(field => field, _ => new List<(ModuleDefinition Module, CilInstruction Instruction)>());
        if (candidates.Count == 0) return;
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
                if (instruction.Operand is not IFieldDescriptor operand || !byName.TryGetValue(operand.FullName, out var fields)) continue;
                foreach (var field in fields)
                {
                    if (!SignatureComparer.Default.Equals(operand, field)) continue;
                    if (instruction.OpCode != CilOpCodes.Ldtoken || index + 1 == instructions.Count
                        || !IsInitializeArray(instructions[index + 1], module)) rejected.Add(field);
                    else candidates[field].Add((module, instruction));
                }
            }
        }
        TypeDefinition? storage = null;
        var handles = new Dictionary<string, (MethodDefinition Method, byte[] Data)>();
        foreach (var pair in candidates)
        {
            if (rejected.Contains(pair.Key) || pair.Value.Count == 0) continue;
            if (!HasExactDataSize(pair.Key)) continue;
            var data = ((IReadableSegment)pair.Key.FieldRva!).ToArray();
            if (data.Length == 0) continue;
            storage ??= GetStorage(storageModule);
            using var sha = SHA256.Create();
            var identity = BitConverter.ToString(sha.ComputeHash(data)).Replace("-", "");
            if (!handles.TryGetValue(identity, out var entry))
            {
                entry = (AddData(storageModule, storage, identity, data), data);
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
            report.Add($"{pair.Key.DeclaringModule!.Name}: {pair.Key.FullName}: preserved {pair.Value.Count} array initializer tokens with {data.Length} bytes in a reference DLL");
        }
    }

    private static bool HasExactDataSize(FieldDefinition field)
    {
        var size = field.FieldRva!.GetPhysicalSize();
        if (field.Signature?.FieldType is CorLibTypeSignature primitive)
            return size == (primitive.ElementType switch
            {
                ElementType.Boolean or ElementType.I1 or ElementType.U1 => 1u,
                ElementType.Char or ElementType.I2 or ElementType.U2 => 2u,
                ElementType.I4 or ElementType.U4 or ElementType.R4 => 4u,
                ElementType.I8 or ElementType.U8 or ElementType.R8 => 8u,
                _ => 0u,
            });
        return field.Signature?.FieldType is TypeDefOrRefSignature { IsValueType: true, Type: TypeDefinition type }
            && type.IsExplicitLayout && type.Fields.Count == 0 && type.GenericParameters.Count == 0
            && type.ClassLayout?.ClassSize == size
            && SignatureComparer.Default.Equals(type.BaseType,
                field.DeclaringModule!.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
    }

    private static bool IsInitializeArray(CilInstruction instruction, ModuleDefinition module)
        => instruction.OpCode == CilOpCodes.Call
            && instruction.Operand is IMethodDescriptor { Name: { } name, Signature: { } signature, DeclaringType: { } owner }
            && name == "InitializeArray" && !signature.HasThis && signature.GenericParameterCount == 0
            && signature.ReturnType.FullName == "System.Void"
            && signature.ParameterTypes.Count == 2 && signature.ParameterTypes[0].FullName == "System.Array"
            && signature.ParameterTypes[1].FullName == "System.RuntimeFieldHandle"
            && SignatureComparer.Default.Equals(owner,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers"));

    private static TypeDefinition GetStorage(ModuleDefinition module)
    {
        if (module.GetAllTypes().Any(type => type.FullName == "Cpp2ILInjected.NativeArrayData"))
            throw new InvalidOperationException("Array initializer reference type already exists.");
        var storage = new TypeDefinition("Cpp2ILInjected", "NativeArrayData",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit,
            module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(storage);
        return storage;
    }

    private static MethodDefinition AddData(ModuleDefinition module, TypeDefinition storage, string identity, byte[] data)
    {
        var sizeName = "Bytes_" + data.Length;
        var sizeType = storage.NestedTypes.FirstOrDefault(type => type.Name == sizeName);
        if (sizeType == null)
        {
            sizeType = new TypeDefinition("", sizeName, TypeAttributes.NestedPrivate | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"))
            { ClassLayout = new ClassLayout(1, (uint)data.Length) };
            storage.NestedTypes.Add(sizeType);
        }
        var field = new FieldDefinition("Data_" + identity, FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRva,
            sizeType.ToTypeSignature(true)) { FieldRva = new DataSegment(data) };
        storage.Fields.Add(field);
        var handle = new MethodDefinition("Handle_" + identity, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeFieldHandle").ToTypeSignature(true)));
        storage.Methods.Add(handle);
        handle.CilMethodBody = new CilMethodBody();
        handle.CilMethodBody.Instructions.Add(CilOpCodes.Ldtoken, field);
        handle.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        return handle;
    }
}
