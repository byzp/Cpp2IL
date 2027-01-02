using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Utils;

// ILSpy represents partial pointer-field stores as Unsafe.As<TPointer, TBits>,
// but C# forbids pointer generic arguments. Retain the exact managed address
// and store opcode in a nongeneric reference-image bridge instead.
internal static class CSharpPointerFieldWrites
{
    internal const string HelperType = "Cpp2ILInjected.NativePointerFieldWrites";
    private static readonly Regex Name = new("^Cpp2IL_WritePrivateField_[0-9A-F]{8}_[A-Za-z0-9]+(?:_[1-9][0-9]*)?$", RegexOptions.CultureInvariant);

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, List<string> report)
    {
        foreach (var module in modules.Where(module => module != storage && !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)))
        foreach (var owner in module.GetAllTypes().Where(type => type.BaseType?.FullName == "System.ValueType" && type.GenericParameters.Count == 0
                     && !type.Methods.Any(method => method.Name == ".cctor")))
        foreach (var method in owner.Methods)
        {
            if (method.Name is not { } name || !name.ToString().StartsWith("Cpp2IL_WritePrivateField_", StringComparison.Ordinal) || !Name.IsMatch(name)
                || !method.IsPublic || !method.IsStatic || method.IsSpecialName || method.IsRuntimeSpecialName
                || (method.ImplAttributes & MethodImplAttributes.Synchronized) != 0
                || method.Signature is not { HasThis: false, GenericParameterCount: 0, ReturnType.ElementType: ElementType.Void,
                    ParameterTypes: [ByReferenceTypeSignature receiver, var value] } signature
                || signature.CallingConvention != CallingConventionAttributes.Default
                || !SignatureComparer.Default.Equals(receiver.BaseType, owner.ToTypeSignature())
                || method.CilMethodBody is not { ExceptionHandlers.Count: 0, LocalVariables.Count: 0 } body) continue;
            var il = body.Instructions;
            if (il.Count != 5 || il[0].OpCode != CilOpCodes.Ldarg_0 || il[1].OpCode != CilOpCodes.Ldflda
                || il[1].Operand is not FieldDefinition { IsStatic: false, IsInitOnly: false, IsLiteral: false,
                    Signature.FieldType: PointerTypeSignature pointer } field || field.DeclaringType != owner
                || !Closed(pointer) || il[2].OpCode != CilOpCodes.Ldarg_1 || il[4].OpCode != CilOpCodes.Ret) continue;
            var expected = il[3].OpCode.Code switch
            {
                CilCode.Stind_I1 => ElementType.U1, CilCode.Stind_I2 => ElementType.U2,
                CilCode.Stind_I4 => ElementType.U4, CilCode.Stind_I8 => ElementType.U8, _ => ElementType.Void,
            };
            if (expected == ElementType.Void || value.ElementType != expected) continue;

            var helper = storage.GetAllTypes().SingleOrDefault(type => type.FullName == HelperType);
            if (helper == null)
            {
                helper = new TypeDefinition("Cpp2ILInjected", "NativePointerFieldWrites", TypeAttributes.Public | TypeAttributes.Abstract
                    | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, storage.CorLibTypeFactory.Object.Type);
                storage.TopLevelTypes.Add(helper);
            }
            if (!helper.IsBeforeFieldInit || helper.GenericParameters.Count != 0 || helper.Fields.Count != 0
                || helper.Methods.Any(candidate => candidate.Name == ".cctor")) continue;
            var bridgeSignature = MethodSignature.CreateStatic(storage.CorLibTypeFactory.Void,
                [storage.DefaultImporter.ImportTypeSignature(pointer.MakeByReferenceType()), storage.DefaultImporter.ImportTypeSignature(value)]);
            var bridge = helper.Methods.SingleOrDefault(candidate => SignatureComparer.Default.Equals(candidate.Signature, bridgeSignature));
            if (bridge != null && (!bridge.IsPublic || !bridge.IsStatic || (bridge.ImplAttributes & MethodImplAttributes.Synchronized) != 0
                || bridge.CilMethodBody is not { ExceptionHandlers.Count: 0, LocalVariables.Count: 0 } existing
                || existing.Instructions.Count != 4 || existing.Instructions[0].OpCode != CilOpCodes.Ldarg_0
                || existing.Instructions[1].OpCode != CilOpCodes.Ldarg_1 || existing.Instructions[2].OpCode != il[3].OpCode
                || existing.Instructions[3].OpCode != CilOpCodes.Ret)) continue;
            if (bridge == null)
            {
                bridge = new MethodDefinition("Write_" + helper.Methods.Count, MethodAttributes.Public | MethodAttributes.Static, bridgeSignature);
                helper.Methods.Add(bridge);
                bridge.ParameterDefinitions.Add(new ParameterDefinition(1, "storage", 0));
                bridge.ParameterDefinitions.Add(new ParameterDefinition(2, "bits", 0));
                bridge.CilMethodBody = new CilMethodBody();
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
                bridge.CilMethodBody.Instructions.Add(il[3].OpCode);
                bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            }
            il[3].OpCode = CilOpCodes.Call;
            il[3].Operand = module.DefaultImporter.ImportMethod(bridge);
            report.Add($"{module.Name}: {method.FullName}: retained typed pointer-field store in a CIL bridge");
        }
    }

    private static bool Closed(TypeSignature type) => type switch
    {
        GenericParameterSignature => false,
        GenericInstanceTypeSignature generic => generic.TypeArguments.All(Closed),
        TypeSpecificationSignature specification => Closed(specification.BaseType),
        _ => true,
    };
}
