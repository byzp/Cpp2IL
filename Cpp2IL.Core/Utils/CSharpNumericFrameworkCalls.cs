using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils;

// CoreCLR's mscorlib facade does not forward its internal Number type. Keep
// its original arguments and explicit initialization in a framework bridge;
// do not add GetInstance/provider fallback behavior to a direct numeric call.
internal static class CSharpNumericFrameworkCalls
{
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, ModuleDefinition storage, IList<string> report)
    {
        var plans = new List<(MethodDefinition Method, List<(CilInstruction Call, ElementType Value)> Calls,
            List<(CilInstruction Token, CilInstruction Call)> Initializers)>();
        foreach (var module in modules.Where(module => !CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!)
                     && module.Assembly.Name != "Cpp2IL.NativeReferences"))
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody is not { } body) continue;
            var calls = new List<(CilInstruction, ElementType)>(); var initializers = new List<(CilInstruction, CilInstruction)>();
            var invalid = false; var instructions = body.Instructions;
            foreach (var instruction in instructions)
            {
                if (instruction.Operand is IMethodDescriptor target && Number(target.DeclaringType))
                {
                    var value = target.Name == "FormatSingle" ? ElementType.R4 : target.Name == "FormatDouble" ? ElementType.R8 : ElementType.Void;
                    if (instruction.OpCode != CilOpCodes.Call || value == ElementType.Void
                        || target.Signature is not { HasThis: false, GenericParameterCount: 0, ReturnType.ElementType: ElementType.String,
                            ParameterTypes: [var number, var format, var info] } signature
                        || signature.CallingConvention != CallingConventionAttributes.Default || number.ElementType != value
                        || format.ElementType != ElementType.String || !Legacy(info, "System.Globalization.NumberFormatInfo")) { invalid = true; break; }
                    calls.Add((instruction, value));
                }
                else if (instruction.Operand is ITypeDescriptor type && Number(type))
                {
                    var index = instructions.IndexOf(instruction);
                    if (instruction.OpCode != CilOpCodes.Ldtoken || index + 1 >= instructions.Count
                        || instructions[index + 1] is not { OpCode.Code: CilCode.Call, Operand: IMethodDescriptor initializer }
                        || initializer.FullName != "System.Void System.Runtime.CompilerServices.RuntimeHelpers::RunClassConstructor(System.RuntimeTypeHandle)"
                        || !Legacy(initializer.DeclaringType, "System.Runtime.CompilerServices.RuntimeHelpers")
                        || !Legacy(initializer.Signature!.ParameterTypes[0], "System.RuntimeTypeHandle")
                        || Incoming(body, instructions[index + 1])) { invalid = true; break; }
                    initializers.Add((instruction, instructions[index + 1]));
                }
                else if (instruction.Operand is IFieldDescriptor field && Number(field.DeclaringType)) { invalid = true; break; }
            }
            if (!invalid && calls.Count != 0) plans.Add((method, calls, initializers));
        }
        if (plans.Count == 0) return;
        var hostNumber = typeof(float).Assembly.GetType("System.Number") ?? throw new InvalidOperationException("The source runtime has no numeric implementation type.");
        var formatMethod = hostNumber.GetMethods(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static).Single(method =>
            method.Name == "FormatFloat" && method.IsGenericMethodDefinition && method.GetGenericArguments().Length == 1
            && method.ReturnType == typeof(string) && method.GetParameters() is [var value, var format, var info]
            && value.ParameterType.IsGenericParameter && value.ParameterType.GenericParameterPosition == 0
            && format.ParameterType == typeof(string) && info.ParameterType == typeof(System.Globalization.NumberFormatInfo));
        const string name = "Cpp2ILInjected.NumericFrameworkCalls";
        if (storage.GetAllTypes().Any(type => type.FullName == name)) throw new InvalidOperationException("Numeric framework bridges already exist.");
        var owner = new TypeDefinition("Cpp2ILInjected", "NumericFrameworkCalls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
            storage.CorLibTypeFactory.Object.Type); storage.TopLevelTypes.Add(owner);
        FrameworkMethodAccessors.AllowAccess(storage, hostNumber.Assembly.GetName().Name!);
        var bridges = new Dictionary<ElementType, MethodDefinition>();
        foreach (var value in plans.SelectMany(plan => plan.Calls).Select(call => call.Value).Distinct())
        {
            var legacyInfo = plans.SelectMany(plan => plan.Calls).First(call => call.Value == value).Call.Operand as IMethodDescriptor;
            var valueType = value == ElementType.R4 ? storage.CorLibTypeFactory.Single : storage.CorLibTypeFactory.Double;
            var bridge = new MethodDefinition(value == ElementType.R4 ? "FormatSingle" : "FormatDouble", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(storage.CorLibTypeFactory.String, [valueType, storage.CorLibTypeFactory.String,
                    storage.DefaultImporter.ImportTypeSignature(legacyInfo!.Signature!.ParameterTypes[2])]));
            bridge.CilMethodBody = new CilMethodBody(); owner.Methods.Add(bridge);
            var il = bridge.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_2);
            il.Add(CilOpCodes.Call, ((IMethodDefOrRef)storage.DefaultImporter.ImportMethod(formatMethod)).MakeGenericInstanceMethod([valueType]));
            il.Add(CilOpCodes.Ret); bridges[value] = bridge;
        }
        var initialize = new MethodDefinition("Initialize", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(storage.CorLibTypeFactory.Void));
        owner.Methods.Add(initialize); initialize.CilMethodBody = new CilMethodBody();
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Ldtoken, storage.DefaultImporter.ImportType(hostNumber));
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Call, storage.DefaultImporter.ImportMethod(typeof(RuntimeHelpers).GetMethod("RunClassConstructor", [typeof(RuntimeTypeHandle)])!));
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        foreach (var plan in plans)
        {
            var module = plan.Method.DeclaringModule!;
            foreach (var (call, value) in plan.Calls) call.Operand = module.DefaultImporter.ImportMethod(bridges[value]);
            foreach (var (token, call) in plan.Initializers)
            {
                token.OpCode = CilOpCodes.Call; token.Operand = module.DefaultImporter.ImportMethod(initialize);
                call.OpCode = CilOpCodes.Nop; call.Operand = null;
            }
            report.Add($"{module.Name}: {plan.Method.FullName}: kept numeric arguments and initialization through the source runtime implementation");
        }
    }

    private static bool Number(ITypeDescriptor? type) => Legacy(type, "System.Number");

    private static bool Legacy(ITypeDescriptor? type, string name)
    {
        if (type is TypeDefOrRefSignature signature) type = signature.Type;
        if (type is not ITypeDefOrRef reference || type.FullName != name) return false;
        var scope = reference.Scope;
        while (scope is TypeReference parent) scope = parent.Scope;
        return scope is AssemblyReference assembly && assembly.Name == "mscorlib"
            || scope is ModuleDefinition module && module.Assembly?.Name == "mscorlib";
    }

    private static bool Incoming(CilMethodBody body, CilInstruction target)
    {
        foreach (var instruction in body.Instructions)
            if (instruction.Operand is ICilLabel label && label.Offset == target.Offset
                || instruction.Operand is IEnumerable<ICilLabel> labels && labels.Any(label => label.Offset == target.Offset)) return true;
        return body.ExceptionHandlers.Any(handler => new[] { handler.TryStart, handler.TryEnd, handler.HandlerStart, handler.HandlerEnd, handler.FilterStart }
            .Any(label => label?.Offset == target.Offset));
    }
}
