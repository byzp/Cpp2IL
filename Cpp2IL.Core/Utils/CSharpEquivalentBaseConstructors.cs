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

namespace Cpp2IL.Core.Utils;

// Native inlining can leave a derived constructor with its direct base's
// entire body. Call that exact base constructor once, retaining every effect.
internal static class CSharpEquivalentBaseConstructors
{
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, List<string> report)
    {
        var declarations = modules.SelectMany(module => module.GetAllTypes()).ToArray();
        var byName = declarations.ToLookup(type => type.FullName, StringComparer.Ordinal);
        var replacements = new List<(MethodDefinition Method, MethodDefinition Base)>();
        foreach (var owner in declarations)
        {
            if (owner.GenericParameters.Count != 0 || owner.BaseType == null || owner.IsInterface
                || CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringModule!.Assembly!.Name!)) continue;
            var parents = Resolve(owner.BaseType, byName);
            if (parents is not [var parent] || parent.GenericParameters.Count != 0 || parent.IsInterface
                || parent.Methods.Any(method => method.Name == ".cctor")
                || CsRecoveryOutputFormat.IsFrameworkAssembly(parent.DeclaringModule!.Assembly!.Name!)) continue;
            foreach (var method in owner.Methods.Where(Constructor))
            {
                // Existing direct base calls already have a C# initializer.
                // Native inlining can also remove a trivial ancestor call.
                // A parameterized constructor still needs its exact base call
                // expressed in C#, even when no ancestor call survives.
                var calls = method.CilMethodBody!.Instructions.Where(instruction => instruction.OpCode == CilOpCodes.Call
                    && instruction.Operand is IMethodDescriptor { Name: var name } && name == ".ctor")
                    .Select(instruction => (IMethodDescriptor)instruction.Operand!).ToArray();
                if (calls.Any(call => SignatureComparer.Default.Equals(call.DeclaringType, parent))
                    || method.Signature!.ParameterTypes.Count == 0
                    && !calls.Any(call => SignatureComparer.Default.Equals(call.DeclaringType, parent.BaseType))) continue;
                var matches = parent.Methods.Where(candidate => Constructor(candidate) && Accessible(candidate, method)
                    && SignatureComparer.Default.Equals(candidate.Signature, method.Signature) && Equivalent(method, candidate)
                    && ContextIndependent(candidate, byName, new HashSet<MethodDefinition>())).ToArray();
                if (matches is [var target]) replacements.Add((method, target));
            }
        }
        // Prove all bodies before rewriting any constructor in the hierarchy.
        foreach (var (method, target) in replacements)
        {
            var body = new CilMethodBody { InitializeLocals = true };
            body.Instructions.Add(CilOpCodes.Ldarg_0);
            foreach (var parameter in method.Parameters.Where(parameter => !ReferenceEquals(parameter, method.Parameters.ThisParameter)))
                body.Instructions.Add(CilOpCodes.Ldarg, parameter);
            body.Instructions.Add(CilOpCodes.Call, method.DeclaringModule!.DefaultImporter.ImportMethod(target));
            body.Instructions.Add(CilOpCodes.Ret); method.CilMethodBody = body;
            report.Add($"{method.DeclaringModule.Name}: {method.FullName}: restored exact equivalent direct base constructor call");
        }
    }

    private static bool Constructor(MethodDefinition method) => method.Name == ".ctor" && !method.IsStatic
        && !method.IsSynchronized
        && method.Signature is { HasThis: true, GenericParameterCount: 0 } signature
        && signature.CallingConvention == CallingConventionAttributes.Default
        && signature.ReturnType.ElementType == ElementType.Void
        && method.CilMethodBody is { ExceptionHandlers.Count: 0 };

    private static bool Accessible(MethodDefinition target, MethodDefinition caller) => target.IsPublic || target.IsFamily || target.IsFamilyOrAssembly
        || (target.IsAssembly || target.IsFamilyAndAssembly) && target.DeclaringModule!.Assembly == caller.DeclaringModule!.Assembly;

    internal static bool Equivalent(MethodDefinition left, MethodDefinition right)
    {
        if (left.CilMethodBody is not { } a || right.CilMethodBody is not { } b || a.InitializeLocals != b.InitializeLocals
            || a.ExceptionHandlers.Count != 0 || b.ExceptionHandlers.Count != 0 || a.Instructions.Count != b.Instructions.Count
            || a.Instructions.Count == 0 || !a.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Ret)) return false;
        for (var index = 0; index < a.Instructions.Count; index++)
        {
            var x = a.Instructions[index]; var y = b.Instructions[index];
            if (x.OpCode != y.OpCode || x.Operand is IMethodDescriptor { Name: var name } && name == "NoteDecompilerIssue") return false;
            if (!Operand(x.Operand, y.Operand)) return false;
            var local = x.OpCode.Code switch
            {
                CilCode.Ldloc_0 or CilCode.Stloc_0 => 0,
                CilCode.Ldloc_1 or CilCode.Stloc_1 => 1,
                CilCode.Ldloc_2 or CilCode.Stloc_2 => 2,
                CilCode.Ldloc_3 or CilCode.Stloc_3 => 3,
                _ => -1,
            };
            if (local >= 0 && (local >= a.LocalVariables.Count || local >= b.LocalVariables.Count
                || !SignatureComparer.Default.Equals(a.LocalVariables[local].VariableType, b.LocalVariables[local].VariableType))) return false;
        }
        return true;

        bool Operand(object? x, object? y)
        {
            if (x == null || y == null) return x == null && y == null;
            if (x is Parameter p && y is Parameter q) return p.MethodSignatureIndex == q.MethodSignatureIndex;
            if (x is CilLocalVariable pLocal && y is CilLocalVariable qLocal)
                return a.LocalVariables.IndexOf(pLocal) is var slot && slot >= 0 && slot == b.LocalVariables.IndexOf(qLocal)
                    && SignatureComparer.Default.Equals(pLocal.VariableType, qLocal.VariableType);
            if (x is ICilLabel pLabel && y is ICilLabel qLabel) return LabelIndex(a, pLabel) is var label && label >= 0 && label == LabelIndex(b, qLabel);
            if (x is IList<ICilLabel> pLabels && y is IList<ICilLabel> qLabels)
                return pLabels.Count == qLabels.Count && pLabels.Zip(qLabels, (p, q) => Operand(p, q)).All(equal => equal);
            if (x is IMethodDescriptor pMethod && y is IMethodDescriptor qMethod) return SignatureComparer.Default.Equals(pMethod, qMethod);
            if (x is IFieldDescriptor pField && y is IFieldDescriptor qField) return SignatureComparer.Default.Equals(pField, qField);
            if (x is ITypeDescriptor pType && y is ITypeDescriptor qType) return SignatureComparer.Default.Equals(pType, qType);
            return x.GetType() == y.GetType() && x.Equals(y);
        }
    }

    private static int LabelIndex(CilMethodBody body, ICilLabel label)
    {
        if (label is CilInstructionLabel { Instruction: { } instruction }) return body.Instructions.IndexOf(instruction);
        var offset = 0;
        for (var index = 0; index < body.Instructions.Count; index++)
        {
            if (offset == label.Offset) return index;
            offset += body.Instructions[index].Size;
        }
        return -1;
    }

    // Moving a complete body still adds a managed frame. Reject calls that
    // can observe their caller, including unresolved or virtual dispatch.
    private static TypeDefinition[] Resolve(ITypeDescriptor? type, ILookup<string, TypeDefinition> declarations)
        => type == null ? [] : declarations[type.FullName].Where(candidate => SignatureComparer.Default.Equals(type, candidate)).ToArray();

    private static bool KnownCoreType(ITypeDescriptor type)
        => type.FullName is "System.Object" or "System.Exception"
            && type.Scope?.GetAssembly()?.Name?.ToString() is "System.Private.CoreLib" or "mscorlib" or "System.Runtime";

    internal static bool ContextIndependent(MethodDefinition method, ILookup<string, TypeDefinition> declarations, HashSet<MethodDefinition> visited)
    {
        if (!visited.Add(method)) return true;
        if (method.CilMethodBody is not { } body || method.IsSynchronized) return false;
        for (var index = 0; index < body.Instructions.Count; index++)
        {
            var instruction = body.Instructions[index];
            if (instruction.OpCode.Code is CilCode.Calli or CilCode.Callvirt or CilCode.Jmp or CilCode.Ldftn or CilCode.Ldvirtftn or CilCode.Tailcall) return false;
            if (instruction.Operand is ITypeDescriptor type && instruction.OpCode == CilOpCodes.Ldtoken)
            {
                var matches = Resolve(type, declarations);
                // The standard Object/Exception initialization contract does
                // not inspect its caller. Recovered framework stubs are not
                // evidence about those original runtime implementations.
                if (!KnownCoreType(type) && matches is [var declaration])
                    foreach (var initializer in declaration.Methods.Where(candidate => candidate.Name == ".cctor"))
                        if (!ContextIndependent(initializer, declarations, visited)) return false;
            }
            if (instruction.Operand is IFieldDescriptor field && instruction.OpCode.Code is CilCode.Ldsfld or CilCode.Ldsflda or CilCode.Stsfld)
            {
                var owners = Resolve(field.DeclaringType, declarations);
                if (owners is not [var fieldOwner]) return false;
                foreach (var initializer in fieldOwner.Methods.Where(candidate => candidate.Name == ".cctor"))
                    if (!ContextIndependent(initializer, declarations, visited)) return false;
            }
            if (instruction.OpCode.Code is not (CilCode.Call or CilCode.Newobj)) continue;
            if (instruction.Operand is not IMethodDescriptor target) return false;
            var owner = Resolve(target.DeclaringType, declarations);
            var framework = owner is [var definition]
                ? CsRecoveryOutputFormat.IsFrameworkAssembly(definition.DeclaringModule!.Assembly!.Name!)
                : target.DeclaringType?.Scope?.GetAssembly()?.Name?.ToString() is "System.Private.CoreLib" or "mscorlib" or "System.Runtime";
            if (framework)
            {
                if (target.DeclaringType?.FullName == "System.Threading.Thread" && target.Name == "MemoryBarrier"
                    && target.Signature is { HasThis: false, ParameterTypes.Count: 0 }) continue;
                if (target.DeclaringType?.FullName == "System.Runtime.CompilerServices.RuntimeHelpers" && target.Name == "RunClassConstructor"
                    && target.Signature is { HasThis: false, ParameterTypes: [var handle] } && handle.FullName == "System.RuntimeTypeHandle")
                {
                    if (index == 0 || body.Instructions[index - 1].OpCode != CilOpCodes.Ldtoken
                        || body.Instructions[index - 1].Operand is not ITypeDescriptor initializedType
                        || Resolve(initializedType, declarations).Length != 1 && !KnownCoreType(initializedType)) return false;
                    continue;
                }
                if (target.Name == ".ctor" && target.Signature is { HasThis: true, GenericParameterCount: 0, ReturnType.ElementType: ElementType.Void } signature
                    && (target.DeclaringType?.FullName == "System.Object" && signature.ParameterTypes.Count == 0
                        || target.DeclaringType?.FullName == "System.Exception" && (signature.ParameterTypes.Count == 0
                            || signature.ParameterTypes is [var message] && message.ElementType == ElementType.String
                            || signature.ParameterTypes is [var text, var inner] && text.ElementType == ElementType.String && inner.FullName == "System.Exception"))) continue;
                return false;
            }
            if (owner is not [var localOwner]) return false;
            foreach (var initializer in localOwner.Methods.Where(candidate => candidate.Name == ".cctor"))
                if (!ContextIndependent(initializer, declarations, visited)) return false;
            var methods = localOwner.Methods.Where(candidate => SignatureComparer.Default.Equals(target, candidate)).ToArray();
            if (methods is not [var local] || !ContextIndependent(local, declarations, visited)) return false;
        }
        return true;
    }
}
