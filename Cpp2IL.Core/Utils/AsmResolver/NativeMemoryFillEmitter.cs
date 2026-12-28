using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils.AsmResolver;

internal static class NativeMemoryFillEmitter
{
    private static readonly ConditionalWeakTable<ModuleDefinition, MethodDefinition> Installed = new();

    internal static void Prepare(ModuleDefinition module)
    {
        lock (module)
        {
            if (Installed.TryGetValue(module, out _)) return;
            if (module.TopLevelTypes.Any(type => type.FullName == "Cpp2ILInjected.NativeMemoryFill"))
                throw new DecompilerException("The native memory fill helper already exists");
            var type = new TypeDefinition("Cpp2ILInjected", "NativeMemoryFill", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed,
                module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
            var method = new MethodDefinition("FillBytes", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                    [module.CorLibTypeFactory.Byte.MakeByReferenceType(), module.CorLibTypeFactory.Byte, module.CorLibTypeFactory.UInt64]));
            type.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
            var index = new CilLocalVariable(module.CorLibTypeFactory.UInt64); method.CilMethodBody.LocalVariables.Add(index);
            var il = method.CilMethodBody.Instructions;
            var check = new CilInstruction(CilOpCodes.Ldloc, index); var done = new CilInstruction(CilOpCodes.Ret);
            il.Add(CilOpCodes.Ldc_I8, 0L); il.Add(CilOpCodes.Stloc, index); il.Add(check);
            il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Bge_Un, done.CreateLabel());
            // Keep the base as a managed reference across the loop's GC polls.
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldloc, index); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stind_I1);
            il.Add(CilOpCodes.Ldloc, index); il.Add(CilOpCodes.Ldc_I8, 1L); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, index);
            il.Add(CilOpCodes.Br, check.CreateLabel()); il.Add(done);
            Installed.Add(module, method);
        }
    }

    internal static MethodDefinition GetPrepared(ModuleDefinition module) => Installed.TryGetValue(module, out var method) ? method
        : throw new DecompilerException("Native memory fill helper was not prepared before metadata collection");
}
