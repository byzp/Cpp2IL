using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils.AsmResolver;

// Framework assemblies remain reference images. Exact symbolic field access
// can read or assign their ordinary reference-object fields without adding
// members to those assemblies or exposing an interior pointer.
internal static class FrameworkReferenceFieldEmitter
{
    private static readonly ConditionalWeakTable<ModuleDefinition, Methods> Installed = new();
    private sealed record Methods(MethodDefinition Read, MethodDefinition Write);

    internal static void Prepare(ModuleDefinition module)
    {
        lock (module)
        {
            if (Installed.TryGetValue(module, out _)) return;
            if (module.TopLevelTypes.Any(type => type.FullName == "Cpp2ILInjected.FrameworkReferenceFields"))
                throw new DecompilerException("The framework reference field helper already exists");
            var factory = module.CorLibTypeFactory;
            var typeType = factory.CorLibScope.CreateTypeReference("System", "Type");
            var info = factory.CorLibScope.CreateTypeReference("System.Reflection", "FieldInfo");
            var flags = factory.CorLibScope.CreateTypeReference("System.Reflection", "BindingFlags");
            var type = new TypeDefinition("Cpp2ILInjected", "FrameworkReferenceFields",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, factory.Object.Type); module.TopLevelTypes.Add(type);
            var read = new MethodDefinition("Read", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(factory.Object, [factory.Object, typeType.ToTypeSignature(false), factory.String]));
            var write = new MethodDefinition("Write", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(factory.Void, [factory.Object, typeType.ToTypeSignature(false), factory.String, factory.Object]));
            type.Methods.Add(read); type.Methods.Add(write);
            foreach (var method in new[] { read, write })
            {
                method.CilMethodBody = new CilMethodBody(); var il = method.CilMethodBody.Instructions;
                var start = new CilInstruction(CilOpCodes.Ldarg_1);
                // A native field operation faults after evaluating its input
                // operands. Retain NullReferenceException, rather than the
                // reflection API's TargetException for a null instance.
                il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Brtrue, start.CreateLabel()); il.Add(CilOpCodes.Ldnull); il.Add(CilOpCodes.Throw);
                il.Add(start); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldc_I4, 0x36); // DeclaredOnly | Instance | Public | NonPublic
                il.Add(CilOpCodes.Callvirt, typeType.CreateMemberReference("GetField", MethodSignature.CreateInstance(info.ToTypeSignature(false),
                    [factory.String, flags.ToTypeSignature(true)])));
                il.Add(CilOpCodes.Ldarg_0);
                if (ReferenceEquals(method, write)) il.Add(CilOpCodes.Ldarg_3);
                il.Add(CilOpCodes.Callvirt, info.CreateMemberReference(ReferenceEquals(method, read) ? "GetValue" : "SetValue",
                    ReferenceEquals(method, read) ? MethodSignature.CreateInstance(factory.Object, [factory.Object])
                        : MethodSignature.CreateInstance(factory.Void, [factory.Object, factory.Object])));
                il.Add(CilOpCodes.Ret);
            }
            Installed.Add(module, new Methods(read, write));
        }
    }

    internal static MethodDefinition? GetPrepared(ModuleDefinition module, bool write) => Installed.TryGetValue(module, out var methods)
        ? write ? methods.Write : methods.Read : null;
}
