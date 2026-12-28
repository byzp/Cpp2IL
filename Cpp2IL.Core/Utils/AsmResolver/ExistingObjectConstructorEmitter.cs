using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils.AsmResolver;

// C# cannot name a direct .ctor call on an already allocated object. Reflection's
// existing-target overload retains that object, including writes made before a
// constructor throws. Do not replace it with an allocation or move the call.
internal static class ExistingObjectConstructorEmitter
{
    private static readonly ConditionalWeakTable<ModuleDefinition, MethodDefinition> Installed = new();

    internal static void Prepare(ModuleDefinition module)
    {
        lock (module)
        {
            if (Installed.TryGetValue(module, out _)) return;
            if (module.TopLevelTypes.Any(type => type.FullName == "Cpp2ILInjected.ExistingObjectConstructor"))
                throw new DecompilerException("The existing-object constructor helper already exists");
            var factory = module.CorLibTypeFactory;
            var scope = factory.CorLibScope;
            var typeType = scope.CreateTypeReference("System", "Type");
            var binder = scope.CreateTypeReference("System.Reflection", "Binder");
            var flags = scope.CreateTypeReference("System.Reflection", "BindingFlags");
            var modifiers = scope.CreateTypeReference("System.Reflection", "ParameterModifier");
            var constructorInfo = scope.CreateTypeReference("System.Reflection", "ConstructorInfo");
            var culture = scope.CreateTypeReference("System.Globalization", "CultureInfo");
            var exception = scope.CreateTypeReference("System", "Exception");
            var dispatch = scope.CreateTypeReference("System.Runtime.ExceptionServices", "ExceptionDispatchInfo");
            var type = new TypeDefinition("Cpp2ILInjected", "ExistingObjectConstructor",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, factory.Object.Type);
            module.TopLevelTypes.Add(type);
            var method = new MethodDefinition("Invoke", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(factory.Void,
                    [factory.Object, typeType.ToTypeSignature(false), typeType.ToTypeSignature(false).MakeSzArrayType(), factory.Object.MakeSzArrayType()]));
            type.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody();
            var il = method.CilMethodBody.Instructions;
            var start = new CilInstruction(CilOpCodes.Ldarg_1);
            var handler = new CilInstruction(CilOpCodes.Callvirt, exception.CreateMemberReference("get_InnerException",
                MethodSignature.CreateInstance(exception.ToTypeSignature(false))));
            var done = new CilInstruction(CilOpCodes.Ret);
            il.Add(start);
            // Instance | Public | NonPublic | ExactBinding: use the declared
            // parameter types, never overload inference from boxed arguments.
            il.Add(CilOpCodes.Ldc_I4, 0x10034); il.Add(CilOpCodes.Ldnull); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldnull);
            il.Add(CilOpCodes.Callvirt, typeType.CreateMemberReference("GetConstructor", MethodSignature.CreateInstance(
                constructorInfo.ToTypeSignature(false), [flags.ToTypeSignature(true), binder.ToTypeSignature(false),
                typeType.ToTypeSignature(false).MakeSzArrayType(), modifiers.ToTypeSignature(true).MakeSzArrayType()])));
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4, 0x10000); il.Add(CilOpCodes.Ldnull); il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Ldnull);
            il.Add(CilOpCodes.Callvirt, constructorInfo.CreateMemberReference("Invoke", MethodSignature.CreateInstance(factory.Object,
                [factory.Object, flags.ToTypeSignature(true), binder.ToTypeSignature(false), factory.Object.MakeSzArrayType(), culture.ToTypeSignature(false)])));
            il.Add(CilOpCodes.Pop); il.Add(CilOpCodes.Leave, done.CreateLabel());
            il.Add(handler);
            il.Add(CilOpCodes.Call, dispatch.CreateMemberReference("Capture", MethodSignature.CreateStatic(dispatch.ToTypeSignature(false), [exception.ToTypeSignature(false)])));
            il.Add(CilOpCodes.Callvirt, dispatch.CreateMemberReference("Throw", MethodSignature.CreateInstance(factory.Void)));
            il.Add(CilOpCodes.Rethrow); il.Add(done);
            method.CilMethodBody.ExceptionHandlers.Add(new CilExceptionHandler
            {
                HandlerType = CilExceptionHandlerType.Exception,
                ExceptionType = scope.CreateTypeReference("System.Reflection", "TargetInvocationException"),
                TryStart = start.CreateLabel(), TryEnd = handler.CreateLabel(),
                HandlerStart = handler.CreateLabel(), HandlerEnd = done.CreateLabel(),
            });
            Installed.Add(module, method);
        }
    }

    internal static MethodDefinition? GetPrepared(ModuleDefinition module) => Installed.TryGetValue(module, out var method) ? method : null;
}
