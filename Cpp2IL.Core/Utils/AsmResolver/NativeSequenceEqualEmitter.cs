using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Utils.AsmResolver;

internal static class NativeSequenceEqualEmitter
{
    private static readonly ConditionalWeakTable<ModuleDefinition, MethodDefinition> Installed = new();

    internal static void Prepare(ModuleDefinition module)
    {
        lock (module)
        {
            if (Installed.TryGetValue(module, out _)) return;
            if (module.TopLevelTypes.Any(type => type.FullName == "Cpp2ILInjected.NativeSequenceComparison"))
                throw new DecompilerException("The native sequence comparison helper already exists");
            var factory = module.CorLibTypeFactory;
            var owner = new TypeDefinition("Cpp2ILInjected", "NativeSequenceComparison", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed,
                factory.Object.Type); module.TopLevelTypes.Add(owner);
            var method = new MethodDefinition("SequenceEqual", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(factory.Boolean, [factory.Byte.MakeByReferenceType(), factory.Byte.MakeByReferenceType(), factory.UInt64]));
            owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
            var index = new CilLocalVariable(factory.UInt64); var last = new CilLocalVariable(factory.UInt64);
            method.CilMethodBody.LocalVariables.Add(index); method.CilMethodBody.LocalVariables.Add(last);
            var firstPin = new CilLocalVariable(factory.Byte.MakeByReferenceType().MakePinnedType());
            var secondPin = new CilLocalVariable(factory.Byte.MakeByReferenceType().MakePinnedType());
            var firstPointer = new CilLocalVariable(factory.Byte.MakePointerType());
            var secondPointer = new CilLocalVariable(factory.Byte.MakePointerType());
            var sameAddress = new CilLocalVariable(factory.Boolean);
            foreach (var local in new[] { firstPin, secondPin, firstPointer, secondPointer, sameAddress }) method.CilMethodBody.LocalVariables.Add(local);
            var il = method.CilMethodBody.Instructions;
            var yes = new CilInstruction(CilOpCodes.Ldc_I4_1); var no = new CilInstruction(CilOpCodes.Ldc_I4_0);
            var small = new CilInstruction(CilOpCodes.Ldloc, index); var words = new CilInstruction(CilOpCodes.Ldloc, index);
            var tail = new CilInstruction(CilOpCodes.Ldarg_0);
            // Pin only for the address comparison. A direct byref ceq becomes
            // Unsafe.AreSame in C#, which may be absent from the target core.
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Stloc, firstPin);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stloc, secondPin);
            il.Add(CilOpCodes.Ldloc, firstPin); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Stloc, firstPointer);
            il.Add(CilOpCodes.Ldloc, secondPin); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Stloc, secondPointer);
            il.Add(CilOpCodes.Ldloc, firstPointer); il.Add(CilOpCodes.Ldloc, secondPointer); il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Stloc, sameAddress);
            foreach (var pin in new[] { firstPin, secondPin }) { il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Stloc, pin); }
            il.Add(CilOpCodes.Ldloc, sameAddress); il.Add(CilOpCodes.Brtrue, yes.CreateLabel());
            il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldc_I8, 8L); il.Add(CilOpCodes.Blt_Un, small.CreateLabel());
            il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldc_I8, 8L); il.Add(CilOpCodes.Sub); il.Add(CilOpCodes.Stloc, last);
            il.Add(words); il.Add(CilOpCodes.Ldloc, last); il.Add(CilOpCodes.Bge_Un, tail.CreateLabel());
            Read(0, index, true); Read(1, index, true); il.Add(CilOpCodes.Bne_Un, no.CreateLabel());
            Advance(8); il.Add(CilOpCodes.Br, words.CreateLabel());
            il.Add(tail); ReadOffset(last, true); Read(1, last, true); il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Ret);
            il.Add(small); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Bge_Un, yes.CreateLabel());
            Read(1, index, false); Read(0, index, false); il.Add(CilOpCodes.Bne_Un, no.CreateLabel());
            Advance(1); il.Add(CilOpCodes.Br, small.CreateLabel());
            il.Add(yes); il.Add(CilOpCodes.Ret); il.Add(no); il.Add(CilOpCodes.Ret);
            Installed.Add(module, method);

            void Read(int argument, CilLocalVariable offset, bool wide) { il.Add(CilOpCodes.Ldarg, method.Parameters[argument]); ReadOffset(offset, wide); }
            void ReadOffset(CilLocalVariable offset, bool wide)
            {
                il.Add(CilOpCodes.Ldloc, offset); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Add);
                if (wide) il.Add(CilOpCodes.Unaligned, (byte)1);
                il.Add(wide ? CilOpCodes.Ldind_I8 : CilOpCodes.Ldind_U1);
            }
            void Advance(long count) { il.Add(CilOpCodes.Ldloc, index); il.Add(CilOpCodes.Ldc_I8, count); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, index); }
        }
    }

    internal static MethodDefinition GetPrepared(ModuleDefinition module) => Installed.TryGetValue(module, out var method) ? method
        : throw new DecompilerException("Native sequence comparison helper was not prepared before metadata collection");
}
