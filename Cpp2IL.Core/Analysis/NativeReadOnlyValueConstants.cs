using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

internal static class NativeReadOnlyValueConstants
{
    internal static bool TryRead(MemoryOperand memory, Il2CppBinary binary, out byte[] bytes)
    {
        bytes = Array.Empty<byte>();
        if (binary is not PE { is32Bit: false } pe || !memory.IsConstant || memory.IsLocalStorage || memory.WidthBits != 128
            || memory.RequiredAlignment > 1 && unchecked((ulong)memory.Addend) % (ulong)memory.RequiredAlignment != 0) return false;
        return pe.TryReadReadOnlyUnrelocatedBytes(unchecked((ulong)memory.Addend), 16, out bytes);
    }

    internal static void Emit(TypeAnalysisContext type, MethodDefinition method, byte[] bytes)
    {
        if (bytes.Length != 16) throw new DecompilerException("Native value constant does not contain every copied byte");
        NativeAggregateFieldAnalysisContext.Create(type).RequireManagedLayout();
        var value = new CilLocalVariable(type.ToTypeSignature());
        method.CilMethodBody!.LocalVariables.Add(value);
        var il = method.CilMethodBody.Instructions;
        // Materialize raw words rather than floating literals so NaN payloads,
        // negative zero, and all other original bits survive C# recompilation.
        il.Add(CilOpCodes.Ldloca, value); il.Add(CilOpCodes.Ldc_I8, BitConverter.ToInt64(bytes, 0)); il.Add(CilOpCodes.Stind_I8);
        il.Add(CilOpCodes.Ldloca, value); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Ldc_I4_8); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Ldc_I8, BitConverter.ToInt64(bytes, 8)); il.Add(CilOpCodes.Stind_I8);
        il.Add(CilOpCodes.Ldloc, value);
    }
}
