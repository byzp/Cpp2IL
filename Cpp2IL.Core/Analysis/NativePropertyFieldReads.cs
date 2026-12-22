using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// An inlined property read can expose a private backing field in another
// type. Use the original accessor only after proving its entire native body
// is exactly that field read, with no calls, branches or other effects.
internal static class NativePropertyFieldReads
{
    internal static bool IsPrivateOutsideOwner(FieldAnalysisContext field, MethodDefinition caller)
    {
        var emitted = field.GetExtraData<FieldDefinition>("AsmResolverField");
        if (emitted?.IsPrivate != true) return false;
        var owner = emitted.DeclaringType;
        for (var current = caller.DeclaringType; current != null; current = current.DeclaringType)
        for (var declaring = owner; declaring != null; declaring = declaring.DeclaringType)
            if (ReferenceEquals(current, declaring)) return false;
        return true;
    }

    internal static MethodAnalysisContext? FindGetter(FieldAnalysisContext field, MethodDefinition caller)
    {
        var candidates = field.DeclaringType.Properties.Where(property => field.Name == "<" + property.Name + ">k__BackingField"
            && property.Getter is { } getter && IsAccessible(getter, caller) && Prove(field, getter)).Select(property => property.Getter!).ToArray();
        return candidates.Length == 1 ? candidates[0] : null;
    }

    internal static MethodAnalysisContext? FindSetter(FieldAnalysisContext field, MethodDefinition caller)
    {
        var candidates = field.DeclaringType.Properties.Where(property => field.Name == "<" + property.Name + ">k__BackingField"
            && property.Setter is { } setter && IsAccessible(setter, caller) && Prove(field, setter, true)).Select(property => property.Setter!).ToArray();
        return candidates.Length == 1 ? candidates[0] : null;
    }

    internal static MethodDefinition? StorageHelper(FieldAnalysisContext field, bool address)
    {
        var value = field.DeclaringType;
        var owner = value.GetExtraData<TypeDefinition>("AsmResolverType");
        var emitted = field.GetExtraData<FieldDefinition>("AsmResolverField");
        if (owner == null || emitted == null || emitted.DeclaringType != owner || !emitted.IsPrivate
            || field.Name.StartsWith("<", StringComparison.Ordinal) || value.GenericParameters.Count != 0
            || CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringModule!.Assembly!.Name!)
            || address && emitted.IsInitOnly
            || value.IsValueType && (value.Definition?.HasCctor == true || value.Methods.Any(method => method.Name == ".cctor"))) return null;
        var key = address ? "NativePrivateStorageAddressHelper" : "NativePrivateStorageCopyHelper";
        if (field.GetExtraData<MethodDefinition>(key) is { } existing && existing.DeclaringType == owner) return existing;
        var resultType = address ? emitted.Signature!.FieldType.MakeByReferenceType() : emitted.Signature!.FieldType;
        var isStatic = emitted.IsStatic || value.IsValueType;
        var signature = !isStatic ? MethodSignature.CreateInstance(resultType)
            : MethodSignature.CreateStatic(resultType, emitted.IsStatic ? [] : [owner.ToTypeSignature().MakeByReferenceType()]);
        var name = "Cpp2IL_" + (address ? "Address" : "Copy") + "PrivateStorage_" + field.Token.ToString("X8");
        var suffix = 0;
        while (owner.Methods.Any(method => method.Name == name + (suffix == 0 ? "" : "_" + suffix))) suffix++;
        var attributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public;
        if (isStatic) attributes |= AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static;
        var result = new MethodDefinition(name + (suffix == 0 ? "" : "_" + suffix), attributes, signature);
        owner.Methods.Add(result);
        result.CilMethodBody = new CilMethodBody { InitializeLocals = true, ComputeMaxStackOnBuild = false, MaxStack = 1 };
        if (!emitted.IsStatic) result.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        result.CilMethodBody.Instructions.Add(emitted.IsStatic ? address ? CilOpCodes.Ldsflda : CilOpCodes.Ldsfld
            : address ? CilOpCodes.Ldflda : CilOpCodes.Ldfld, emitted);
        result.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        field.PutExtraData(key, result);
        return result;
    }

    internal static MethodDefinition? ScalarHelper(FieldAnalysisContext field, TypeAnalysisContext accessType, int width, bool write)
    {
        var value = field.DeclaringType;
        var owner = value.GetExtraData<TypeDefinition>("AsmResolverType");
        var emitted = field.GetExtraData<FieldDefinition>("AsmResolverField");
        // Named private fields remain named fields in C#. Put the bit access
        // inside their owner, where it is legal. Backing fields instead need
        // their original property accessors so source compilation retains the
        // original compiler-generated field names and readonly flags.
        if (field.Name.StartsWith("<", StringComparison.Ordinal) || field.IsStatic || emitted == null || owner == null
            || emitted.DeclaringType != owner || !emitted.IsPrivate || !value.IsValueType || value.GenericParameters.Count != 0
            || value.Definition?.HasCctor == true || value.Methods.Any(method => method.Name == ".cctor")
            || CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringModule!.Assembly!.Name!)
            || NativeScalarValueLayout.Width(field.FieldType) is not { } size || width is not (1 or 2 or 4 or 8) || width > size
            || write && emitted.IsInitOnly) return null;
        var key = (write ? "Write_" : "Read_") + accessType.FullName + "_" + width;
        var helpers = field.GetExtraData<Dictionary<string, MethodDefinition>>("NativePrivateScalarHelpers") ?? new();
        if (helpers.TryGetValue(key, out var existing) && existing.DeclaringType == owner) return existing;
        var module = owner.DeclaringModule!;
        var integer = width switch { 1 => module.CorLibTypeFactory.Byte, 2 => module.CorLibTypeFactory.UInt16,
            4 => module.CorLibTypeFactory.UInt32, _ => module.CorLibTypeFactory.UInt64 };
        var signature = write ? MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [owner.ToTypeSignature().MakeByReferenceType(), integer])
            : MethodSignature.CreateStatic(accessType.ToTypeSignature(), [owner.ToTypeSignature().MakeByReferenceType()]);
        var name = "Cpp2IL_" + (write ? "Write" : "Read") + "PrivateField_" + field.Token.ToString("X8") + "_" + accessType.Name;
        var suffix = 0;
        while (owner.Methods.Any(method => method.Name == name + (suffix == 0 ? "" : "_" + suffix))) suffix++;
        var result = new MethodDefinition(name + (suffix == 0 ? "" : "_" + suffix),
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static, signature);
        owner.Methods.Add(result);
        result.CilMethodBody = new CilMethodBody { InitializeLocals = true, ComputeMaxStackOnBuild = false, MaxStack = 2 };
        var il = result.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0);
        if (write)
        {
            il.Add(CilOpCodes.Ldflda, emitted); il.Add(CilOpCodes.Ldarg_1);
            il.Add(width switch { 1 => CilOpCodes.Stind_I1, 2 => CilOpCodes.Stind_I2, 4 => CilOpCodes.Stind_I4, _ => CilOpCodes.Stind_I8 });
        }
        else
        {
            // Read a typed copy before reinterpreting its consumed bits. This
            // also keeps readonly fields out of mutable C# ref expressions.
            var copy = new CilLocalVariable(emitted.Signature!.FieldType); result.CilMethodBody.LocalVariables.Add(copy);
            il.Add(CilOpCodes.Ldfld, emitted); il.Add(CilOpCodes.Stloc, copy); il.Add(CilOpCodes.Ldloca, copy);
            il.Add(accessType.FullName switch { "System.SByte" => CilOpCodes.Ldind_I1, "System.Byte" => CilOpCodes.Ldind_U1,
                "System.Int16" => CilOpCodes.Ldind_I2, "System.UInt16" => CilOpCodes.Ldind_U2,
                "System.Int32" => CilOpCodes.Ldind_I4, "System.UInt32" => CilOpCodes.Ldind_U4,
                "System.Single" => CilOpCodes.Ldind_R4, "System.Double" => CilOpCodes.Ldind_R8, _ => CilOpCodes.Ldind_I8 });
        }
        il.Add(CilOpCodes.Ret);
        helpers[key] = result; field.PutExtraData("NativePrivateScalarHelpers", helpers);
        return result;
    }

    internal static bool TryFill(MethodAnalysisContext context, MethodDefinition method)
    {
        if (context.IsStatic || !(context.Name.StartsWith("get_", StringComparison.Ordinal) || context.Name.StartsWith("set_", StringComparison.Ordinal))) return false;
        var setter = context.Name.StartsWith("set_", StringComparison.Ordinal);
        var properties = context.DeclaringType!.Properties.Where(property => ReferenceEquals(setter ? property.Setter : property.Getter, context)).ToArray();
        if (properties.Length != 1) return false;
        var fields = context.DeclaringType.Fields.Where(field => field.Name == "<" + properties[0].Name + ">k__BackingField").ToArray();
        if (fields.Length != 1 || !Prove(fields[0], context, setter)) return false;
        var field = fields[0].GetExtraData<FieldDefinition>("AsmResolverField");
        if (field == null || field.DeclaringType != method.DeclaringType || field.Signature == null || method.IsStatic
            || method.Signature is not { } signature || signature.ParameterTypes.Count != (setter ? 1 : 0)
            || !(setter ? signature.ReturnType.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Void
                    && SignatureComparer.Default.Equals(signature.ParameterTypes[0], field.Signature.FieldType)
                : SignatureComparer.Default.Equals(signature.ReturnType, field.Signature.FieldType))) return false;
        method.CilMethodBody = new CilMethodBody { InitializeLocals = true, ComputeMaxStackOnBuild = false, MaxStack = 2 };
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        if (setter) method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        method.CilMethodBody.Instructions.Add(setter ? CilOpCodes.Stfld : CilOpCodes.Ldfld, field);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        context.PutExtraData("IlGenerationIssues", Array.Empty<string>());
        return true;
    }

    private static bool IsAccessible(MethodAnalysisContext getter, MethodDefinition caller)
    {
        if (getter.Visibility == MethodAttributes.Public) return true;
        return getter.Visibility is MethodAttributes.Assembly or MethodAttributes.FamORAssem
            && getter.GetExtraData<MethodDefinition>("AsmResolverMethod")?.DeclaringModule?.Assembly == caller.DeclaringModule?.Assembly;
    }

    private static bool Prove(FieldAnalysisContext field, MethodAnalysisContext getter, bool setter = false)
    {
        var app = field.AppContext;
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || field.IsStatic || field.Visibility != FieldAttributes.Private || getter.IsStatic || getter.IsVirtual || getter.IsAbstract
            || getter.Parameters.Count != (setter ? 1 : 0) || getter.GenericParameters.Count != 0 || field.DeclaringType.GenericParameters.Count != 0
            || field.DeclaringType.IsValueType && (field.DeclaringType.Definition?.HasCctor == true || field.DeclaringType.Methods.Any(method => method.Name == ".cctor"))
            || !(setter ? getter.ReturnType.FullName == "System.Void" && getter.Parameters[0].ParameterType.FullName == field.FieldType.FullName
                    && field.FieldType.IsValueType && (field.Attributes & FieldAttributes.InitOnly) == 0
                : getter.ReturnType.FullName == field.FieldType.FullName) || getter.DeclaringType != field.DeclaringType
            || getter.UnderlyingPointer == 0 || !pe.IsExceptionHandlerFree(getter.UnderlyingPointer)) return false;
        getter.EnsureRawBytes();
        var bytes = getter.RawBytes.ToArray();
        if (bytes.Length is < 2 or > 4096 || !pe.TryReadReadOnlyExecutableBytes(getter.UnderlyingPointer, bytes.Length, out var immutable)
            || !bytes.SequenceEqual(immutable) || !pe.TryReadReadOnlyUnrelocatedBytes(getter.UnderlyingPointer, bytes.Length, out _)) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var body = new List<Instruction>();
        while (decoder.IP < (ulong)bytes.Length)
        {
            var instruction = decoder.Decode(); body.Add(instruction);
            if (instruction.FlowControl == FlowControl.Return) break;
        }
        return MatchBody(field, body, setter);
    }

    internal static bool MatchBody(FieldAnalysisContext field, IReadOnlyList<Instruction> body, bool setter = false)
    {
        if (!setter && field.FieldType.IsValueType && TypeSizes.UnboxedSize(field.FieldType, field.AppContext.Binary.PointerSizeBytes) > 8)
            return MatchValueGetter(field, body);
        var width = NativeScalarValueLayout.Width(field.FieldType)
            ?? NativeScalarValueLayout.RegisterWidth(field.FieldType) / 8
            ?? (NativeReferenceValueCopies.IsReference(field.FieldType) ? field.AppContext.Binary.PointerSizeBytes : 0);
        if (width == 0 || field.Offset < 0 || body.Count != 2 || body[1].Mnemonic != Mnemonic.Ret || body[1].OpCount != 0) return false;
        var load = body[0];
        if (load.IsInvalid || load.HasLockPrefix || load.HasXacquirePrefix || load.HasXreleasePrefix || load.SegmentPrefix != Register.None
            || load.OpCount != 2 || (setter ? load.Op0Kind != OpKind.Memory || load.Op1Kind != OpKind.Register
                : load.Op0Kind != OpKind.Register || load.Op1Kind != OpKind.Memory)
            || load.MemoryBase != Register.RCX || load.MemoryIndex != Register.None || load.MemoryDisplacement64 != (ulong)field.Offset
            || load.MemorySize.GetSize() != width) return false;
        if (field.FieldType.FullName is "System.Single" or "System.Double")
            return (setter ? load.Op1Register == Register.XMM1 : load.Op0Register == Register.XMM0)
                && load.Mnemonic == (width == 4 ? Mnemonic.Movss : Mnemonic.Movsd);
        if (setter) return load.Mnemonic == Mnemonic.Mov && (width, load.Op1Register) is (1, Register.DL) or (2, Register.DX) or (4, Register.EDX) or (8, Register.RDX);
        return load.Mnemonic == Mnemonic.Mov && (width, load.Op0Register) is (1, Register.AL) or (2, Register.AX) or (4, Register.EAX) or (8, Register.RAX)
            || width is 1 or 2 && load.Mnemonic is Mnemonic.Movsx or Mnemonic.Movzx && load.Op0Register == Register.EAX;
    }

    private static bool MatchValueGetter(FieldAnalysisContext field, IReadOnlyList<Instruction> body)
    {
        int size;
        try { size = NativeReferenceValueCopies.RequireCompleteLayout(field.FieldType); }
        catch (DecompilerException) { return false; }
        if (field.DeclaringType.IsValueType || field.IsStatic || field.Offset < 0 || size <= 8 || body.Count == 0
            || body[^1].Mnemonic != Mnemonic.Ret || body[^1].OpCount != 0
            || field.DeclaringType.Definition is not { } owner || (long)field.Offset + size > owner.RawSizes.instance_size) return false;
        var words = new Dictionary<Register, (long Offset, int Width)>(); var covered = new bool[size]; var returned = false;
        foreach (var instruction in body.Take(body.Count - 1))
        {
            if (instruction.IsInvalid || instruction.FlowControl != FlowControl.Next || instruction.HasLockPrefix
                || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix || instruction.SegmentPrefix != Register.None
                || instruction.OpCount != 2) return false;
            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == Register.RAX && instruction.Op1Register == Register.RCX)
            { if (words.ContainsKey(Register.RAX)) return false; returned = true; continue; }
            if (instruction.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movdqu or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movq)) return false;
            var width = instruction.MemorySize.GetSize();
            if (width is not (4 or 8 or 16) || instruction.MemoryIndex != Register.None) return false;
            if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase == Register.RDX)
            {
                var offset = (long)instruction.MemoryDisplacement64 - field.Offset;
                var register = instruction.Op0Register.GetFullRegister();
                if (offset < 0 || offset + width > size || words.ContainsKey(register)
                    || instruction.Op0Register is Register.RCX or Register.RDX) return false;
                if (register == Register.RAX) returned = false;
                words[register] = (offset, width);
            }
            else if (instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register && instruction.MemoryBase == Register.RCX
                && words.TryGetValue(instruction.Op1Register.GetFullRegister(), out var source))
            {
                if (instruction.MemoryDisplacement64 != (ulong)source.Offset || width != source.Width) return false;
                for (var offset = (int)source.Offset; offset < source.Offset + width; offset++)
                { if (covered[offset]) return false; covered[offset] = true; }
                words.Remove(instruction.Op1Register.GetFullRegister());
            }
            else return false;
        }
        return returned && words.Count == 0 && covered.All(value => value);
    }
}
