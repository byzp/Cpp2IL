using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;
using NativeInstruction = Iced.Intel.Instruction;

namespace Cpp2IL.Core.Analysis;

// An empty-literal leaf has no user computation to lift. Preserve its actual
// slot read/publication, shared literal cache, guard and fence instead of
// deleting initialization or substituting a globally interned ldstr carrier.
internal static class NativeEmptyStringGetterRecovery
{
    private const string StateKey = "NativeEmptyStringGetters";
    internal sealed record Storage(FieldAnalysisContext Guard, FieldAnalysisContext Slot, FieldAnalysisContext Cache);

    internal static void Prepare(ApplicationAnalysisContext app)
    {
        if (app.GetExtraData<Dictionary<MethodAnalysisContext, Storage>>(StateKey) != null) return;
        var matches = new Dictionary<MethodAnalysisContext, Storage>();
        app.PutExtraData(StateKey, matches);
        if (app.Binary is not PE pe || !X86EmptyStringMetadataProtocol.Prove(app)) return;
        var initializer = app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_initialize_runtime_metadata;
        var candidates = new List<(MethodAnalysisContext Method, ulong Address, uint Index, FieldAnalysisContext Guard)>();
        foreach (var method in app.Assemblies.SelectMany(assembly => assembly.Types).SelectMany(type => type.Methods).ToArray())
        {
            // The complete matched body never reads the receiver. Instance
            // methods therefore retain that body without adding a null check.
            if (method.Definition == null || method.IsAbstract || method.ReturnType.FullName != "System.String"
                || method.GenericParameters.Count != 0 || method.DeclaringType is not { GenericParameters.Count: 0 } owner
                || owner.Methods.Any(candidate => candidate.Name == ".cctor")) continue;
            method.EnsureRawBytes();
            if (method.RawBytes.Length is 0 or > 128) continue;
            var all = X86Utils.Iterate(method).ToArray();
            var terminal = Array.FindIndex(all, instruction => instruction.Mnemonic == Mnemonic.Ret);
            if (terminal < 0) continue;
            var body = all.Take(terminal + 1).ToList();
            if (Match(body, initializer) is not { } addresses
                || !pe.TryReadReadOnlyUnrelocatedBytes(method.UnderlyingPointer, (int)(body[^1].NextIP - method.UnderlyingPointer), out _)
                || MetadataInitializationFlagRecovery.GetField(app, addresses.Flag) is not { } guard
                || addresses.Slot % 8 != 0 || !pe.TryReadUnrelocatedWritableImageBytes(addresses.Slot, 8, out var bytes)
                || MetadataUsage.DecodeMetadataUsage(BitConverter.ToUInt64(bytes, 0), addresses.Slot, app.LibCpp2IlContext)
                    is not { Type: MetadataUsageType.StringLiteral, IsValid: true } usage
                || BitConverter.ToUInt64(bytes, 0) > uint.MaxValue || app.Metadata.stringLiterals[usage.RawValue].length != 0) continue;
            candidates.Add((method, addresses.Slot, usage.RawValue, guard));
        }
        Install(app, candidates);
    }

    internal static void Install(ApplicationAnalysisContext app,
        IEnumerable<(MethodAnalysisContext Method, ulong Address, uint Index, FieldAnalysisContext Guard)> candidates)
    {
        var values = candidates.ToArray();
        var matches = new Dictionary<MethodAnalysisContext, Storage>();
        if (values.Length != 0)
        {
            var assembly = app.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName];
            var holder = assembly.InjectType("Cpp2ILInjected", "EmptyStringMetadata", app.SystemTypes.SystemObjectType,
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
            var slots = new Dictionary<ulong, FieldAnalysisContext>();
            var caches = new Dictionary<uint, FieldAnalysisContext>();
            foreach (var value in values)
            {
                if (!slots.TryGetValue(value.Address, out var slot))
                    slots[value.Address] = slot = holder.InjectFieldContext("Slot_" + value.Address.ToString("X"), app.SystemTypes.SystemStringType,
                        FieldAttributes.Public | FieldAttributes.Static);
                if (!caches.TryGetValue(value.Index, out var cache))
                    caches[value.Index] = cache = holder.InjectFieldContext("Literal_" + value.Index.ToString("X"), app.SystemTypes.SystemStringType,
                        FieldAttributes.Public | FieldAttributes.Static);
                matches.Add(value.Method, new Storage(value.Guard, slot, cache));
            }
        }
        app.PutExtraData(StateKey, matches);
        NativeEmptyStringInitializationRecovery.Install(app, matches.Values.Select(storage => (storage.Slot, storage.Cache)));
    }

    internal static (ulong Flag, ulong Slot)? Match(IReadOnlyList<NativeInstruction> body, ulong initializer)
    {
        if (initializer == 0 || body.Count != 10 || body.Any(instruction => instruction.IsInvalid
            || instruction.SegmentPrefix is Register.FS or Register.GS || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix)
            || !Stack(body[0], Mnemonic.Sub) || body[1].Mnemonic != Mnemonic.Cmp || body[1].Op0Kind != OpKind.Memory
            || !body[1].IsIPRelativeMemoryOperand || body[1].MemorySize.GetSize() != 1 || !Immediate(body[1], 0)
            || body[2].Mnemonic != Mnemonic.Jne || body[2].Op0Kind != OpKind.NearBranch64 || body[2].NearBranchTarget != body[7].IP
            || body[3].Mnemonic != Mnemonic.Lea || body[3].Op0Register != Register.RCX || !body[3].IsIPRelativeMemoryOperand
            || body[4].Mnemonic != Mnemonic.Call || body[4].Op0Kind != OpKind.NearBranch64 || body[4].NearBranchTarget != initializer
            || body[5].Mnemonic != Mnemonic.Or || !body[5].HasLockPrefix || body[5].MemoryBase != Register.RSP
            || body[5].MemoryIndex != Register.None || body[5].MemoryDisplacement64 != 0 || body[5].MemorySize.GetSize() != 4 || !Immediate(body[5], 0)
            || body[6].Mnemonic != Mnemonic.Mov || body[6].Op0Kind != OpKind.Memory || !body[6].IsIPRelativeMemoryOperand
            || body[6].MemorySize.GetSize() != 1 || body[6].IPRelativeMemoryAddress != body[1].IPRelativeMemoryAddress || !Immediate(body[6], 1)
            || body[7].Mnemonic != Mnemonic.Mov || body[7].Op0Register != Register.RAX || !body[7].IsIPRelativeMemoryOperand
            || body[7].MemorySize.GetSize() != 8 || body[7].IPRelativeMemoryAddress != body[3].IPRelativeMemoryAddress
            || !Stack(body[8], Mnemonic.Add) || body[9].Mnemonic != Mnemonic.Ret || body[9].OpCount != 0) return null;
        if (body[1].IPRelativeMemoryAddress >= body[3].IPRelativeMemoryAddress
            && body[1].IPRelativeMemoryAddress - body[3].IPRelativeMemoryAddress < 8) return null;
        return (body[1].IPRelativeMemoryAddress, body[3].IPRelativeMemoryAddress);
    }

    internal static bool TryFill(MethodAnalysisContext context, MethodDefinition method)
    {
        if (context.AppContext.GetExtraData<Dictionary<MethodAnalysisContext, Storage>>(StateKey) is not { } matches
            || !matches.TryGetValue(context, out var storage)) return false;
        Fill(method, storage);
        return true;
    }

    internal static void Fill(MethodDefinition method, Storage storage)
    {
        var module = method.DeclaringModule!;
        method.CilMethodBody = new CilMethodBody();
        var il = method.CilMethodBody.Instructions;
        var returnSlot = new CilInstruction(CilOpCodes.Ldsfld, storage.Slot.ToFieldDescriptor());
        il.Add(CilOpCodes.Ldsfld, storage.Guard.ToFieldDescriptor()); il.Add(CilOpCodes.Brtrue, returnSlot.CreateLabel());
        EmitInitialization(method, storage.Slot, storage.Cache);
        var barrier = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Thread")
            .CreateMemberReference("MemoryBarrier", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        il.Add(CilOpCodes.Call, barrier); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, storage.Guard.ToFieldDescriptor());
        il.Add(returnSlot); il.Add(CilOpCodes.Ret);
    }

    // The initializer returns its captured/published value. A native getter
    // instead rereads the slot after its separate fence and guard publication.
    internal static void FillInitializer(MethodDefinition method, FieldAnalysisContext slot, FieldAnalysisContext cache)
    {
        method.CilMethodBody = new CilMethodBody();
        var current = EmitInitialization(method, slot, cache);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloc, current);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
    }

    private static CilLocalVariable EmitInitialization(MethodDefinition method, FieldAnalysisContext slot, FieldAnalysisContext cache)
    {
        var module = method.DeclaringModule!;
        var il = method.CilMethodBody!.Instructions;
        var current = new CilLocalVariable(module.CorLibTypeFactory.String); method.CilMethodBody.LocalVariables.Add(current);
        var t = new GenericParameterSignature(GenericParameterType.Method, 0);
        var exchange = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Interlocked")
            .CreateMemberReference("CompareExchange", MethodSignature.CreateStatic(t, 1, [t.MakeByReferenceType(), t, t]));
        var compareExchange = new MethodSpecification(exchange, new GenericInstanceMethodSignature([module.CorLibTypeFactory.String]));
        var volatileType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Volatile");
        var read = volatileType.CreateMemberReference("Read", MethodSignature.CreateStatic(t, 1, [t.MakeByReferenceType()]));
        var write = volatileType.CreateMemberReference("Write", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, 1, [t.MakeByReferenceType(), t]));
        var volatileRead = new MethodSpecification(read, new GenericInstanceMethodSignature([module.CorLibTypeFactory.String]));
        var volatileWrite = new MethodSpecification(write, new GenericInstanceMethodSignature([module.CorLibTypeFactory.String]));
        var empty = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "String")
            .CreateMemberReference("Empty", new FieldSignature(module.CorLibTypeFactory.String));
        var initialized = new CilInstruction(CilOpCodes.Nop);
        var publish = new CilInstruction(CilOpCodes.Ldsflda, slot.ToFieldDescriptor());
        var oldCache = new CilInstruction(CilOpCodes.Stloc, current);
        il.Add(CilOpCodes.Ldsflda, slot.ToFieldDescriptor()); il.Add(CilOpCodes.Ldnull); il.Add(CilOpCodes.Ldnull);
        il.Add(CilOpCodes.Call, compareExchange); il.Add(CilOpCodes.Stloc, current);
        il.Add(CilOpCodes.Ldloc, current); il.Add(CilOpCodes.Brtrue, initialized.CreateLabel());
        il.Add(CilOpCodes.Ldsflda, cache.ToFieldDescriptor()); il.Add(CilOpCodes.Call, volatileRead); il.Add(CilOpCodes.Stloc, current);
        il.Add(CilOpCodes.Ldloc, current); il.Add(CilOpCodes.Brtrue, publish.CreateLabel());
        il.Add(CilOpCodes.Ldsflda, cache.ToFieldDescriptor()); il.Add(CilOpCodes.Ldsfld, empty); il.Add(CilOpCodes.Ldnull);
        il.Add(CilOpCodes.Call, compareExchange); il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Brtrue, oldCache.CreateLabel());
        il.Add(CilOpCodes.Pop); il.Add(CilOpCodes.Ldsfld, empty); il.Add(oldCache);
        il.Add(publish); il.Add(CilOpCodes.Ldloc, current); il.Add(CilOpCodes.Call, volatileWrite);
        il.Add(initialized);
        return current;
    }

    private static bool Stack(NativeInstruction instruction, Mnemonic mnemonic) => instruction.Mnemonic == mnemonic
        && instruction.Op0Register == Register.RSP && Immediate(instruction, 0x28);
    private static bool Immediate(NativeInstruction instruction, ulong value) => instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == value;
}
