using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;
using NativeInstruction = Iced.Intel.Instruction;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

// A complete reference-list resize clone fixes its element to null and loads
// its own MethodInfo. Both complete bodies must implement the same count,
// RemoveRange and Add protocol, including the changing growth-loop bound.
internal static class NativeReferenceResizeCloneRecovery
{
    internal sealed record Plan(MethodAnalysisContext Target, ulong Slot);

    internal static bool Run(MethodAnalysisContext caller)
    {
        if (caller.AppContext.Binary is not PE { is32Bit: false } || caller.ControlFlowGraph is not { } graph) return false;
        var changed = false;
        var plans = new Dictionary<ulong, Plan?>();
        foreach (var call in graph.Instructions.ToArray())
        {
            if (call.Operands.FirstOrDefault() is not Immediate { UnsignedValue: not 0 } address) continue;
            if (!plans.TryGetValue(address.UnsignedValue, out var plan))
                plans[address.UnsignedValue] = plan = Find(caller.AppContext, address.UnsignedValue);
            if (plan != null && Initialized(caller, plan.Slot)) changed |= Bind(caller, call, plan);
        }
        if (changed)
        {
            IntegerCallArgumentRecovery.Run(caller);
            DeadCodeEliminator.Run(caller);
        }
        return changed;
    }

    internal static bool Bind(MethodAnalysisContext caller, Instruction call, Plan plan)
    {
        var target = plan.Target;
        if (!call.IsCall || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
            || call.Operands.FirstOrDefault() is not Immediate || !target.IsStatic || !target.IsVoid || target.Parameters.Count != 3
            || target.Parameters[1].ParameterType.FullName != "System.Int32" || target.Parameters[2].ParameterType.IsValueType
            || call.NativeArgumentRegisters is not { } identities || identities.Distinct().Count() != identities.Count) return false;
        var first = call.OpCode == OpCode.Call ? 2 : 1;
        if (call.Operands.Count != first + identities.Count + (call.NativeStackArgumentOffsets?.Count ?? 0)) return false;
        var receiverIndex = identities.IndexOf("rcx"); var sizeIndex = identities.IndexOf("rdx");
        if (receiverIndex < 0 || sizeIndex < 0) return false;
        var receiver = call.Operands[first + receiverIndex]; var size = call.Operands[first + sizeIndex];
        if (!NativeMethodInfoDispatchRecovery.Compatible(receiver, target.Parameters[0].ParameterType)
            || !NativeSharedCallRecovery.ScalarIntegerInput(caller, call, size, target.Parameters[1].ParameterType)
            || call.Operands.Skip(first).Where((_, index) => index != receiverIndex && index != sizeIndex).Any(DeadCodeEliminator.MayFault)
            || call.OpCode == OpCode.Call && (call.Destination is not LocalVariable result
                || caller.ControlFlowGraph!.Instructions.Any(other => !ReferenceEquals(other, call) && DeadCodeEliminator.UsedLocals(other).Contains(result)))) return false;
        call.OpCode = OpCode.CallVoid;
        call.SetOperands(target, receiver, size, new Immediate(0));
        call.NativeArgumentRegisters = null; call.NativeStackArgumentOffsets = null; call.NativeStackArgumentWidths = null;
        call.ManagedCallTarget = target;
        return true;
    }

    private static Plan? Find(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || app.MetadataVersion is < 29 or > 31.1f || app.MethodsByAddress.ContainsKey(address)
            || !Read(pe, address, Clone.Length, out var clone)
            || !Match(clone, address, true, out var slot, out var cloneThrow) || slot == 0 || slot % 8 != 0
            || !pe.TryReadUnrelocatedWritableImageBytes(slot, 8, out var encoded)
            || BitConverter.ToUInt64(encoded, 0) > uint.MaxValue || (BitConverter.ToUInt64(encoded, 0) & 1) == 0
            || app.LibCpp2IlContext.GetMethodGlobalByAddress(slot) is not { Type: MetadataUsageType.MethodRef, IsValid: true } usage
            || app.ResolveContextForMethod(usage) is not ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: false } candidate
            || !candidate.IsStatic || !candidate.IsVoid || candidate.IsAbstract || candidate.Visibility != MethodAttributes.Public
            || candidate.DeclaringType?.Definition?.HasCctor == true || candidate.DeclaringType?.Methods.Any(member => member.Name == ".cctor") != false
            || (candidate.Attributes & MethodAttributes.PinvokeImpl) != 0
            || (candidate.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask
                | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) != 0
            || candidate.TypeGenericParameters.Count != 0 || candidate.MethodGenericParameters.Count != 1
            || candidate.BaseMethodContext.GenericParameters.Count != 1 || candidate.Parameters.Count != 3
            || candidate.MethodGenericParameters[0] is not { IsValueType: false } element || !MetadataValueProof.IsClosedClassToken(element)
            || candidate.Parameters[0].ParameterType is not GenericInstanceTypeAnalysisContext list
            || !ReferenceEquals(list.GenericType, app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1"))
            || list.GenericArguments.Count != 1 || !NativeMethodInfoDispatchRecovery.SameType(list.GenericArguments[0], element)
            || candidate.Parameters[1].ParameterType.FullName != "System.Int32"
            || !NativeMethodInfoDispatchRecovery.SameType(candidate.Parameters[2].ParameterType, element)
            || RuntimeGenericMethodResolution.Resolve(candidate.BaseMethodContext, [], candidate.MethodGenericParameters.ToArray())
                is not ConcreteGenericMethodAnalysisContext { NativeEntryRegistration: { GenericVariantPtr: not 0, AdjustorThunkPtr: 0 } } target
            || !Read(pe, target.UnderlyingPointer, Canonical.Length, out var canonical)
            || !Match(canonical, target.UnderlyingPointer, false, out _, out var canonicalThrow)
            || cloneThrow != canonicalThrow
            || ThrowHelperRecovery.GetDefaultConstruction(app, cloneThrow) is not { Throws: true, Constructor.DeclaringType.FullName: "System.NullReferenceException" }) return null;
        var methods = new[] { "get_Count", "RemoveRange", "Add" };
        for (var index = 0; index < methods.Length; index++)
        {
            if (RgctxResolver.ResolveMethodEntry(target, index + 1) is not RuntimeMethodInfoAnalysisContext info
                || info.RepresentedMethod is not { IsStatic: false, IsAbstract: false, Visibility: MethodAttributes.Public, UnderlyingPointer: not 0 } member
                || member.Name != methods[index] || member.DeclaringType == null
                || !NativeMethodInfoDispatchRecovery.SameType(member.DeclaringType, list)
                || (member.Attributes & MethodAttributes.PinvokeImpl) != 0
                || member.IsVirtual && !member.IsFinal
                || member.Parameters.Count != (index == 1 ? 2 : index == 2 ? 1 : 0)
                || index == 0 && member.ReturnType.FullName != "System.Int32"
                || index > 0 && !member.IsVoid
                || index == 1 && member.Parameters.Any(parameter => parameter.ParameterType.FullName != "System.Int32")
                || index == 2 && !NativeMethodInfoDispatchRecovery.SameType(member.Parameters[0].ParameterType, element)) return null;
        }
        return new(target, slot);
    }

    private static bool Read(PE pe, ulong address, int length, out byte[] body)
    {
        body = [];
        if (pe.GetRuntimeFunctionRange(address) is not { } range || range.Start != address
            || !pe.TryReadReadOnlyExecutableBytes(address, length, out var bytes)) return false;
        // Saving another nonvolatile register in a cold branch splits Win64
        // unwind ranges inside one function. The complete fixed body supplies
        // every edge; require executable, handler-free code at every instruction.
        body = bytes;
        return NativeRegisteredExceptionRecovery.Decode(body, address).All(instruction => !instruction.IsInvalid
            && instruction.NextIP <= address + (ulong)length && pe.IsExceptionHandlerFree(instruction.IP));
    }

    internal static bool Match(byte[] body, ulong address, bool clone, out ulong slot, out ulong raised)
    {
        slot = raised = 0;
        var template = clone ? Clone : Canonical;
        if (body.Length != template.Length) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(body)); decoder.IP = address;
        var ignored = new bool[body.Length]; var calls = 0; var globals = 0;
        while (decoder.IP < address + (ulong)body.Length)
        {
            var instruction = decoder.Decode(); if (instruction.IsInvalid) return false;
            var offsets = decoder.GetConstantOffsets(instruction);
            if (instruction.IsIPRelativeMemoryOperand)
            {
                if (!clone || instruction.Code != Code.Mov_r64_rm64 || instruction.Op0Register != Iced.Intel.Register.RSI || ++globals != 1) return false;
                slot = instruction.IPRelativeMemoryAddress;
                for (var index = 0; index < offsets.DisplacementSize; index++) ignored[checked((int)(instruction.IP - address)) + offsets.DisplacementOffset + index] = true;
            }
            if (instruction.FlowControl == FlowControl.Call)
            {
                if (instruction.Op0Kind != OpKind.NearBranch64 || ++calls != 1) return false;
                raised = instruction.NearBranchTarget;
                for (var index = 0; index < offsets.ImmediateSize; index++) ignored[checked((int)(instruction.IP - address)) + offsets.ImmediateOffset + index] = true;
            }
        }
        return calls == 1 && raised != 0 && globals == (clone ? 1 : 0)
            && !body.Where((value, index) => !ignored[index] && value != template[index]).Any();
    }

    private static bool Initialized(MethodAnalysisContext caller, ulong slot)
    {
        var app = caller.AppContext;
        var body = X86Utils.Iterate(caller).ToArray();
        return Initialized(body, slot, flag => MetadataInitializationFlagRecovery.GetField(app, flag) is { } field
            ? MetadataInitializationFlagRecovery.GetProvenSlotsForFlag(app, field) : null,
            app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_initialize_runtime_metadata);
    }

    internal static bool Initialized(IReadOnlyList<NativeInstruction> body, ulong slot,
        Func<ulong, IReadOnlyCollection<ulong>?> initializedSlots, ulong initializer)
    {
        if (slot == 0 || initializer == 0) return false;
        var guard = -1;
        for (var index = 0; index + 1 < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.Code == Code.Cmp_rm8_imm8 && instruction.IsIPRelativeMemoryOperand && instruction.Immediate8 == 0
                && body[index + 1].Mnemonic == Mnemonic.Jne) { guard = index; break; }
            if (instruction.FlowControl != FlowControl.Next) return false;
        }
        if (guard < 0 || initializedSlots(body[guard].IPRelativeMemoryAddress)?.Contains(slot) != true) return false;
        var flag = body[guard].IPRelativeMemoryAddress;
        var publication = -1;
        for (var index = guard + 2; index < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.Code == Code.Mov_rm8_imm8 && instruction.IsIPRelativeMemoryOperand
                && instruction.IPRelativeMemoryAddress == flag && instruction.Immediate8 == 1) { publication = index; break; }
            if (instruction.FlowControl is not (FlowControl.Next or FlowControl.Call)) return false;
        }
        if (publication < 0 || body[guard + 1].NearBranchTarget != body[publication].NextIP) return false;
        var info = new InstructionInfoFactory();
        foreach (var instruction in body.Skip(publication + 1))
        {
            if (!instruction.IsIPRelativeMemoryOperand) continue;
            var address = instruction.IPRelativeMemoryAddress;
            if (instruction.Mnemonic == Mnemonic.Lea && address == slot) return false;
            if (address < slot + 8 && slot < address + (ulong)instruction.MemorySize.GetSize()
                && info.GetInfo(instruction).GetUsedMemory().Any(memory => memory.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)) return false;
        }
        return MetadataInitializationFlagRecovery.FindAllWithSlots(body, initializer)
            .Any(value => value.Flag == flag && value.Slots.Contains(slot));
    }

    // Complete bodies, including every loop, saved register, tail call and
    // exceptional arm. Only the clone's MethodInfo slot and direct NRE call vary.
    internal static readonly byte[] Canonical = Hex("488974241857415641574883ec20498bf14d8bf8448bf2488bf94885c90f849f000000498b4138488b5008488b4208ffd0448bc0443bf07c4a7e7848895c244033db48896c24488beb0f1f8000000000488b4638488bcf488b5008488b4208ffd0418bce2bc83bd97f3f488b4638498bd7488bcf4c8b48184d8bc141ff5108ffc3ebc4488b4638452bc6418bd6488bcf4c8b50104d8bca488b7424504883c420415f415e5f49ff6208488b5c2440488b6c2448488b7424504883c420415f415e5fc3e800000000");
    internal static readonly byte[] Clone = Hex("488974241848897c242041564883ec20488b3500000000448bf2488bf94885c90f849f000000488b4638488b5008488b4208ffd0448bc0443bf07c467e7648895c243033db48896c24388beb0f1f4000488b4638488bcf488b5008488b4208ffd0418bce2bc83bd97f40488b463833d2488bcf4c8b48184d8bc141ff5108ffc3ebc8488b4638452bc6418bd6488bcf4c8b50104d8bca488b742440488b7c24484883c420415e49ff6208488b5c2430488b6c2438488b742440488b7c24484883c420415ec3e800000000");
    private static byte[] Hex(string value) => Enumerable.Range(0, value.Length / 2).Select(index => Convert.ToByte(value.Substring(index * 2, 2), 16)).ToArray();
}
