using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;
using NativeInstruction = Iced.Intel.Instruction;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

// A registered core-library throw helper is unavailable in the executing CLR.
// Lift its complete, proven exception construction instead of changing access
// flags or guessing a message from the helper's name. Metadata guards remain
// shared image storage; the public constructor must call the very same base
// constructor with the very same arguments and final HResult as the factory.
internal static class NativeRegisteredExceptionRecovery
{
    internal const string PlansKey = "NativeRegisteredExceptionPlans";
    internal sealed record Plan(MethodAnalysisContext Target, MethodAnalysisContext Constructor, string? ParamName, string Message,
        FieldAnalysisContext FactoryGuard, FieldAnalysisContext NameGuard, int NameInitializationCount, bool InitializesAllocatedClass);
    internal sealed record Evidence(Func<ulong, int, byte[]?> Code, Func<ulong, int, byte[]?> Data,
        Func<ulong, IOperand?> Metadata, Func<ulong, FieldAnalysisContext?> Guard,
        Func<ulong, bool> Initializer, Func<ulong, bool> Allocator,
        Func<ulong, bool> NullRaiser, Func<ulong, bool> StackReset, Func<ulong, bool> AllocatorInitializesClass,
        Func<ulong, IReadOnlyCollection<ulong>?> InitializedSlots, Func<ulong, ulong, bool>? WriteBarrier = null);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<MethodAnalysisContext, Plan?>> Cache = new();

    internal static void Run(MethodAnalysisContext context, Func<MethodAnalysisContext, Plan?>? find = null)
    {
        var graph = context.ControlFlowGraph!;
        var plans = new Dictionary<Instruction, Plan>();
        context.PutExtraData(PlansKey, plans);
        var changed = false;
        foreach (var block in graph.Blocks.ToArray())
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var call = block.Instructions[index];
            if (call is not { OpCode: OpCode.CallVoid, IsVirtualCall: false, HasNativeReturnBuffer: false,
                    Operands: [MethodAnalysisContext target] }
                || !ValidMethod(target) || !target.IsStatic || !target.IsVoid || target.Parameters.Count != 0) continue;
            var plan = find != null ? find(target) : Cache.GetValue(context.AppContext, _ => new()).GetOrAdd(target, Find);
            if (plan == null || !ReferenceEquals(plan.Target, target)) continue;
            plans.Add(call, plan);
            call.IsNonReturning = true;
            if (index + 1 < block.Instructions.Count) block.Instructions.RemoveRange(index + 1, block.Instructions.Count - index - 1);
            foreach (var successor in block.Successors) successor.Predecessors.Remove(block);
            block.Successors.Clear(); block.Successors.Add(graph.ExitBlock);
            if (!graph.ExitBlock.Predecessors.Contains(block)) graph.ExitBlock.Predecessors.Add(block);
            block.CalculateBlockType(); changed = true; break;
        }
        if (changed)
        {
            graph.RemoveUnreachableBlocks(); context.DominatorInfo = new DominatorInfo(graph);
        }
    }

    internal static bool TryEmit(MethodAnalysisContext context, Instruction call, MethodDefinition method)
    {
        if (context.GetExtraData<Dictionary<Instruction, Plan>>(PlansKey) is not { } plans || !plans.TryGetValue(call, out var plan)) return false;
        if (call is not { OpCode: OpCode.CallVoid, IsVirtualCall: false, HasNativeReturnBuffer: false, IsNonReturning: true,
                Operands: [MethodAnalysisContext target] } || !ReferenceEquals(target, plan.Target))
            throw new DecompilerException("The proven exception helper call changed before emission");
        Emit(method, plan); return true;
    }

    internal static void Emit(MethodDefinition method, Plan plan)
    {
        var module = method.DeclaringModule!;
        var il = method.CilMethodBody!.Instructions;
        var barrier = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Thread")
            .CreateMemberReference("MemoryBarrier", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        // Each dead metadata initialization retains its publication fence,
        // followed by the native explicit locked-zero fence when present.
        if (plan.ParamName != null) il.Add(CilOpCodes.Call, barrier); // the indexed helper's message metadata load
        Guard(plan.FactoryGuard, 1);
        if (plan.InitializesAllocatedClass)
        {
            il.Add(CilOpCodes.Ldtoken, plan.Constructor.DeclaringType!.ToTypeSignature().ToTypeDefOrRef());
            var initializer = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
                .CreateMemberReference("RunClassConstructor", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                    [module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
            il.Add(CilOpCodes.Call, initializer);
        }
        Guard(plan.NameGuard, plan.NameInitializationCount);
        if (plan.ParamName == null) il.Add(CilOpCodes.Ldnull);
        else il.Add(CilOpCodes.Ldstr, plan.ParamName);
        il.Add(CilOpCodes.Ldstr, plan.Message);
        il.Add(CilOpCodes.Newobj, plan.Constructor.ToMethodDescriptor());
        il.Add(CilOpCodes.Call, barrier); // the throw's hidden metadata load
        il.Add(CilOpCodes.Throw);

        void Guard(FieldAnalysisContext field, int count)
        {
            var done = new CilInstruction(CilOpCodes.Nop);
            il.Add(CilOpCodes.Ldsfld, field.ToFieldDescriptor()); il.Add(CilOpCodes.Brtrue, done.CreateLabel());
            for (var index = 0; index < count; index++)
            { il.Add(CilOpCodes.Call, barrier); il.Add(CilOpCodes.Call, barrier); }
            il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, field.ToFieldDescriptor()); il.Add(done);
        }
    }

    private static Plan? Find(MethodAnalysisContext target)
    {
        var app = target.AppContext;
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || X86RuntimeMetadataProtocol.Get(app) is not { } protocol) return null;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        return Find(target, new Evidence(ReadCode,
            (address, length) => pe.TryReadReadOnlyUnrelocatedBytes(address, length, out var bytes) ? bytes : null,
            Metadata, address => MetadataInitializationFlagRecovery.GetField(app, address),
            address => address != 0 && (address == protocol.Initializer || address == protocol.InlineThunk),
            address => address != 0 && (address == keys.il2cpp_object_new || address == keys.il2cpp_vm_object_new || address == keys.il2cpp_codegen_object_new),
            address => ThrowHelperRecovery.GetThrownException(app, address)?.FullName == "System.NullReferenceException",
            address => X86ExceptionHelpers.GetStackResetRaiser(app, address) is { } reset
                && ThrowHelperRecovery.MatchesStackResetLayout(app.SystemTypes.SystemExceptionType, reset),
            address => X86ObjectAllocatorInitialization.Prove(app, address),
            address => MetadataInitializationFlagRecovery.GetField(app, address) is { } guard
                ? MetadataInitializationFlagRecovery.GetProvenSlotsForFlag(app, guard) : null,
            (flag, bitmap) => WriteBarrierRecovery.GetBarrierInfo(app) is { FlagAddress: not 0, BitmapAddress: not 0 } barrier
                && flag == barrier.FlagAddress && bitmap == barrier.BitmapAddress));

        byte[]? ReadCode(ulong address, int length)
        {
            if (!pe.TryReadReadOnlyExecutableBytes(address, length, out var bytes)) return null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
            while (decoder.IP < address + (ulong)length)
            { var instruction = decoder.Decode(); if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return null; }
            return bytes;
        }
        IOperand? Metadata(ulong address)
        {
            if (address % 8 != 0 || !pe.TryReadUnrelocatedWritableImageBytes(address, 8, out var bytes)) return null;
            var encoded = BitConverter.ToUInt64(bytes, 0);
            if (encoded > uint.MaxValue || (encoded & 1) == 0
                || MetadataUsage.DecodeMetadataUsage(encoded, address, app.LibCpp2IlContext) is not { IsValid: true } usage
                || !protocol.ProvenKinds.Contains(usage.Type)) return null;
            return usage.Type switch
            {
                MetadataUsageType.StringLiteral => new StringLiteral(usage.AsLiteral()),
                MetadataUsageType.TypeInfo when app.ResolveIl2CppType(usage.AsType()) is { } type && MetadataValueProof.IsClosedClassToken(type) => type,
                MetadataUsageType.MethodDef or MetadataUsageType.MethodRef => app.ResolveContextForMethod(usage),
                _ => null,
            };
        }
    }

    internal static Plan? Find(MethodAnalysisContext target, Evidence evidence)
    {
        var app = target.AppContext;
        if (!ValidMethod(target) || !target.IsStatic || !target.IsVoid || target.Parameters.Count != 0
            || target.DeclaringType?.DeclaringAssembly.Name != "mscorlib"
            || target.DeclaringType.Methods.Any(method => method.Name == ".cctor")) return null;
        if (FindDefault(target, evidence) is { } defaultPlan) return defaultPlan;
        if (Read(target.UnderlyingPointer, RaiserTemplate.Length) is not { } raiser
            || !Match(raiser, Raiser, instruction => instruction.Code == Code.Lea_r32_m)
            || !evidence.Initializer(raiser[3].NearBranchTarget) || !evidence.Initializer(raiser[10].NearBranchTarget)
            || !evidence.StackReset(raiser[13].NearBranchTarget)
            || evidence.Metadata(raiser[2].IPRelativeMemoryAddress) is not StringLiteral message
            || evidence.Metadata(raiser[8].IPRelativeMemoryAddress) is not MethodAnalysisContext
            || raiser[6].MemoryDisplacement64 > 23) return null;
        var argument = (int)raiser[6].MemoryDisplacement64;
        if (MethodAt(raiser[7].NearBranchTarget) is not { IsStatic: true, ReturnType.FullName: "System.ArgumentOutOfRangeException", Parameters.Count: 2 } factory
            || factory.Parameters[0].ParameterType.FullName != "System.ExceptionArgument" || factory.Parameters[1].ParameterType.FullName != "System.String"
            || !ReferenceEquals(factory.DeclaringType, target.DeclaringType)
            || Read(factory.UnderlyingPointer, FactoryTemplate.Length) is not { } body
            || !Match(body, Factory, instruction => instruction.Code == Code.Mov_rm32_imm32)
            || !evidence.Initializer(body[9].NearBranchTarget) || !evidence.Allocator(body[17].NearBranchTarget)
            || !evidence.NullRaiser(body[^1].NearBranchTarget)
            || evidence.Metadata(body[8].IPRelativeMemoryAddress) is not TypeAnalysisContext exceptionType
            || !ReferenceEquals(evidence.Metadata(body[15].IPRelativeMemoryAddress), exceptionType)
            || !ReferenceEquals(exceptionType, factory.ReturnType)
            || !CanInitializeHierarchy(exceptionType, evidence.AllocatorInitializesClass(body[17].NearBranchTarget))
            || ValidGuard(body[4].IPRelativeMemoryAddress) is not { } factoryGuard
            || evidence.InitializedSlots(body[4].IPRelativeMemoryAddress)?.Contains(body[8].IPRelativeMemoryAddress) != true
            || body[11].IPRelativeMemoryAddress != body[4].IPRelativeMemoryAddress) return null;
        var hresult = exceptionType.BaseType?.Fields.SingleOrDefault(field => field.Name is "_HResult" or "m_HResult")
            ?? app.SystemTypes.SystemExceptionType.Fields.SingleOrDefault(field => field.Name is "_HResult" or "m_HResult");
        var store = body.Single(instruction => instruction.Code == Code.Mov_rm32_imm32);
        if (hresult is not { IsStatic: false, FieldType.FullName: "System.Int32" }
            || store.MemoryDisplacement64 != (ulong)hresult.Offset
            || MethodAt(body[25].NearBranchTarget) is not { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters.Count: 2 } baseCtor
            || !ReferenceEquals(baseCtor.DeclaringType, exceptionType.BaseType)
            || baseCtor.Parameters.Any(parameter => parameter.ParameterType.FullName != "System.String")) return null;
        var constructors = exceptionType.Methods.Where(method => method.Name == ".ctor" && !method.IsStatic && method.IsVoid
            && method.Parameters.Select(parameter => parameter.ParameterType.FullName).SequenceEqual(new[] { "System.String", "System.String" })).ToArray();
        if (constructors is not [{ Visibility: MethodAttributes.Public } constructor] || !ValidMethod(constructor)
            || Read(constructor.UnderlyingPointer, ConstructorTemplate.Length) is not { } ctor
            || !Match(ctor, Constructor, instruction => instruction.Code == Code.Mov_rm32_imm32)
            || ctor[7].NearBranchTarget != baseCtor.UnderlyingPointer
            || ctor[8].MemoryDisplacement64 != (ulong)hresult.Offset) return null;
        if (MethodAt(body[14].NearBranchTarget) is not { IsStatic: true, ReturnType.FullName: "System.String", Parameters.Count: 1 } names
            || names.Parameters[0].ParameterType.FullName != "System.ExceptionArgument"
            || !ReferenceEquals(names.DeclaringType, target.DeclaringType)
            || ReadNames(names.UnderlyingPointer, argument, evidence, Read) is not { } name) return null;
        return new Plan(target, constructor, name.Text, message.Value, factoryGuard, name.Guard, name.Count,
            evidence.AllocatorInitializesClass(body[17].NearBranchTarget));

        List<NativeInstruction>? Read(ulong address, int length) => evidence.Code(address, length) is { Length: var count } bytes && count == length ? Decode(bytes, address) : null;
        MethodAnalysisContext? MethodAt(ulong address)
        {
            if (!app.MethodsByAddress.TryGetValue(address, out var methods)) return null;
            var matches = methods.Where(ValidMethod).ToArray(); return matches.Length == 1 ? matches[0] : null;
        }
        FieldAnalysisContext? ValidGuard(ulong address) => Guard(evidence.Guard(address));
    }

    private static Plan? FindDefault(MethodAnalysisContext target, Evidence evidence)
    {
        var app = target.AppContext;
        // The parameterless factory embeds an image literal. Calling the host's
        // parameterless constructor would instead choose a localized message.
        // Prove that the public two-string constructor differs only by writing
        // a null parameter name into the newly allocated, zeroed exception.
        if (Read(target.UnderlyingPointer, DefaultRaiserTemplate.Length) is not { } raiser
            || !Match(raiser, DefaultRaiser)
            || !evidence.Initializer(raiser[6].NearBranchTarget) || !evidence.StackReset(raiser[9].NearBranchTarget)
            || evidence.Metadata(raiser[4].IPRelativeMemoryAddress) is not MethodAnalysisContext
            || MethodAt(raiser[3].NearBranchTarget) is not { IsStatic: true, ReturnType.FullName: "System.Exception", Parameters.Count: 0 } factory
            || !ReferenceEquals(factory.DeclaringType, target.DeclaringType)
            || Read(factory.UnderlyingPointer, DefaultFactoryTemplate.Length) is not { } body
            || !Match(body, DefaultFactory, instruction => instruction.Code == Code.Mov_rm32_imm32)
            || !evidence.Initializer(body[5].NearBranchTarget) || !evidence.Initializer(body[16].NearBranchTarget)
            || !evidence.Allocator(body[9].NearBranchTarget) || !evidence.NullRaiser(body[28].NearBranchTarget)
            || evidence.Metadata(body[4].IPRelativeMemoryAddress) is not TypeAnalysisContext { FullName: "System.ArgumentOutOfRangeException" } exceptionType
            || !ReferenceEquals(evidence.Metadata(body[8].IPRelativeMemoryAddress), exceptionType)
            || !CanInitializeHierarchy(exceptionType, evidence.AllocatorInitializesClass(body[9].NearBranchTarget))
            || Guard(evidence.Guard(body[2].IPRelativeMemoryAddress)) is not { } factoryGuard
            || body[7].IPRelativeMemoryAddress != body[2].IPRelativeMemoryAddress
            || evidence.InitializedSlots(body[2].IPRelativeMemoryAddress)?.Contains(body[4].IPRelativeMemoryAddress) != true
            || Guard(evidence.Guard(body[13].IPRelativeMemoryAddress)) is not { } messageGuard
            || body[18].IPRelativeMemoryAddress != body[13].IPRelativeMemoryAddress
            || body[19].IPRelativeMemoryAddress != body[15].IPRelativeMemoryAddress
            || evidence.InitializedSlots(body[13].IPRelativeMemoryAddress)?.Contains(body[15].IPRelativeMemoryAddress) != true
            || evidence.Metadata(body[15].IPRelativeMemoryAddress) is not StringLiteral message
            || MethodAt(body[22].NearBranchTarget) is not { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters.Count: 1 } commonCtor
            || !ReferenceEquals(commonCtor.DeclaringType, exceptionType.BaseType?.BaseType)
            || commonCtor.Parameters[0].ParameterType.FullName != "System.String") return null;
        var hresult = app.SystemTypes.SystemExceptionType.Fields.SingleOrDefault(field => field.Name is "_HResult" or "m_HResult");
        var paramName = exceptionType.BaseType!.Fields.SingleOrDefault(field => field.Name is "_paramName" or "m_paramName");
        var constructors = exceptionType.Methods.Where(method => method.Name == ".ctor" && !method.IsStatic && method.IsVoid
            && method.Parameters.Select(parameter => parameter.ParameterType.FullName).SequenceEqual(new[] { "System.String", "System.String" })).ToArray();
        if (hresult is not { IsStatic: false, FieldType.FullName: "System.Int32" }
            || paramName is not { IsStatic: false, FieldType.FullName: "System.String" }
            || body[24].MemoryDisplacement64 != (ulong)hresult.Offset
            || constructors is not [{ Visibility: MethodAttributes.Public } constructor] || !ValidMethod(constructor)
            || Read(constructor.UnderlyingPointer, ConstructorTemplate.Length) is not { } ctor
            || !Match(ctor, Constructor, instruction => instruction.Code == Code.Mov_rm32_imm32)
            || ctor[8].MemoryDisplacement64 != (ulong)hresult.Offset
            || MethodAt(ctor[7].NearBranchTarget) is not { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters.Count: 2 } baseCtor
            || !ReferenceEquals(baseCtor.DeclaringType, exceptionType.BaseType)
            || baseCtor.Parameters.Any(parameter => parameter.ParameterType.FullName != "System.String")
            || Read(baseCtor.UnderlyingPointer, BaseConstructorTemplate.Length) is not { } baseBody
            || !Match(baseBody, BaseConstructor, instruction => instruction.Code == Code.Mov_rm32_imm32
                || instruction.Code == Code.Lea_r64_m && instruction.MemoryBase == Iced.Intel.Register.RDI)
            || baseBody[6].NearBranchTarget != commonCtor.UnderlyingPointer
            || baseBody[8].MemoryDisplacement64 != (ulong)paramName.Offset
            || baseBody[26].MemoryDisplacement64 != (ulong)hresult.Offset
            || evidence.WriteBarrier?.Invoke(baseBody[7].IPRelativeMemoryAddress, baseBody[12].IPRelativeMemoryAddress) != true) return null;
        return new Plan(target, constructor, null, message.Value, factoryGuard, messageGuard, 1,
            evidence.AllocatorInitializesClass(body[9].NearBranchTarget));

        List<NativeInstruction>? Read(ulong address, int length) => evidence.Code(address, length) is { Length: var count } bytes && count == length ? Decode(bytes, address) : null;
        MethodAnalysisContext? MethodAt(ulong address)
        {
            if (!app.MethodsByAddress.TryGetValue(address, out var methods)) return null;
            var matches = methods.Where(ValidMethod).ToArray(); return matches.Length == 1 ? matches[0] : null;
        }
    }

    private static (string Text, FieldAnalysisContext Guard, int Count)? ReadNames(ulong address, int argument, Evidence evidence,
        Func<ulong, int, List<NativeInstruction>?> read)
    {
        // Specialize only the exact constant path. The complete guarded
        // initialization prefix and unsigned dispatcher are proved first;
        // the selected immutable table entry must reach a complete pure leaf.
        if (read(address, NamePrefixTemplate.Length) is not { } prefix || !Match(prefix, NamePrefix)
            || Guard(evidence.Guard(prefix[2].IPRelativeMemoryAddress)) is not { } guard) return null;
        var position = prefix[^1].NextIP; var count = 0; var slots = new HashSet<ulong>();
        while (count < 64)
        {
            if (read(position, 7) is not [{ Mnemonic: Mnemonic.Lea }]) break;
            if (read(position, NameInitializeTemplate.Length) is not { } init || !Match(init, NameInitialize)
                || !evidence.Initializer(init[1].NearBranchTarget)
                || evidence.Metadata(init[0].IPRelativeMemoryAddress) == null) return null;
            slots.Add(init[0].IPRelativeMemoryAddress); count++; position = init[^1].NextIP;
        }
        if (count == 0 || read(position, NameDispatchTemplate.Length) is not { } dispatch
            || !Match(dispatch, NameDispatch, instruction => instruction.Code == Code.Mov_r32_rm32)
            || dispatch[0].IPRelativeMemoryAddress != prefix[2].IPRelativeMemoryAddress
            || prefix[4].NearBranchTarget != dispatch[1].IP
            || argument > dispatch[1].Immediate8to32) return null;
        if (evidence.InitializedSlots(prefix[2].IPRelativeMemoryAddress) is not { } initializedSlots
            || !slots.IsSubsetOf(initializedSlots)) return null;
        var image = dispatch[3].IPRelativeMemoryAddress;
        var table = unchecked(image + dispatch[4].MemoryDisplacement64);
        var entries = (int)dispatch[1].Immediate8to32 + 1;
        if (entries is < 1 or > 64 || evidence.Data(table, entries * 4) is not { } data || data.Length != entries * 4
            || read(image + BitConverter.ToUInt32(data, argument * 4), NameLeafTemplate.Length) is not { } leaf
            || !Match(leaf, NameLeaf) || !slots.Contains(leaf[0].IPRelativeMemoryAddress)
            || evidence.Metadata(leaf[0].IPRelativeMemoryAddress) is not StringLiteral text || text.Value.Length == 0) return null;
        return (text.Value, guard, count);
    }

    private static FieldAnalysisContext? Guard(FieldAnalysisContext? field) => field is { IsStatic: true, FieldType.FullName: "System.Byte" }
        && field.DeclaringType.DeclaringAssembly.Name == MetadataInitializationFlagRecovery.AssemblyName ? field : null;
    private static bool ValidMethod(MethodAnalysisContext method) => method.UnderlyingPointer != 0 && !method.IsAbstract && !method.IsVirtual
        && method.GenericParameters.Count == 0 && method.DeclaringType?.GenericParameters.Count == 0
        && (method.Attributes & MethodAttributes.PinvokeImpl) == 0
        && (method.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) == 0;
    private static bool CanInitializeHierarchy(TypeAnalysisContext type, bool initializesAllocatedClass)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (var current = type; current != null; current = current.BaseType)
            if (!seen.Add(current) || current.Methods.Any(method => method.Name == ".cctor")
                && !(ReferenceEquals(current, type) ? initializesAllocatedClass : (current.Attributes & TypeAttributes.BeforeFieldInit) != 0)) return false;
        return true;
    }

    internal static List<NativeInstruction> Decode(byte[] bytes, ulong address = 0)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<NativeInstruction>();
        while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result;
    }
    internal static bool Match(IReadOnlyList<NativeInstruction> body, IReadOnlyList<NativeInstruction> template,
        Func<NativeInstruction, bool>? variableDisplacement = null)
    {
        if (body.Count != template.Count) return false;
        var positions = body.Select((instruction, index) => (instruction.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        var expectedPositions = template.Select((instruction, index) => (instruction.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        for (var index = 0; index < body.Count; index++)
        {
            var actual = body[index]; var expected = template[index];
            if (actual.IsInvalid || actual.Code != expected.Code || actual.HasLockPrefix != expected.HasLockPrefix
                || actual.HasRepPrefix != expected.HasRepPrefix || actual.HasRepnePrefix != expected.HasRepnePrefix
                || actual.HasXacquirePrefix || actual.HasXreleasePrefix || actual.SegmentPrefix != expected.SegmentPrefix
                || actual.OpCount != expected.OpCount) return false;
            for (var operand = 0; operand < actual.OpCount; operand++)
            {
                var kind = actual.GetOpKind(operand);
                if (kind != expected.GetOpKind(operand)) return false;
                if (kind == OpKind.Register && actual.GetOpRegister(operand) != expected.GetOpRegister(operand)) return false;
                if (kind.IsImmediate() && actual.GetImmediate(operand) != expected.GetImmediate(operand)) return false;
                if (kind == OpKind.Memory && (actual.MemorySize != expected.MemorySize || actual.IsIPRelativeMemoryOperand != expected.IsIPRelativeMemoryOperand
                    || !actual.IsIPRelativeMemoryOperand && (actual.MemoryBase != expected.MemoryBase || actual.MemoryIndex != expected.MemoryIndex
                        || actual.MemoryIndexScale != expected.MemoryIndexScale || variableDisplacement?.Invoke(actual) != true && actual.MemoryDisplacement64 != expected.MemoryDisplacement64))) return false;
                if (kind == OpKind.NearBranch64 && actual.FlowControl != FlowControl.Call
                    && expectedPositions.TryGetValue(expected.NearBranchTarget, out var expectedTarget)
                    && (!positions.TryGetValue(actual.NearBranchTarget, out var actualTarget) || actualTarget != expectedTarget)) return false;
            }
        }
        return true;
    }

    // Relative calls and metadata slots are resolved independently above.
    // Every other byte role, register, effect and internal edge is fixed.
    internal static readonly byte[] RaiserTemplate = Hex("40534883ec20488d0db358ba02e89e9734fb4533c0488bd0418d480de84fffffff488d0d604dbe02488bd8e8809734fb488bd0488bcbe8759934fb");
    internal static readonly byte[] FactoryTemplate = Hex("48895c24084889742410574883ec20803deda4ef0200488bfa8bd97518488d0d243eb902e857bb35fbf0830c2400c605cea4ef020133d28bcbe8d2060000488b0d033eb902488bf0e8c3b033fb488bd84885c0742b4533c94c8bc6488bd7488bc8e81a30f0ff488b742438488bc3c7436002151380488b5c24304883c4205fc3e8fb9934fb");
    internal static readonly byte[] ConstructorTemplate = Hex("40534883ec20498bc04533c94c8bc2488bd9488bd0e8a6faffffc74360021513804883c4205bc3");
    private static readonly byte[] DefaultRaiserTemplate = Hex("40534883ec2033c9e823000000488d0dcc55be02488bd8e854a234fb488bd0488bcbe849a434fb");
    private static readonly byte[] DefaultFactoryTemplate = Hex("40534883ec20803df2aeef02007518488d0d3248b902e865c535fbf0830c2400c605d8aeef0201488b0d1a48b902e8ddba33fb488bd84885c07443803dcaa6ef02007518488d0dad11be02e830c535fbf0830c2400c605b0a6ef0201488b159511be024533c0488bcbe8621effff488bc3c74360021513804883c4205bc3e8fda334fb");
    private static readonly byte[] BaseConstructorTemplate = Hex("48895c2408574883ec20498bd8488bf94533c0e838e40e00833dd9b6fd02004c8d8790000000498918743649c1e80c488d0d5a1005034181e0ffff1f00418bc048c1e8064183e03f488d14c10f0d0a90488b02488bc84c0fabc1f0480fb10a75ef488b5c2430c74760570007804883c4205fc3");
    private static readonly byte[] NamePrefixTemplate = Hex("40534883ec20803deb9def02004863d90f85b0010000");
    private static readonly byte[] NameInitializeTemplate = Hex("488d0da340b902e84eb435fbf0830c2400");
    private static readonly byte[] NameDispatchTemplate = Hex("c605329cef020183fb170f874b010000488d15ca87f1fa8b8c9a94790e054803caffe1");
    private static readonly byte[] NameLeafTemplate = Hex("488b057f38b3024883c4205bc3");
    private static readonly List<NativeInstruction> Raiser = Decode(RaiserTemplate);
    private static readonly List<NativeInstruction> Factory = Decode(FactoryTemplate);
    private static readonly List<NativeInstruction> Constructor = Decode(ConstructorTemplate);
    private static readonly List<NativeInstruction> DefaultRaiser = Decode(DefaultRaiserTemplate);
    private static readonly List<NativeInstruction> DefaultFactory = Decode(DefaultFactoryTemplate);
    private static readonly List<NativeInstruction> BaseConstructor = Decode(BaseConstructorTemplate);
    private static readonly List<NativeInstruction> NamePrefix = Decode(NamePrefixTemplate);
    private static readonly List<NativeInstruction> NameInitialize = Decode(NameInitializeTemplate);
    private static readonly List<NativeInstruction> NameDispatch = Decode(NameDispatchTemplate);
    private static readonly List<NativeInstruction> NameLeaf = Decode(NameLeafTemplate);
    private static byte[] Hex(string text)
    {
        var bytes = new byte[text.Length / 2];
        for (var index = 0; index < bytes.Length; index++) bytes[index] = Convert.ToByte(text.Substring(index * 2, 2), 16);
        return bytes;
    }
}
