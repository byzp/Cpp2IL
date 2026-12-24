using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;
using NativeIns = Iced.Intel.Instruction;
using NativeReg = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

// Proves and recovers three classes of unmapped MSVC/IL2CPP outlined helper functions:
//  1. Outlined shared reference-type `List<T>::get_Item(int)` (`0x180003AF0`-shaped).
//  2. Outlined Unity internal-call dispatch wrappers (`sub rsp, N; mov rax, [cache]; ...; jmp rax`).
//  3. Per-TU inline class-init + pure tail-forwarding wrappers (`0x180757A70`-shaped).
internal static class NativeOutlinedHelperRecovery
{
    internal sealed record OutlinedStaticGetter(TypeAnalysisContext OwnerType, FieldAnalysisContext Field, MethodAnalysisContext? UniqueGetter);

    private sealed class AppCache
    {
        internal readonly ConcurrentDictionary<ulong, bool> ListGetItem = new();
        internal readonly ConcurrentDictionary<ulong, MethodAnalysisContext?> OutlinedIcall = new();
        internal readonly ConcurrentDictionary<ulong, MethodAnalysisContext?> TailWrapper = new();
        internal readonly ConcurrentDictionary<ulong, OutlinedStaticGetter?> StaticGetter = new();
        internal readonly ConcurrentDictionary<ulong, bool> VirtInvoker0 = new();
        internal readonly ConcurrentDictionary<ulong, MethodAnalysisContext?> MathHelper = new();
    }

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, AppCache> Caches = new();

    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet
            || method.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention)
            return false;

        var cfg = method.ControlFlowGraph;
        if (cfg == null) return false;

        var cache = Caches.GetValue(method.AppContext, _ => new AppCache());
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var changed = false;

        foreach (var call in cfg.Instructions.ToArray())
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
                || call.Operands.Count == 0 || call.Operands[0] is not Immediate { UnsignedValue: var targetVa } || targetVa == 0
                || method.AppContext.MethodsByAddress.ContainsKey(targetVa))
                continue;

            if (TryRecoverListGetItem(method, call, targetVa, convention, cache))
            {
                changed = true;
                continue;
            }

            if (TryRecoverStaticGetter(method, cfg, call, targetVa, convention, cache))
            {
                changed = true;
                continue;
            }

            if (TryRecoverVirtInvoker0(method, call, targetVa, convention, cache, definitions))
            {
                changed = true;
                continue;
            }

            if (TryRecoverDirectTarget(method, call, targetVa, convention, cache))
            {
                changed = true;
            }
        }

        if (changed)
        {
            CallResultRecovery.Run(method);
            IntegerCallArgumentRecovery.Run(method);
        }

        return changed;
    }

    internal static bool IsOutlinedStaticGetter(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return false;
        return Caches.GetValue(app, _ => new AppCache()).StaticGetter.GetOrAdd(address, va => ProveOutlinedStaticGetter(app, va)) != null;
    }

    internal static MethodAnalysisContext? GetOutlinedInternalCall(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return null;
        return Caches.GetValue(app, _ => new AppCache()).OutlinedIcall.GetOrAdd(address, va => ProveOutlinedInternalCall(app, va));
    }

    internal static MethodAnalysisContext? GetTailForwardingTarget(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return null;
        return Caches.GetValue(app, _ => new AppCache()).TailWrapper.GetOrAdd(address, va => ProveTailForwardingWrapper(app, va));
    }

    internal static bool IsOutlinedListGetItem(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return false;
        return Caches.GetValue(app, _ => new AppCache()).ListGetItem.GetOrAdd(address, va => ProveOutlinedListGetItem(app, va));
    }

    private static bool HasValidNativeArgumentLayout(ISIL.Instruction call)
    {
        if (call.NativeArgumentRegisters is not { Count: > 0 } regs) return false;
        var argBase = call.OpCode == OpCode.Call ? 2 : 1;
        var stackCount = call.NativeStackArgumentOffsets?.Count ?? 0;
        return call.Operands.Count == argBase + regs.Count + stackCount;
    }

    private static bool TryRecoverListGetItem(MethodAnalysisContext method, ISIL.Instruction call, ulong targetVa,
        X64CallingConventionResolver convention, AppCache cache)
    {
        if (call.OpCode != OpCode.Call || call.Operands.Count < 4 || call.Operands[1] is not LocalVariable result)
            return false;
        if (!cache.ListGetItem.GetOrAdd(targetVa, va => ProveOutlinedListGetItem(method.AppContext, va)))
            return false;
        if (!HasValidNativeArgumentLayout(call))
            return false;

        var regs = call.NativeArgumentRegisters!;
        var rcxPos = regs.IndexOf("rcx");
        var rdxPos = regs.IndexOf("rdx");
        if (rcxPos < 0 || rdxPos < 0)
            return false;

        // Look up rcx (List<T>) and rdx (int index) by register name so earlier CallArgumentTrimmer
        // passes (e.g. inside WriteBarrierRecovery removing unread r8/r9) do not break recovery.
        if (call.Operands[2 + rcxPos] is not LocalVariable { Type: GenericInstanceTypeAnalysisContext listGit } listLocal)
            return false;
        if (listGit.GenericType.FullName != "System.Collections.Generic.List`1" || listGit.GenericArguments.Count != 1)
            return false;
        var elemType = listGit.GenericArguments[0];
        if (elemType.IsValueType || !MetadataValueProof.IsClosedClassToken(elemType))
            return false;

        var indexOp = call.Operands[2 + rdxPos];
        if (!NativeMethodInfoDispatchRecovery.Compatible(indexOp, method.AppContext.SystemTypes.SystemInt32Type)
            && !NativeSharedCallRecovery.DwordInput(method, call, indexOp))
            return false;

        var baseGetItem = listGit.GenericType.Methods.FirstOrDefault(m => m.Name == "get_Item" && !m.IsStatic
            && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.Int32");
        if (baseGetItem == null) return false;

        var concreteGetItem = new ConcreteGenericMethodAnalysisContext(baseGetItem, [elemType], []);
        if (result.Register.Name != "rax") return false;

        call.SetOperands(concreteGetItem, result, listLocal, indexOp);
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
        result.Type = elemType;
        return true;
    }

    private static bool TryRecoverDirectTarget(MethodAnalysisContext method, ISIL.Instruction call, ulong targetVa,
        X64CallingConventionResolver convention, AppCache cache)
    {
        var resolved = cache.OutlinedIcall.GetOrAdd(targetVa, va => ProveOutlinedInternalCall(method.AppContext, va))
            ?? cache.TailWrapper.GetOrAdd(targetVa, va => ProveTailForwardingWrapper(method.AppContext, va))
            ?? cache.MathHelper.GetOrAdd(targetVa, va => ProveUcrtPowf(method.AppContext, va));
        if (resolved == null || ReferenceEquals(resolved, method) || resolved.IsAbstract || convention.ReturnsViaHiddenBuffer(resolved))
            return false;

        if (!HasValidNativeArgumentLayout(call))
            return false;

        var totalArgs = (resolved.IsStatic ? 0 : 1) + resolved.Parameters.Count;
        // Outlined icall & tail-forwarding helpers take exact managed args (no trailing MethodInfo* required).
        if (resolved.IsVoid)
        {
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable retLocal
                && method.ControlFlowGraph!.Instructions.Any(i => !ReferenceEquals(i, call) && DeadCodeEliminator.UsedLocals(i).Contains(retLocal)))
                return false;
        }
        else
        {
            if (call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
                || result.Register.Name != convention.ReturnRegister(resolved).Name)
                return false;
        }

        var expectedSlots = convention.ResolveForManaged(resolved);
        if (expectedSlots.Length < totalArgs) return false;
        var mapped = new List<IOperand>(totalArgs);
        var argBase = call.OpCode == OpCode.Call ? 2 : 1;

        for (var i = 0; i < totalArgs; i++)
        {
            var slot = expectedSlots[i];
            IOperand rawArg;
            if (slot is ISIL.Register reg)
            {
                var regIdx = call.NativeArgumentRegisters!.IndexOf(reg.Name);
                if (regIdx < 0 || argBase + regIdx >= call.Operands.Count) return false;
                rawArg = call.Operands[argBase + regIdx];
            }
            else if (slot is StackOffset stk)
            {
                if (call.NativeStackArgumentOffsets == null) return false;
                var stkIdx = call.NativeStackArgumentOffsets.IndexOf(stk.Offset);
                if (stkIdx < 0 || argBase + call.NativeArgumentRegisters!.Count + stkIdx >= call.Operands.Count) return false;
                rawArg = call.Operands[argBase + call.NativeArgumentRegisters.Count + stkIdx];
            }
            else return false;

            var paramType = !resolved.IsStatic && i == 0
                ? (resolved.DeclaringType!.IsValueType ? new ByRefTypeAnalysisContext(resolved.DeclaringType) : resolved.DeclaringType)
                : resolved.Parameters[i - (resolved.IsStatic ? 0 : 1)].ParameterType;

            if (!NativeMethodInfoDispatchRecovery.Compatible(rawArg, paramType)
                && !NativeSharedCallRecovery.ScalarIntegerInput(method, call, rawArg, paramType))
                return false;
            mapped.Add(rawArg);
        }

        if (resolved.IsVoid)
        {
            call.OpCode = OpCode.CallVoid;
            var ops = new List<IOperand>(1 + mapped.Count) { resolved };
            ops.AddRange(mapped);
            call.SetOperands(ops);
        }
        else
        {
            var ops = new List<IOperand>(2 + mapped.Count) { resolved, call.Operands[1] };
            ops.AddRange(mapped);
            call.SetOperands(ops);
            if (call.Operands[1] is LocalVariable resLocal)
                resLocal.Type = resolved.ReturnType;
        }
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
        return true;
    }

    // Proves exact outlined reference-type List<T>::get_Item(int) body:
    //   sub rsp, N
    //   cmp edx, [rcx+sizeOff]
    //   jae oob                 -> xor ecx, ecx; call ThrowArgumentOutOfRange_IndexException
    //   mov rcx, [rcx+itemsOff]
    //   test rcx, rcx
    //   je nre                  -> call NRE
    //   cmp edx, [rcx+18h]
    //   jae ioore               -> call IOORE
    //   movsxd rax, edx
    //   mov rax, [rcx+rax*8+20h]
    //   add rsp, N
    //   ret
    private static bool ProveOutlinedListGetItem(ApplicationAnalysisContext app, ulong address)
    {
        if (app.AssembliesByName.TryGetValue("mscorlib", out var mscorlib)
            && mscorlib.GetTypeByFullName("System.Collections.Generic.List`1") is { } listType)
        {
            var itemsField = GenericInstanceFieldLayout.FindFieldAtOffset(listType, 0x10);
            var sizeField = GenericInstanceFieldLayout.FindFieldAtOffset(listType, 0x18);
            if (itemsField?.Name != "_items" || sizeField?.Name != "_size")
                return false;
        }
        else return false;

        var body = DecodeLinear(app, address, 64);
        if (body == null || body.Count < 12) return false;
        if (body[0].Mnemonic != Mnemonic.Sub || body[0].Op0Register != NativeReg.RSP || !body[0].Op1Kind.IsImmediate())
            return false;
        var frame = body[0].GetImmediate(1);

        // cmp edx, [rcx+18h]; jae oob
        if (body[1].Mnemonic != Mnemonic.Cmp || body[1].Op0Register != NativeReg.EDX || body[1].Op1Kind != OpKind.Memory
            || body[1].MemoryBase != NativeReg.RCX || body[1].MemoryIndex != NativeReg.None || body[1].MemoryDisplacement64 != 0x18)
            return false;
        if (body[2].Mnemonic != Mnemonic.Jae || body[2].Op0Kind != OpKind.NearBranch64) return false;
        var oobVa = body[2].NearBranchTarget;

        // mov rcx, [rcx+10h]; test rcx, rcx; je nre
        if (body[3].Mnemonic != Mnemonic.Mov || body[3].Op0Register != NativeReg.RCX || body[3].Op1Kind != OpKind.Memory
            || body[3].MemoryBase != NativeReg.RCX || body[3].MemoryIndex != NativeReg.None || body[3].MemoryDisplacement64 != 0x10)
            return false;
        if (body[4].Mnemonic != Mnemonic.Test || body[4].Op0Register != NativeReg.RCX || body[4].Op1Register != NativeReg.RCX)
            return false;
        if (body[5].Mnemonic != Mnemonic.Je || body[5].Op0Kind != OpKind.NearBranch64) return false;
        var nreVa = body[5].NearBranchTarget;

        // cmp edx, [rcx+18h]; jae ioore
        if (body[6].Mnemonic != Mnemonic.Cmp || body[6].Op0Register != NativeReg.EDX || body[6].Op1Kind != OpKind.Memory
            || body[6].MemoryBase != NativeReg.RCX || body[6].MemoryIndex != NativeReg.None || body[6].MemoryDisplacement64 != 0x18)
            return false;
        if (body[7].Mnemonic != Mnemonic.Jae || body[7].Op0Kind != OpKind.NearBranch64) return false;
        var iooreVa = body[7].NearBranchTarget;

        // movsxd rax, edx; mov rax, [rcx+rax*8+20h]; add rsp, frame; ret
        if (body[8].Mnemonic != Mnemonic.Movsxd || body[8].Op0Register != NativeReg.RAX || body[8].Op1Register != NativeReg.EDX)
            return false;
        if (body[9].Mnemonic != Mnemonic.Mov || body[9].Op0Register != NativeReg.RAX || body[9].Op1Kind != OpKind.Memory
            || body[9].MemoryBase != NativeReg.RCX || body[9].MemoryIndex != NativeReg.RAX || body[9].MemoryIndexScale != 8
            || body[9].MemoryDisplacement64 != 0x20)
            return false;
        if (body[10].Mnemonic != Mnemonic.Add || body[10].Op0Register != NativeReg.RSP || !body[10].Op1Kind.IsImmediate()
            || body[10].GetImmediate(1) != frame)
            return false;
        if (body[11].Mnemonic != Mnemonic.Ret) return false;

        // Verify throw paths: oob calls ThrowArgumentOutOfRange_IndexException, nre throws NRE, ioore throws IOORE.
        var oobBody = DecodeLinear(app, oobVa, 16);
        if (oobBody == null || oobBody.Count < 2
            || oobBody[0].Mnemonic != Mnemonic.Xor || oobBody[0].Op0Register != NativeReg.ECX || oobBody[0].Op1Register != NativeReg.ECX
            || oobBody[1].Mnemonic != Mnemonic.Call || oobBody[1].Op0Kind != OpKind.NearBranch64
            || !app.MethodsByAddress.TryGetValue(oobBody[1].NearBranchTarget, out var oobMethods)
            || !oobMethods.Any(m => m.Name == "ThrowArgumentOutOfRange_IndexException"))
            return false;

        var nreBody = DecodeLinear(app, nreVa, 16);
        if (nreBody == null || nreBody.Count < 1 || nreBody[0].Mnemonic != Mnemonic.Call || nreBody[0].Op0Kind != OpKind.NearBranch64
            || ThrowHelperRecovery.GetThrownException(app, nreBody[0].NearBranchTarget)?.FullName != "System.NullReferenceException")
            return false;

        var iooreBody = DecodeLinear(app, iooreVa, 16);
        if (iooreBody == null || iooreBody.Count < 1 || iooreBody[0].Mnemonic != Mnemonic.Call || iooreBody[0].Op0Kind != OpKind.NearBranch64
            || ThrowHelperRecovery.GetThrownException(app, iooreBody[0].NearBranchTarget)?.FullName != "System.IndexOutOfRangeException")
            return false;

        return true;
    }

    // Proves exact outlined Unity internal-call thunk:
    //   sub rsp, N; mov rax, [cache]; test rax, rax; jne disp;
    //   lea rcx, [nameVa]; call InternalCalls_Resolve; test rax, rax; je throwBlk; mov [cache], rax;
    //   disp: add rsp, N; jmp rax
    //   throwBlk: lea rcx, [nameVa]; call MissingMethodExceptionFactory; mov rcx, rax; xor edx, edx; call RaiseException
    private static MethodAnalysisContext? ProveOutlinedInternalCall(ApplicationAnalysisContext app, ulong address)
    {
        var keys = app.GetOrCreateKeyFunctionAddresses();
        if (keys.InternalCalls_Resolve == 0) return null;

        var body = DecodeLinear(app, address, 96);
        if (body == null || body.Count < 11) return null;
        if (body[0].Mnemonic != Mnemonic.Sub || body[0].Op0Register != NativeReg.RSP || !body[0].Op1Kind.IsImmediate())
            return null;
        var frame = body[0].GetImmediate(1);

        // mov rax, [cache]; test rax, rax; jne disp
        if (body[1].Mnemonic != Mnemonic.Mov || body[1].Op0Register != NativeReg.RAX || !body[1].IsIPRelativeMemoryOperand)
            return null;
        var cacheAddr = body[1].IPRelativeMemoryAddress;
        if (body[2].Mnemonic != Mnemonic.Test || body[2].Op0Register != NativeReg.RAX || body[2].Op1Register != NativeReg.RAX)
            return null;
        if (body[3].Mnemonic != Mnemonic.Jne || body[3].Op0Kind != OpKind.NearBranch64) return null;
        var dispAddr = body[3].NearBranchTarget;

        // lea rcx, [nameVa]; call InternalCalls_Resolve; test rax, rax; je throwAddr; mov [cache], rax
        if (body[4].Mnemonic != Mnemonic.Lea || body[4].Op0Register != NativeReg.RCX || !body[4].IsIPRelativeMemoryOperand)
            return null;
        var nameVa = body[4].IPRelativeMemoryAddress;
        if (body[5].Mnemonic != Mnemonic.Call || body[5].Op0Kind != OpKind.NearBranch64 || body[5].NearBranchTarget != keys.InternalCalls_Resolve)
            return null;
        if (body[6].Mnemonic != Mnemonic.Test || body[6].Op0Register != NativeReg.RAX || body[6].Op1Register != NativeReg.RAX)
            return null;
        if (body[7].Mnemonic != Mnemonic.Je || body[7].Op0Kind != OpKind.NearBranch64) return null;
        var throwAddr = body[7].NearBranchTarget;
        if (body[8].Mnemonic != Mnemonic.Mov || !body[8].IsIPRelativeMemoryOperand || body[8].IPRelativeMemoryAddress != cacheAddr
            || body[8].Op1Register != NativeReg.RAX)
            return null;

        // disp: add rsp, frame; jmp rax
        if (body[9].IP != dispAddr || body[9].Mnemonic != Mnemonic.Add || body[9].Op0Register != NativeReg.RSP
            || !body[9].Op1Kind.IsImmediate() || body[9].GetImmediate(1) != frame)
            return null;
        if (body[10].Mnemonic != Mnemonic.Jmp || body[10].Op0Kind != OpKind.Register || body[10].Op0Register != NativeReg.RAX)
            return null;

        // Verify throwAddr throws MissingMethodException(nameVa).
        var throwBody = DecodeLinear(app, throwAddr, 48);
        if (throwBody == null || throwBody.Count < 5) return null;
        if (throwBody[0].Mnemonic != Mnemonic.Lea || throwBody[0].Op0Register != NativeReg.RCX
            || !throwBody[0].IsIPRelativeMemoryOperand || throwBody[0].IPRelativeMemoryAddress != nameVa)
            return null;
        if (throwBody[1].Mnemonic != Mnemonic.Call || throwBody[1].Op0Kind != OpKind.NearBranch64
            || X86ExceptionHelpers.GetMessageFactory(app, throwBody[1].NearBranchTarget) is not
            {
                FullTypeName: "System.MissingMethodException",
                Kind: X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage
            })
            return null;
        if (throwBody[2].Mnemonic != Mnemonic.Mov || throwBody[2].Op0Register != NativeReg.RCX || throwBody[2].Op1Register != NativeReg.RAX)
            return null;
        if (throwBody[3].Mnemonic != Mnemonic.Xor || throwBody[3].Op0Register != NativeReg.EDX || throwBody[3].Op1Register != NativeReg.EDX)
            return null;
        if (throwBody[4].Mnemonic != Mnemonic.Call || throwBody[4].Op0Kind != OpKind.NearBranch64) return null;
        var raiseVa = throwBody[4].NearBranchTarget;
        if (raiseVa != keys.il2cpp_raise_exception && raiseVa != keys.il2cpp_vm_exception_raise
            && raiseVa != keys.il2cpp_codegen_raise_exception && X86ExceptionHelpers.GetStackResetRaiser(app, raiseVa) == null)
            return null;

        var name = ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(app, nameVa, 1024);
        if (name == null || name.Length == 0) return null;
        var resolved = KeyFunctionRecovery.ResolveInternalCallName(app, name);
        return resolved != null && !resolved.IsAbstract ? resolved : null;
    }

    // Proves per-TU inline class-init + pure tail-forwarding wrapper (e.g., 0x180757A70):
    // Saves 1-2 arg regs (rcx/rdx), runs optional metadata-init guard on TypeInfo(T),
    // runs .cctor guard on TypeInfo(T), zeroes hidden MethodInfo reg, restores arg regs + stack,
    // and tail-jumps to a unique static method M declared on T!
    private static MethodAnalysisContext? ProveTailForwardingWrapper(ApplicationAnalysisContext app, ulong address)
    {
        var keys = app.GetOrCreateKeyFunctionAddresses();
        if (X86ClassInitHelpers.GetInitializer(app) is not { } cctorInit) return null;

        var body = DecodeLinear(app, address, 128);
        if (body == null || body.Count < 10 || body.Count > 32) return null;

        var last = body[^1];
        if (last.Mnemonic != Mnemonic.Jmp || last.Op0Kind != OpKind.NearBranch64)
            return null;
        var tailTarget = last.NearBranchTarget;
        if (!app.MethodsByAddress.TryGetValue(tailTarget, out var candidates) || candidates.Count != 1)
            return null;
        var targetMethod = candidates[0];
        if (!targetMethod.IsStatic || targetMethod.DeclaringType == null || targetMethod.Parameters.Count != 2)
            return null;

        // Verify the wrapper matches the exact 2-arg pattern:
        //   mov [rsp+8], rbx; push rdi; sub rsp, 20h;
        //   cmp byte ptr [flag], 0; mov rbx, rdx; mov rdi, rcx; jne afterMeta;
        //   lea rcx, [typeSlot]; call initMeta; lock or [rsp], 0; mov [flag], 1;
        //   afterMeta:
        //   mov rcx, [typeSlot]; cmp dword ptr [rcx+completedOff], 0; jne afterCctor; call cctorInit;
        //   afterCctor:
        //   xor r8d, r8d; mov rdx, rbx; mov rcx, rdi; mov rbx, [rsp+30h]; add rsp, 20h; pop rdi; jmp tailTarget
        if (body.Count != 22) return null;
        if (body[0].Mnemonic != Mnemonic.Mov || body[0].Op0Kind != OpKind.Memory || body[0].MemoryBase != NativeReg.RSP || body[0].Op1Register != NativeReg.RBX) return null;
        if (body[1].Mnemonic != Mnemonic.Push || body[1].Op0Register != NativeReg.RDI) return null;
        if (body[2].Mnemonic != Mnemonic.Sub || body[2].Op0Register != NativeReg.RSP || body[2].GetImmediate(1) != 0x20) return null;
        if (body[3].Mnemonic != Mnemonic.Cmp || !body[3].IsIPRelativeMemoryOperand || body[3].GetImmediate(1) != 0) return null;
        var flagAddr = body[3].IPRelativeMemoryAddress;
        if (body[4].Mnemonic != Mnemonic.Mov || body[4].Op0Register != NativeReg.RBX || body[4].Op1Register != NativeReg.RDX) return null;
        if (body[5].Mnemonic != Mnemonic.Mov || body[5].Op0Register != NativeReg.RDI || body[5].Op1Register != NativeReg.RCX) return null;
        if (body[6].Mnemonic != Mnemonic.Jne || body[6].NearBranchTarget != body[11].IP) return null;
        if (body[7].Mnemonic != Mnemonic.Lea || body[7].Op0Register != NativeReg.RCX || !body[7].IsIPRelativeMemoryOperand) return null;
        var typeSlotAddr = body[7].IPRelativeMemoryAddress;
        if (body[8].Mnemonic != Mnemonic.Call || body[8].Op0Kind != OpKind.NearBranch64
            || (body[8].NearBranchTarget != keys.il2cpp_codegen_initialize_runtime_metadata
                && body[8].NearBranchTarget != keys.il2cpp_codegen_initialize_runtime_metadata_inline)) return null;
        if (!body[9].HasLockPrefix || body[9].Mnemonic != Mnemonic.Or || body[9].MemoryBase != NativeReg.RSP || body[9].GetImmediate(1) != 0) return null;
        if (body[10].Mnemonic != Mnemonic.Mov || !body[10].IsIPRelativeMemoryOperand || body[10].IPRelativeMemoryAddress != flagAddr || body[10].GetImmediate(1) != 1) return null;
        if (body[11].Mnemonic != Mnemonic.Mov || body[11].Op0Register != NativeReg.RCX || !body[11].IsIPRelativeMemoryOperand || body[11].IPRelativeMemoryAddress != typeSlotAddr) return null;
        if (body[12].Mnemonic != Mnemonic.Cmp || body[12].MemoryBase != NativeReg.RCX || (long)body[12].MemoryDisplacement64 != cctorInit.CompletedOffset || body[12].GetImmediate(1) != 0) return null;
        if (body[13].Mnemonic != Mnemonic.Jne || body[13].NearBranchTarget != body[15].IP) return null;
        if (body[14].Mnemonic != Mnemonic.Call || !X86ClassInitHelpers.IsClassInitializer(app, body[14].NearBranchTarget)) return null;
        if (body[15].Mnemonic != Mnemonic.Xor || body[15].Op0Register != NativeReg.R8D || body[15].Op1Register != NativeReg.R8D) return null;
        if (body[16].Mnemonic != Mnemonic.Mov || body[16].Op0Register != NativeReg.RDX || body[16].Op1Register != NativeReg.RBX) return null;
        if (body[17].Mnemonic != Mnemonic.Mov || body[17].Op0Register != NativeReg.RCX || body[17].Op1Register != NativeReg.RDI) return null;
        if (body[18].Mnemonic != Mnemonic.Mov || body[18].Op0Register != NativeReg.RBX || body[18].MemoryBase != NativeReg.RSP) return null;
        if (body[19].Mnemonic != Mnemonic.Add || body[19].Op0Register != NativeReg.RSP || body[19].GetImmediate(1) != 0x20) return null;
        if (body[20].Mnemonic != Mnemonic.Pop || body[20].Op0Register != NativeReg.RDI) return null;

        // Verify typeSlotAddr resolves to targetMethod.DeclaringType!
        var usage = app.LibCpp2IlContext.GetRawTypeGlobalByAddress(typeSlotAddr);
        if (usage is not { Type: MetadataUsageType.TypeInfo, IsValid: true }) return null;
        var slotType = app.ResolveIl2CppType(usage.AsType());
        if (slotType == null || !ReferenceEquals(slotType, targetMethod.DeclaringType)) return null;

        return targetMethod;
    }

    // Recognizer A: Outlined 0-arg static-field getters (optional metadata-init guard + optional cctor guard
    // + `mov rT, [typeSlot]; mov rS, [rT + 0xB8]; mov/movzx/movss/movsd retReg, [rS + fieldOff]; ret`).
    private static bool TryRecoverStaticGetter(MethodAnalysisContext method, Graphs.ISILControlFlowGraph cfg,
        ISIL.Instruction call, ulong targetVa, X64CallingConventionResolver convention, AppCache cache)
    {
        if (call.OpCode != OpCode.Call || call.Operands.Count < 2 || call.Operands[1] is not LocalVariable result)
            return false;
        var getter = cache.StaticGetter.GetOrAdd(targetVa, va => ProveOutlinedStaticGetter(method.AppContext, va));
        if (getter == null) return false;

        var expectedRetReg = getter.Field.FieldType.FullName is "System.Single" or "System.Double" ? "xmm0" : "rax";
        if (result.Register.Name != expectedRetReg) return false;

        if (getter.UniqueGetter != null && !ReferenceEquals(getter.UniqueGetter, method))
        {
            call.SetOperands(getter.UniqueGetter, result);
            call.NativeArgumentRegisters = null;
            call.NativeStackArgumentOffsets = null;
            result.Type = getter.Field.FieldType;
            return true;
        }

        // Emit optional RunClassConstructor before ldsfld when the owner has a .cctor not proven initialized yet.
        var block = cfg.FindBlockByInstruction(call);
        if (block != null && getter.OwnerType.Methods.Any(m => m.Name == ".cctor")
            && !ObjectAllocationRecovery.IsInitializedBefore(method, call, getter.OwnerType))
        {
            var idx = block.Instructions.IndexOf(call);
            if (idx >= 0)
                block.Instructions.Insert(idx, new ISIL.Instruction(call.Index, OpCode.RunClassConstructor, getter.OwnerType));
        }

        call.OpCode = OpCode.Move;
        call.SetOperands(result, new FieldReference(getter.Field, result, getter.Field.Offset));
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
        result.Type = getter.Field.FieldType;
        return true;
    }

    private static OutlinedStaticGetter? ProveOutlinedStaticGetter(ApplicationAnalysisContext app, ulong address)
    {
        var cctorInit = X86ClassInitHelpers.GetInitializer(app);
        if (cctorInit == null) return null;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var body = DecodeLinear(app, address, 96);
        if (body == null || body.Count < 4 || body.Count > 24) return null;
        if (body[^1].Mnemonic != Mnemonic.Ret) return null;

        var idx = 0;
        var hasFrame = false;
        long frameSize = 0;
        if (body[idx].Mnemonic == Mnemonic.Sub && body[idx].Op0Kind == OpKind.Register && body[idx].Op0Register == NativeReg.RSP
            && body[idx].Op1Kind.IsImmediate())
        {
            hasFrame = true;
            frameSize = unchecked((long)body[idx].GetImmediate(1));
            idx++;
        }

        ulong? typeSlotVa = null;
        // Optional metadata-init guard:
        //   cmp byte [flag], 0; jne afterMeta; lea rcx, [typeSlot]; call initMeta; lock or [rsp], 0; mov byte [flag], 1
        if (idx + 6 < body.Count && body[idx].Mnemonic == Mnemonic.Cmp && body[idx].IsIPRelativeMemoryOperand
            && body[idx].Op1Kind.IsImmediate() && body[idx].GetImmediate(1) == 0
            && body[idx + 1].Mnemonic == Mnemonic.Jne && body[idx + 1].NearBranchTarget == body[idx + 6].IP
            && body[idx + 2].Mnemonic == Mnemonic.Lea && body[idx + 2].Op0Register == NativeReg.RCX && body[idx + 2].IsIPRelativeMemoryOperand
            && body[idx + 3].Mnemonic == Mnemonic.Call && body[idx + 3].Op0Kind == OpKind.NearBranch64
            && (body[idx + 3].NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata
                || body[idx + 3].NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata_inline)
            && body[idx + 4].HasLockPrefix && body[idx + 4].Mnemonic == Mnemonic.Or && body[idx + 4].MemoryBase == NativeReg.RSP
            && body[idx + 5].Mnemonic == Mnemonic.Mov && body[idx + 5].IsIPRelativeMemoryOperand
            && body[idx + 5].IPRelativeMemoryAddress == body[idx].IPRelativeMemoryAddress
            && body[idx + 5].Op1Kind.IsImmediate() && body[idx + 5].GetImmediate(1) == 1)
        {
            typeSlotVa = body[idx + 2].IPRelativeMemoryAddress;
            idx += 6;
        }

        // Load TypeInfo* into rT: `mov rT, [typeSlot]`
        if (idx >= body.Count || body[idx].Mnemonic != Mnemonic.Mov || body[idx].Op0Kind != OpKind.Register
            || !body[idx].IsIPRelativeMemoryOperand || body[idx].Op0Register.GetSize() != 8)
            return null;
        var rT = body[idx].Op0Register;
        var loadedTypeSlot = body[idx].IPRelativeMemoryAddress;
        if (typeSlotVa != null && typeSlotVa.Value != loadedTypeSlot) return null;
        typeSlotVa = loadedTypeSlot;
        idx++;

        // Optional cctor-init guard:
        //   cmp dword [rT + CompletedOffset], 0; jne afterCctor; [mov rcx, rT]; call cctorInit; mov rT, [typeSlot]
        if (idx + 3 < body.Count && body[idx].Mnemonic == Mnemonic.Cmp && body[idx].Op0Kind == OpKind.Memory
            && body[idx].MemoryBase == rT && body[idx].MemoryIndex == NativeReg.None
            && (long)body[idx].MemoryDisplacement64 == cctorInit.CompletedOffset
            && body[idx].Op1Kind.IsImmediate() && body[idx].GetImmediate(1) == 0
            && body[idx + 1].Mnemonic == Mnemonic.Jne)
        {
            var afterTarget = body[idx + 1].NearBranchTarget;
            idx += 2;
            if (idx < body.Count && body[idx].Mnemonic == Mnemonic.Mov && body[idx].Op0Register == NativeReg.RCX && body[idx].Op1Register == rT)
                idx++;
            if (idx >= body.Count || body[idx].Mnemonic != Mnemonic.Call || !X86ClassInitHelpers.IsClassInitializer(app, body[idx].NearBranchTarget))
                return null;
            idx++;
            if (idx >= body.Count || body[idx].Mnemonic != Mnemonic.Mov || body[idx].Op0Register != rT
                || !body[idx].IsIPRelativeMemoryOperand || body[idx].IPRelativeMemoryAddress != typeSlotVa.Value)
                return null;
            idx++;
            if (idx >= body.Count || body[idx].IP != afterTarget) return null;
        }

        // `mov rS, [rT + 0xB8]` (static_fields)
        if (idx + 2 >= body.Count || body[idx].Mnemonic != Mnemonic.Mov || body[idx].Op0Kind != OpKind.Register
            || body[idx].Op0Register.GetSize() != 8 || body[idx].Op1Kind != OpKind.Memory
            || body[idx].MemoryBase != rT || body[idx].MemoryIndex != NativeReg.None
            || body[idx].MemoryDisplacement64 != 0xB8)
            return null;
        var rS = body[idx].Op0Register;
        idx++;

        // `mov/movzx/movsx/movss/movsd retReg, [rS + fieldOff]`
        var fieldLoad = body[idx];
        if (fieldLoad.Op0Kind != OpKind.Register || fieldLoad.Op1Kind != OpKind.Memory
            || fieldLoad.MemoryBase != rS || fieldLoad.MemoryIndex != NativeReg.None)
            return null;
        var isFpLoad = fieldLoad.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd;
        var isIntLoad = fieldLoad.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx;
        if (!isFpLoad && !isIntLoad) return null;
        if (isFpLoad && fieldLoad.Op0Register != NativeReg.XMM0) return null;
        if (isIntLoad && fieldLoad.Op0Register.GetFullRegister() != NativeReg.RAX) return null;
        var loadWidth = fieldLoad.MemorySize.GetSize();
        var fieldOff = checked((long)fieldLoad.MemoryDisplacement64);
        idx++;

        // Epilogue: `[add rsp, frameSize]; ret`
        if (hasFrame)
        {
            if (idx >= body.Count || body[idx].Mnemonic != Mnemonic.Add || body[idx].Op0Register != NativeReg.RSP
                || !body[idx].Op1Kind.IsImmediate() || unchecked((long)body[idx].GetImmediate(1)) != frameSize)
                return null;
            idx++;
        }
        if (idx != body.Count - 1 || body[idx].Mnemonic != Mnemonic.Ret) return null;

        // Resolve ownerType & exact static field at fieldOff.
        var usage = app.LibCpp2IlContext.GetRawTypeGlobalByAddress(typeSlotVa.Value);
        if (usage is not { Type: MetadataUsageType.TypeInfo, IsValid: true }) return null;
        var ownerType = app.ResolveIl2CppType(usage.AsType());
        if (ownerType == null || !MetadataValueProof.IsClosedClassToken(ownerType)) return null;

        FieldAnalysisContext? field;
        if (ownerType is GenericInstanceTypeAnalysisContext git)
            field = GenericInstanceFieldLayout.FindStaticFieldAtOffset(git, fieldOff);
        else
            field = ownerType.Fields.FirstOrDefault(f => f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0 && f.Offset == fieldOff);
        if (field == null) return null;

        var ft = field.FieldType;
        var expectedWidth = !ft.IsValueType ? 8 : NativeScalarValueLayout.Width(ft);
        if (expectedWidth == null || expectedWidth.Value != loadWidth) return null;
        var fieldIsFp = ft.FullName is "System.Single" or "System.Double";
        if (fieldIsFp != isFpLoad) return null;

        // Check for a unique 0-arg static getter `get_*` whose backing field matches `field`.
        MethodAnalysisContext? uniqueGetter = null;
        var getterCands = (ownerType is GenericInstanceTypeAnalysisContext g ? g.GenericType.Methods : ownerType.Methods)
            .Where(m => m.IsStatic && m.Parameters.Count == 0 && m.Name.StartsWith("get_") && m.GenericParameters.Count == 0)
            .Where(m =>
            {
                var propName = m.Name.Substring(4);
                return field.Name == $"<{propName}>k__BackingField"
                    || field.Name.Equals("_" + propName, StringComparison.OrdinalIgnoreCase)
                    || field.Name.Equals(propName, StringComparison.OrdinalIgnoreCase);
            })
            .ToArray();
        if (getterCands.Length == 1)
        {
            var gMethod = ownerType is GenericInstanceTypeAnalysisContext gInst
                ? new ConcreteGenericMethodAnalysisContext(getterCands[0], gInst.GenericArguments, [])
                : getterCands[0];
            if (NativeMethodInfoDispatchRecovery.SameType(gMethod.ReturnType, ft))
                uniqueGetter = gMethod;
        }

        return new OutlinedStaticGetter(ownerType, field, uniqueGetter);
    }

    // Recognizer B: IL2CPP 8-instruction `VirtFuncInvoker0` / `VirtActionInvoker0` thunk (`0x1800030A0`-shaped):
    //   mov r9, rdx; movzx edx, cx; add rdx, rdx; mov rcx, r9; mov rax, [r9];
    //   mov r8, [rax+rdx*8+138h]; mov rdx, [rax+rdx*8+140h]; jmp r8
    private static bool TryRecoverVirtInvoker0(MethodAnalysisContext method, ISIL.Instruction call, ulong targetVa,
        X64CallingConventionResolver convention, AppCache cache, Dictionary<LocalVariable, ISIL.Instruction> definitions)
    {
        if (!cache.VirtInvoker0.GetOrAdd(targetVa, va => ProveVirtInvoker0(method.AppContext, va)))
            return false;
        if (!HasValidNativeArgumentLayout(call)) return false;

        var regs = call.NativeArgumentRegisters!;
        var rcxPos = regs.IndexOf("rcx");
        var rdxPos = regs.IndexOf("rdx");
        if (rcxPos < 0 || rdxPos < 0) return false;

        var argBase = call.OpCode == OpCode.Call ? 2 : 1;
        var slotOp = MetadataValueProof.Origin(call.Operands[argBase + rcxPos], definitions);
        if (slotOp is not Immediate { Value: >= 0 and <= ushort.MaxValue } slotImm) return false;

        if (call.Operands[argBase + rdxPos] is not LocalVariable { Type: { IsValueType: false } receiverType } receiver)
            return false;
        if (receiverType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext
            or RuntimeTypeMetadataAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
            or RuntimeFieldInfoAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext)
            return false;

        var resolved = MetadataResolver.ResolveVTableSlot(method.AppContext, receiverType, (int)slotImm.Value);
        if (resolved == null || resolved.IsStatic || !resolved.IsVirtual || resolved.GenericParameters.Count != 0
            || resolved.Parameters.Count != 0 || convention.ReturnsViaHiddenBuffer(resolved))
            return false;

        if (resolved.IsVoid)
        {
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable retLocal
                && method.ControlFlowGraph!.Instructions.Any(i => !ReferenceEquals(i, call) && DeadCodeEliminator.UsedLocals(i).Contains(retLocal)))
                return false;
            call.OpCode = OpCode.CallVoid;
            call.IsVirtualCall = true;
            call.SetOperands(resolved, receiver);
        }
        else
        {
            if (call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
                || result.Register.Name != convention.ReturnRegister(resolved).Name)
                return false;
            call.IsVirtualCall = true;
            call.SetOperands(resolved, result, receiver);
            result.Type = resolved.ReturnType;
        }
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
        return true;
    }

    private static bool ProveVirtInvoker0(ApplicationAnalysisContext app, ulong address)
    {
        var body = DecodeLinear(app, address, 64);
        if (body == null || body.Count != 8) return false;
        if (body[0].Mnemonic != Mnemonic.Mov || body[0].Op0Register != NativeReg.R9 || body[0].Op1Register != NativeReg.RDX) return false;
        if (body[1].Mnemonic != Mnemonic.Movzx || body[1].Op0Register != NativeReg.EDX || body[1].Op1Register != NativeReg.CX) return false;
        if (body[2].Mnemonic != Mnemonic.Add || body[2].Op0Register != NativeReg.RDX || body[2].Op1Register != NativeReg.RDX) return false;
        if (body[3].Mnemonic != Mnemonic.Mov || body[3].Op0Register != NativeReg.RCX || body[3].Op1Register != NativeReg.R9) return false;
        if (body[4].Mnemonic != Mnemonic.Mov || body[4].Op0Register != NativeReg.RAX || body[4].Op1Kind != OpKind.Memory
            || body[4].MemoryBase != NativeReg.R9 || body[4].MemoryIndex != NativeReg.None || body[4].MemoryDisplacement64 != 0) return false;
        if (body[5].Mnemonic != Mnemonic.Mov || body[5].Op0Register != NativeReg.R8 || body[5].Op1Kind != OpKind.Memory
            || body[5].MemoryBase != NativeReg.RAX || body[5].MemoryIndex != NativeReg.RDX || body[5].MemoryIndexScale != 8
            || (long)body[5].MemoryDisplacement64 != MetadataResolver.VTableOffset64) return false;
        if (body[6].Mnemonic != Mnemonic.Mov || body[6].Op0Register != NativeReg.RDX || body[6].Op1Kind != OpKind.Memory
            || body[6].MemoryBase != NativeReg.RAX || body[6].MemoryIndex != NativeReg.RDX || body[6].MemoryIndexScale != 8
            || (long)body[6].MemoryDisplacement64 != MetadataResolver.VTableOffset64 + 8) return false;
        if (body[7].Mnemonic != Mnemonic.Jmp || body[7].Op0Kind != OpKind.Register || body[7].Op0Register != NativeReg.R8) return false;
        return true;
    }

    // Recognizer C: MSVC UCRT `powf(float, float)` -> `UnityEngine.Mathf::Pow(float, float)` (or `System.MathF::Pow`),
    // structurally proven by `punpckldq xmm1, xmm0` + IEEE-754 double kernel constants (1/3, ln(2), log(FLT_MAX)).
    private static MethodAnalysisContext? ProveUcrtPowf(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe) return null;
        if (!pe.TryReadReadOnlyExecutableBytes(address, 512, out var bytes) || bytes.Length < 64) return null;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var sawPunpck = false;
        var sawInfMask = false;
        var sawOneMask = false;
        var sawLn2 = false;
        var sawLogMax = false;
        for (var i = 0; i < 120 && decoder.IP < address + (ulong)bytes.Length; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) break;
            if (ins.Mnemonic == Mnemonic.Punpckldq && ins.Op0Register == NativeReg.XMM1 && ins.Op1Register == NativeReg.XMM0)
                sawPunpck = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op1Kind.IsImmediate())
            {
                var imm = ins.GetImmediate(1);
                if (imm == 0x7F800000UL) sawInfMask = true;
                if (imm == 0x3F800000UL) sawOneMask = true;
            }
            if (ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8
                && pe.TryReadReadOnlyBytes(ins.IPRelativeMemoryAddress, 8, out var raw) && raw.Length == 8)
            {
                var bits = BitConverter.ToUInt64(raw, 0);
                if (bits == 0x3FE62E42FEFA39EFUL) sawLn2 = true;        // ln(2)
                if (bits == 0x40562E42FEFA39EFUL || bits == 0x40562E42FEFA39EEUL
                    || Math.Abs(BitConverter.Int64BitsToDouble(unchecked((long)bits)) - 88.72283935546875) < 1e-6)
                    sawLogMax = true;                                   // log(FLT_MAX)
            }
        }
        if (!sawPunpck || !sawInfMask || !sawOneMask || !sawLn2 || !sawLogMax)
            return null;

        foreach (var asm in app.Assemblies)
        {
            var mathf = asm.GetTypeByFullName("UnityEngine.Mathf") ?? asm.GetTypeByFullName("System.MathF");
            if (mathf == null) continue;
            var pow = mathf.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "Pow" && m.Parameters.Count == 2
                && m.Parameters[0].ParameterType.FullName == "System.Single"
                && m.Parameters[1].ParameterType.FullName == "System.Single"
                && m.ReturnType.FullName == "System.Single");
            if (pow != null) return pow;
        }
        return null;
    }

    private static List<NativeIns>? DecodeLinear(ApplicationAnalysisContext app, ulong address, int maxBytes)
    {
        if (address == 0 || !app.Binary.TryMapVirtualAddressToRaw(address, out var rawOffset)) return null;
        var raw = app.Binary.GetRawBinaryContent();
        if (rawOffset < 0 || rawOffset >= raw.Length) return null;
        var len = Math.Min(maxBytes, raw.Length - (int)rawOffset);
        var bytes = raw.Slice((int)rawOffset, len).ToArray();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var list = new List<NativeIns>();
        while (decoder.IP < address + (ulong)len)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) return null;
            if (ins.Mnemonic == Mnemonic.Int3) break;
            list.Add(ins);
            if (ins.FlowControl is FlowControl.Return or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch)
                break;
        }
        return list;
    }
}
