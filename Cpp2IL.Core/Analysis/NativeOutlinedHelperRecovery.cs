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
    internal sealed record OutlinedIcallWrapper(MethodAnalysisContext IcallMethod, int ForwardedManagedSlots, IReadOnlyDictionary<int, long> ConstantSlots);
    internal sealed record OutlinedRgctxTailWrapper(MethodAnalysisContext Target, TypeAnalysisContext? CctorType, IReadOnlyDictionary<int, OutlinedArgSource> ArgMap);
    internal sealed record OutlinedArgSource(string? CallerRegName, IOperand? ConstantOperand);

    private sealed class AppCache
    {
        internal readonly ConcurrentDictionary<ulong, bool> ListGetItem = new();
        internal readonly ConcurrentDictionary<ulong, MethodAnalysisContext?> OutlinedIcall = new();
        internal readonly ConcurrentDictionary<ulong, OutlinedIcallWrapper?> OutlinedIcallEx = new();
        internal readonly ConcurrentDictionary<ulong, MethodAnalysisContext?> TailWrapper = new();
        internal readonly ConcurrentDictionary<ulong, OutlinedRgctxTailWrapper?> RgctxTailWrapper = new();
        internal readonly ConcurrentDictionary<ulong, OutlinedStaticGetter?> StaticGetter = new();
        internal readonly ConcurrentDictionary<ulong, bool> VirtInvoker0 = new();
        internal readonly ConcurrentDictionary<ulong, MethodAnalysisContext?> MathHelper = new();
        internal readonly ConcurrentDictionary<ulong, ConcreteGenericMethodAnalysisContext?> LtcgClone = new();
        internal readonly ConcurrentDictionary<ulong, MethodAnalysisContext?> ExactLtcgClone = new();
        internal readonly ConcurrentDictionary<(ulong, ulong), bool> ExactDuplicates = new();
        internal readonly ConcurrentDictionary<ulong, ISIL.Register?> KnownReturnRegister = new();
        internal Lazy<Dictionary<(int Count, ulong Hash), List<ulong>>>? FingerprintIndex;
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
                || call.Operands.Count == 0 || call.Operands[0] is not Immediate { UnsignedValue: var targetVa } || targetVa == 0)
                continue;

            // The exact resolver name proves the target even when several
            // registrations share this wrapper's native address.
            if (TryRecoverInternalCallWrapper(method, call, targetVa, convention, cache))
            {
                changed = true;
                continue;
            }
            if (method.AppContext.MethodsByAddress.ContainsKey(targetVa)) continue;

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

            if (TryRecoverRgctxTailWrapper(method, cfg, call, targetVa, convention, cache))
            {
                changed = true;
                continue;
            }

            if (TryRecoverDirectTarget(method, call, targetVa, convention, cache))
            {
                changed = true;
                continue;
            }

            if (TryRecoverExactLtcgDuplicate(method, call, targetVa, definitions, cache))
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

    internal static ISIL.Register? GetKnownReturnRegister(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet
            || app.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention)
            return null;
        var cache = Caches.GetValue(app, _ => new AppCache());
        return cache.KnownReturnRegister.GetOrAdd(address, va =>
        {
            if (cache.MathHelper.GetOrAdd(va, a => ProveMathHelper(app, a)) is { } math && !math.IsVoid)
                return convention.ReturnRegister(math);
            if (cache.StaticGetter.GetOrAdd(va, a => ProveOutlinedStaticGetter(app, a)) is { } sg)
            {
                var ft = sg.Field.FieldType.FullName;
                if (ft is "System.Single" or "System.Double")
                    return new ISIL.Register(null, "xmm0");
                return null;
            }
            if (cache.OutlinedIcall.GetOrAdd(va, a => ProveOutlinedInternalCall(app, a)) is { } ic && !ic.IsVoid)
                return convention.ReturnRegister(ic);
            if (cache.OutlinedIcallEx.GetOrAdd(va, a => ProveOutlinedInternalCallEx(app, a)) is { } icEx && !icEx.IcallMethod.IsVoid)
                return convention.ReturnRegister(icEx.IcallMethod);
            if (cache.TailWrapper.GetOrAdd(va, a => ProveTailForwardingWrapper(app, a)) is { } tw && !tw.IsVoid)
                return convention.ReturnRegister(tw);
            if (cache.RgctxTailWrapper.GetOrAdd(va, a => ProveRgctxTailWrapper(app, a)) is { } rtw && !rtw.Target.IsVoid)
                return convention.ReturnRegister(rtw.Target);
            if (cache.LtcgClone.GetOrAdd(va, a => ProveLtcgConstantMethodInfoClone(app, a)) is { } ltcg && !ltcg.IsVoid)
                return convention.ReturnRegister(ltcg);
            if (cache.ExactLtcgClone.GetOrAdd(va, a => ProveExactLtcgClone(app, a, cache)) is { } exactLtcg && !exactLtcg.IsVoid)
                return convention.ReturnRegister(exactLtcg);
            return null;
        });
    }

    internal static bool TryRecoverStaticGetterAt(MethodAnalysisContext method, ISIL.Instruction call, ulong targetVa)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet
            || method.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention)
            return false;
        var cfg = method.ControlFlowGraph;
        if (cfg == null) return false;
        var cache = Caches.GetValue(method.AppContext, _ => new AppCache());
        return TryRecoverStaticGetter(method, cfg, call, targetVa, convention, cache);
    }

    internal static bool IsOutlinedStaticGetter(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return false;
        return Caches.GetValue(app, _ => new AppCache()).StaticGetter.GetOrAdd(address, va => ProveOutlinedStaticGetter(app, va)) != null;
    }

    internal static OutlinedRgctxTailWrapper? GetRgctxTailWrapper(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return null;
        return Caches.GetValue(app, _ => new AppCache()).RgctxTailWrapper.GetOrAdd(address, va => ProveRgctxTailWrapper(app, va));
    }

    internal static MethodAnalysisContext? GetMathHelper(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return null;
        return Caches.GetValue(app, _ => new AppCache()).MathHelper.GetOrAdd(address, va => ProveMathHelper(app, va));
    }

    internal static OutlinedIcallWrapper? GetOutlinedInternalCallEx(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return null;
        return Caches.GetValue(app, _ => new AppCache()).OutlinedIcallEx.GetOrAdd(address, va => ProveOutlinedInternalCallEx(app, va));
    }

    internal static bool TryRecoverInternalCallWrapperAt(MethodAnalysisContext method, ISIL.Instruction call, ulong address)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } || method.AppContext.InstructionSet is not X86InstructionSet
            || method.AppContext.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention
            || call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning)
            return false;
        return TryRecoverInternalCallWrapper(method, call, address, convention, Caches.GetValue(method.AppContext, _ => new AppCache()));
    }

    internal static ConcreteGenericMethodAnalysisContext? GetLtcgConstantMethodInfoClone(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet)
            return null;
        return Caches.GetValue(app, _ => new AppCache()).LtcgClone.GetOrAdd(address, va => ProveLtcgConstantMethodInfoClone(app, va));
    }

    internal static bool AreExactCfgDuplicatesCached(ApplicationAnalysisContext app, ulong vaA, ulong vaB)
    {
        if (vaA == 0 || vaB == 0 || vaA == vaB || app.Binary is not PE { is32Bit: false } pe)
            return false;
        var cache = Caches.GetValue(app, _ => new AppCache());
        return cache.ExactDuplicates.GetOrAdd((vaA, vaB), pair => AreExactCfgDuplicates(pe, pair.Item1, pair.Item2, app));
    }

    internal static MethodAnalysisContext? GetExactLtcgClone(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet
            || app.MethodsByAddress.ContainsKey(address))
            return null;
        var cache = Caches.GetValue(app, _ => new AppCache());
        return cache.ExactLtcgClone.GetOrAdd(address, va => ProveExactLtcgClone(app, va, cache));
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
            ?? cache.MathHelper.GetOrAdd(targetVa, va => ProveMathHelper(method.AppContext, va))
            ?? (MethodAnalysisContext?)cache.LtcgClone.GetOrAdd(targetVa, va => ProveLtcgConstantMethodInfoClone(method.AppContext, va))
            ?? cache.ExactLtcgClone.GetOrAdd(targetVa, va => ProveExactLtcgClone(method.AppContext, va, cache));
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

            // On Win64, >8B value-type by-value parameters are passed by pointer; unwrap `&local`/`&field`
            // when the caller passed the address of a matching typed value directly.
            if (paramType.IsValueType && TypeSizes.UnboxedSize(paramType, 8) > 8
                && rawArg is AddressOf { Target: var addrTarget }
                && NativeMethodInfoDispatchRecovery.Compatible(addrTarget, paramType))
            {
                rawArg = addrTarget;
            }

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

    private static bool TryRecoverInternalCallWrapper(MethodAnalysisContext method, ISIL.Instruction call, ulong address,
        X64CallingConventionResolver convention, AppCache cache)
    {
        var wrapper = cache.OutlinedIcallEx.GetOrAdd(address, va => ProveOutlinedInternalCallEx(method.AppContext, va));
        if (wrapper == null || ReferenceEquals(wrapper.IcallMethod, method) || !HasValidNativeArgumentLayout(call)) return false;
        var target = wrapper.IcallMethod;
        var cfg = method.ControlFlowGraph!;
        if (target.IsVoid)
        {
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable returned
                && cfg.Instructions.Any(i => !ReferenceEquals(i, call) && DeadCodeEliminator.UsedLocals(i).Contains(returned))) return false;
        }
        else if (call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
            || result.Register.Name != convention.ReturnRegister(target).Name) return false;
        var count = target.Parameters.Count + (target.IsStatic ? 0 : 1);
        var slots = convention.ResolveForManaged(target);
        if (slots.Length < count) return false;
        var arguments = new List<IOperand>(count);
        var start = call.OpCode == OpCode.Call ? 2 : 1;
        for (var index = 0; index < count; index++)
        {
            if (index >= wrapper.ForwardedManagedSlots)
            {
                if (!wrapper.ConstantSlots.TryGetValue(index, out var constant)) return false;
                arguments.Add(new Immediate(constant));
            }
            else
            {
                if (slots[index] is not ISIL.Register register) return false;
                var position = call.NativeArgumentRegisters!.IndexOf(register.Name);
                if (position < 0 || start + position >= call.Operands.Count) return false;
                var argument = call.Operands[start + position];
                var parameterType = !target.IsStatic && index == 0 ? target.DeclaringType!
                    : target.Parameters[index - (target.IsStatic ? 0 : 1)].ParameterType;
                if (!NativeMethodInfoDispatchRecovery.Compatible(argument, parameterType)
                    && !NativeSharedCallRecovery.ScalarIntegerInput(method, call, argument, parameterType)) return false;
                arguments.Add(argument);
            }
        }
        if (target.IsVoid)
        {
            call.OpCode = OpCode.CallVoid;
            call.SetOperands(new IOperand[] { target }.Concat(arguments).ToList());
        }
        else
        {
            var result = (LocalVariable)call.Operands[1];
            result.Type = target.ReturnType;
            call.SetOperands(new IOperand[] { target, result }.Concat(arguments).ToList());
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

        // Only inspect the managed layout after the native body matches. Most
        // candidate addresses are unrelated helpers, including binaries whose
        // metadata does not describe a List<T> implementation.
        if (!app.AssembliesByName.TryGetValue("mscorlib", out var mscorlib)
            || mscorlib.GetTypeByFullName("System.Collections.Generic.List`1") is not { } listType)
            return false;
        var itemsField = GenericInstanceFieldLayout.FindFieldAtOffset(listType, 0x10);
        var sizeField = GenericInstanceFieldLayout.FindFieldAtOffset(listType, 0x18);
        if (itemsField?.Name != "_items" || sizeField?.Name != "_size")
            return false;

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
        // OR 8-byte float-pair load: `movss rA, [rS + offA]; movss rB, [rS + offB]; unpcklps rLo, rHi; movq rax, rLo`
        // (e.g. UnityEngine.Vector2.get_zero() returning Vector2.zeroVector in rax).
        var isFpLoad = false;
        var isFloatPairLoad = false;
        var loadWidth = 0;
        long fieldOff = 0;

        if (idx + 3 < body.Count
            && body[idx].Mnemonic == Mnemonic.Movss && body[idx].Op0Kind == OpKind.Register && body[idx].Op1Kind == OpKind.Memory
            && body[idx].MemoryBase == rS && body[idx].MemoryIndex == NativeReg.None
            && body[idx + 1].Mnemonic == Mnemonic.Movss && body[idx + 1].Op0Kind == OpKind.Register && body[idx + 1].Op1Kind == OpKind.Memory
            && body[idx + 1].MemoryBase == rS && body[idx + 1].MemoryIndex == NativeReg.None
            && body[idx + 2].Mnemonic == Mnemonic.Unpcklps && body[idx + 2].Op0Kind == OpKind.Register && body[idx + 2].Op1Kind == OpKind.Register
            && body[idx + 3].Mnemonic == Mnemonic.Movq && body[idx + 3].Op0Kind == OpKind.Register && body[idx + 3].Op0Register == NativeReg.RAX
            && body[idx + 3].Op1Kind == OpKind.Register && body[idx + 3].Op1Register == body[idx + 2].Op0Register)
        {
            var r0 = body[idx].Op0Register;
            var o0 = unchecked((long)body[idx].MemoryDisplacement64);
            var r1 = body[idx + 1].Op0Register;
            var o1 = unchecked((long)body[idx + 1].MemoryDisplacement64);
            var loReg = body[idx + 2].Op0Register;
            var hiReg = body[idx + 2].Op1Register;
            long loOff, hiOff;
            if (loReg == r0 && hiReg == r1) { loOff = o0; hiOff = o1; }
            else if (loReg == r1 && hiReg == r0) { loOff = o1; hiOff = o0; }
            else return null;
            if (hiOff != loOff + 4) return null;
            isFloatPairLoad = true;
            loadWidth = 8;
            fieldOff = loOff;
            idx += 4;
        }
        else
        {
            var fieldLoad = body[idx];
            if (fieldLoad.Op0Kind != OpKind.Register || fieldLoad.Op1Kind != OpKind.Memory
                || fieldLoad.MemoryBase != rS || fieldLoad.MemoryIndex != NativeReg.None)
                return null;
            isFpLoad = fieldLoad.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd;
            var isIntLoad = fieldLoad.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx;
            if (!isFpLoad && !isIntLoad) return null;
            if (isFpLoad && fieldLoad.Op0Register != NativeReg.XMM0) return null;
            if (isIntLoad && fieldLoad.Op0Register.GetFullRegister() != NativeReg.RAX) return null;
            loadWidth = fieldLoad.MemorySize.GetSize();
            fieldOff = checked((long)fieldLoad.MemoryDisplacement64);
            idx++;
        }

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
        if (isFloatPairLoad)
        {
            if (!ft.IsValueType || ft.IsEnumType || TypeSizes.UnboxedSize(ft, 8) != 8) return null;
            var instFields = ft.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).OrderBy(f => f.Offset).ToArray();
            if (instFields.Length != 2 || instFields[0].Offset != 0 || instFields[1].Offset != 4
                || instFields[0].FieldType.FullName != "System.Single" || instFields[1].FieldType.FullName != "System.Single")
                return null;
        }
        else
        {
            var expectedWidth = !ft.IsValueType ? 8 : NativeScalarValueLayout.Width(ft);
            if (expectedWidth == null || expectedWidth.Value != loadWidth) return null;
            var fieldIsFp = ft.FullName is "System.Single" or "System.Double";
            if (fieldIsFp != isFpLoad) return null;
        }

        // Check for a unique 0-arg static getter `get_*` whose backing field matches `field`.
        MethodAnalysisContext? uniqueGetter = null;
        var getterCands = (ownerType is GenericInstanceTypeAnalysisContext g ? g.GenericType.Methods : ownerType.Methods)
            .Where(m => m.IsStatic && m.Parameters.Count == 0 && m.Name.StartsWith("get_") && m.GenericParameters.Count == 0)
            .Where(m =>
            {
                var propName = m.Name.Substring(4);
                return field.Name == $"<{propName}>k__BackingField"
                    || field.Name.Equals("_" + propName, StringComparison.OrdinalIgnoreCase)
                    || field.Name.Equals(propName, StringComparison.OrdinalIgnoreCase)
                    || (isFloatPairLoad && field.Name.Equals(propName + "Vector", StringComparison.OrdinalIgnoreCase));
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

    private static MethodAnalysisContext? ProveMathHelper(ApplicationAnalysisContext app, ulong address) =>
        ProveUcrtPowf(app, address)
        ?? ProveUcrtCosf(app, address)
        ?? ProveUcrtExpf(app, address)
        ?? ProveIl2CppRoundf(app, address)
        ?? NativeDoubleRoundingRecovery.Find(app, address)
        ?? ProveUcrtSqrtf(app, address)
        ?? ProveSingleIsNaNHelper(app, address)
        ?? ProveFloorOrCeilToIntHelper(app, address)
        ?? ProveRoundDigitsHelper(app, address)
        ?? ProveUcrtFloorOrCeilDoubleMethod(app, address);

    private static MethodAnalysisContext? FindMathfFloatToIntMethod(ApplicationAnalysisContext app, string name)
    {
        foreach (var asm in app.Assemblies)
        {
            var mathf = asm.GetTypeByFullName("UnityEngine.Mathf");
            if (mathf == null) continue;
            var found = mathf.Methods.FirstOrDefault(m => m.IsStatic && m.Name == name
                && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType.FullName == "System.Single"
                && m.ReturnType.FullName == "System.Int32");
            if (found != null) return found;
        }
        return null;
    }

    private static MethodAnalysisContext? FindDoubleMathMethod(ApplicationAnalysisContext app, string name)
    {
        foreach (var asm in app.Assemblies)
        {
            var math = asm.GetTypeByFullName("System.Math");
            if (math == null) continue;
            var found = math.Methods.FirstOrDefault(m => m.IsStatic && m.Name == name
                && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType.FullName == "System.Double"
                && m.ReturnType.FullName == "System.Double");
            if (found != null) return found;
        }
        return null;
    }

    private static bool TryReadUInt64Const(PE pe, ulong va, out ulong value)
    {
        value = 0;
        if (!pe.TryReadReadOnlyUnrelocatedBytes(va, 8, out var raw) || raw.Length != 8) return false;
        value = BitConverter.ToUInt64(raw, 0);
        return true;
    }

    // Compare the entire rounding algorithm, including all branch targets, the two
    // immutable constants and the quiet-NaN tail. A collection of matching constants
    // does not prove that an arbitrary native body implements Math.Floor.
    private static readonly List<NativeIns> FloorKernelTemplate = DecodeTemplate(
        "4533c0f20f11442408488b54240848b9ffffffffffffff7f488bc24823c148b90000000000004043"
        + "483bd0410f95c0483bc1721748b9000000000000f07f483bc1766c488bcae900ffffff"
        + "48b9000000000000f03f483bc173194885c074504d85c0740af20f100500000000eb410f57c0eb3c"
        + "488bc2b93300000048c1e8342ac8b80100000048d3e048ffc848f7d04823c24889442408"
        + "f20f104424084d85c0740d483bc27408f20f5c0500000000c3");
    private static readonly List<NativeIns> QuietNaNTemplate = DecodeTemplate(
        "48b80000000000000800480bc848894c2408f20f10442408c3");
    private static readonly List<NativeIns> FloatToIntTemplate = DecodeTemplate(
        "4883ec38803d00000000000f297424200f28f07518488d0d00000000e800000000"
        + "f0830c2400c6050000000001488b0d0000000083b9e0000000007505e800000000"
        + "0f57c0f30f5ac6e8000000000f28742420f20f2cc04883c438c3");
    private static readonly List<NativeIns> RoundDigitsTemplate = DecodeTemplate(
        "534883ec30803d00000000008bda0f297424200f28f07518488d0d00000000e800000000"
        + "f0830c2400c6050000000001488b0d0000000083b9e0000000007505e800000000"
        + "4533c94533c08bd30f28c60f287424204883c4305be900000000");

    private static List<NativeIns> DecodeTemplate(string hex)
    {
        var bytes = new byte[hex.Length / 2];
        for (var i = 0; i < bytes.Length; i++) bytes[i] = Convert.ToByte(hex.Substring(i * 2, 2), 16);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var body = new List<NativeIns>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }

    private static List<NativeIns>? ReadLinearBody(PE pe, ulong address, int maxBytes, bool stopAtTailBranch = false)
    {
        if (!pe.IsExceptionHandlerFree(address) || !pe.TryReadReadOnlyExecutableBytes(address, maxBytes, out var bytes)) return null;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var body = new List<NativeIns>();
        while (decoder.IP < address + (ulong)bytes.Length)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid || ins.Mnemonic == Mnemonic.Int3 || !pe.IsExceptionHandlerFree(ins.IP)) return null;
            body.Add(ins);
            if (ins.FlowControl == FlowControl.Return || stopAtTailBranch && ins.FlowControl == FlowControl.UnconditionalBranch) return body;
        }
        return null;
    }

    internal static bool MatchesTemplate(IReadOnlyList<NativeIns> body, IReadOnlyList<NativeIns> template,
        Func<int, NativeIns, bool> externalOperand)
    {
        if (body.Count != template.Count) return false;
        var positions = body.Select((ins, index) => (ins.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        var expectedPositions = template.Select((ins, index) => (ins.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i]; var expected = template[i];
            if (ins.Code != expected.Code || ins.HasLockPrefix != expected.HasLockPrefix
                || ins.HasRepPrefix != expected.HasRepPrefix || ins.HasRepnePrefix != expected.HasRepnePrefix
                || ins.SegmentPrefix != expected.SegmentPrefix) return false;
            for (var op = 0; op < ins.OpCount; op++)
            {
                var kind = ins.GetOpKind(op);
                if (kind != expected.GetOpKind(op)) return false;
                if (kind == OpKind.Register && ins.GetOpRegister(op) != expected.GetOpRegister(op)) return false;
                if (kind.IsImmediate() && ins.GetImmediate(op) != expected.GetImmediate(op)) return false;
                if (kind == OpKind.Memory)
                {
                    if (ins.IsIPRelativeMemoryOperand != expected.IsIPRelativeMemoryOperand || ins.MemorySize != expected.MemorySize) return false;
                    if (ins.IsIPRelativeMemoryOperand)
                    {
                        if (!externalOperand(i, ins)) return false;
                    }
                    else if (ins.MemoryBase != expected.MemoryBase || ins.MemoryIndex != expected.MemoryIndex
                        || ins.MemoryIndexScale != expected.MemoryIndexScale || ins.MemoryDisplacement64 != expected.MemoryDisplacement64) return false;
                }
                if (kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                {
                    if (ins.FlowControl == FlowControl.Call || !expectedPositions.TryGetValue(expected.NearBranchTarget, out var target))
                    {
                        if (!externalOperand(i, ins)) return false;
                    }
                    else if (!positions.TryGetValue(ins.NearBranchTarget, out var actualTarget) || actualTarget != target) return false;
                }
            }
        }
        return true;
    }

    internal static bool IsUcrtFloorKernel(IReadOnlyList<NativeIns> body, Func<ulong, ulong?> readConstant,
        Func<ulong, IReadOnlyList<NativeIns>?> readHelper) => MatchesTemplate(body, FloorKernelTemplate, (index, ins) => index switch
        {
            15 => readHelper(ins.NearBranchTarget) is { } helper && MatchesTemplate(helper, QuietNaNTemplate, (_, _) => false),
            23 => readConstant(ins.IPRelativeMemoryAddress) == 0xBFF0000000000000UL,
            42 => readConstant(ins.IPRelativeMemoryAddress) == 0x3FF0000000000000UL,
            _ => false,
        });

    private static string? ClassifyUcrtFloorOrCeilDouble(PE pe, ulong address)
    {
        var body = ReadLinearBody(pe, address, 220);
        return body != null && IsUcrtFloorKernel(body,
            va => TryReadUInt64Const(pe, va, out var value) ? value : null,
            va => ReadLinearBody(pe, va, 32)) ? "Floor" : null;
    }

    private static MethodAnalysisContext? ProveUcrtFloorOrCeilDoubleMethod(ApplicationAnalysisContext app, ulong address) =>
        app.Binary is PE { is32Bit: false } pe && ClassifyUcrtFloorOrCeilDouble(pe, address) is { } kind
            ? FindDoubleMathMethod(app, kind) : null;

    private static MethodAnalysisContext? ProveFloorOrCeilToIntHelper(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe || ReadLinearBody(pe, address, 128) is not { } body) return null;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        ulong flag = 0, slot = 0;
        string? kernelKind = null;
        if (!MatchesTemplate(body, FloatToIntTemplate, (index, ins) =>
        {
            switch (index)
            {
                case 1: flag = ins.IPRelativeMemoryAddress; return pe.IsUnwrittenWritableZeroFilledByte(flag);
                case 5: slot = ins.IPRelativeMemoryAddress; return app.LibCpp2IlContext.GetAnyGlobalByAddress(slot) is { } usage
                    && usage.Type is MetadataUsageType.Type or MetadataUsageType.TypeInfo && app.ResolveIl2CppType(usage.AsType())?.FullName == "System.Math";
                case 6: return ins.NearBranchTarget != 0 && (ins.NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata
                    || ins.NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata_inline
                    || X86ClassInitHelpers.IsMetadataInitializer(app, ins.NearBranchTarget));
                case 8: return ins.IPRelativeMemoryAddress == flag;
                case 9: return ins.IPRelativeMemoryAddress == slot;
                case 12: return X86ClassInitHelpers.IsClassInitializer(app, ins.NearBranchTarget);
                case 15:
                    if (app.MethodsByAddress.TryGetValue(ins.NearBranchTarget, out var mapped))
                    {
                        var kinds = mapped.Where(m => m.IsStatic && m.DeclaringType?.FullName == "System.Math"
                            && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.Double"
                            && m.ReturnType.FullName == "System.Double" && m.Name is "Floor" or "Ceiling").Select(m => m.Name).Distinct().ToArray();
                        if (kinds.Length == 1) kernelKind = kinds[0];
                    }
                    kernelKind ??= ClassifyUcrtFloorOrCeilDouble(pe, ins.NearBranchTarget);
                    if (kernelKind == null && NativeDoubleRoundingRecovery.Find(app, ins.NearBranchTarget) != null) kernelKind = "Round";
                    return kernelKind != null;
                default: return false;
            }
        })) return null;
        return kernelKind == "Round" ? NativeDoubleRoundingRecovery.GetIntegerTarget(app)
            : FindMathfFloatToIntMethod(app, kernelKind == "Floor" ? "FloorToInt" : "CeilToInt");
    }

    internal static bool IsRoundDigitsWrapper(IReadOnlyList<NativeIns> body, Func<int, NativeIns, bool> externalOperand) =>
        MatchesTemplate(body, RoundDigitsTemplate, externalOperand);

    private static MethodAnalysisContext? ProveRoundDigitsHelper(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe || ReadLinearBody(pe, address, 160, stopAtTailBranch: true) is not { } body) return null;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        ulong flag = 0, slot = 0;
        if (!IsRoundDigitsWrapper(body, (index, ins) =>
        {
            switch (index)
            {
                case 2: flag = ins.IPRelativeMemoryAddress; return pe.IsUnwrittenWritableZeroFilledByte(flag);
                case 7: slot = ins.IPRelativeMemoryAddress; return app.LibCpp2IlContext.GetAnyGlobalByAddress(slot) is { } usage
                    && usage.Type is MetadataUsageType.Type or MetadataUsageType.TypeInfo && app.ResolveIl2CppType(usage.AsType())?.FullName == "System.Math";
                case 8: return ins.NearBranchTarget != 0 && (ins.NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata
                    || ins.NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata_inline
                    || X86ClassInitHelpers.IsMetadataInitializer(app, ins.NearBranchTarget));
                case 10: return ins.IPRelativeMemoryAddress == flag;
                case 11: return ins.IPRelativeMemoryAddress == slot;
                case 14: return X86ClassInitHelpers.IsClassInitializer(app, ins.NearBranchTarget);
                // Round(value, digits, MidpointRounding.ToEven) forwards exactly
                // the caller's value and digits, with the enum and MethodInfo slot zeroed.
                case 22: return app.MethodsByAddress.TryGetValue(ins.NearBranchTarget, out var mapped) && mapped.Count > 0
                    && mapped.All(m => m.IsStatic && m.DeclaringType?.FullName == "System.Math" && m.Name == "Round"
                        && m.ReturnType.FullName == "System.Double" && m.Parameters.Count == 3
                        && m.Parameters[0].ParameterType.FullName == "System.Double" && m.Parameters[1].ParameterType.FullName == "System.Int32"
                        && m.Parameters[2].ParameterType.FullName == "System.MidpointRounding");
                default: return false;
            }
        })) return null;
        return app.Assemblies.Select(assembly => assembly.GetTypeByFullName("System.Math")).Where(type => type != null)
            .SelectMany(type => type!.Methods).FirstOrDefault(m => m.IsStatic && m.Name == "Round" && m.ReturnType.FullName == "System.Double"
                && m.Parameters.Count == 2 && m.Parameters[0].ParameterType.FullName == "System.Double" && m.Parameters[1].ParameterType.FullName == "System.Int32");
    }

    private static MethodAnalysisContext? FindSingleMathMethod(ApplicationAnalysisContext app, string name, int paramCount)
    {
        foreach (var asm in app.Assemblies)
        {
            var mathf = asm.GetTypeByFullName("UnityEngine.Mathf") ?? asm.GetTypeByFullName("System.MathF");
            if (mathf == null) continue;
            var found = mathf.Methods.FirstOrDefault(m => m.IsStatic && m.Name == name && m.Parameters.Count == paramCount
                && m.Parameters.All(p => p.ParameterType.FullName == "System.Single")
                && m.ReturnType.FullName == "System.Single");
            if (found != null) return found;
        }
        return null;
    }

    // Recognizer C2: MSVC UCRT `cosf(float)` -> `UnityEngine.Mathf::Cos(float)` (or `System.MathF::Cos`).
    private static MethodAnalysisContext? ProveUcrtCosf(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe) return null;
        if (!pe.TryReadReadOnlyExecutableBytes(address, 1400, out var bytes) || bytes.Length < 128) return null;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;

        var sawInfMask = false;
        var sawCvtS2D = false;
        var sawCvtD2S = false;
        var sawBtr63 = false;
        var sawPiOver4 = false;
        var sawTwoOverPi = false;
        var sawPiOver2Hi = false;
        var taylorCount = 0;
        var sawCosQuadrantShift = false;
        var sawSinfTinyConst = false;
        var prevAddEax1 = false;

        for (var i = 0; i < 260 && decoder.IP < address + (ulong)bytes.Length; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) break;

            if (ins.Mnemonic == Mnemonic.Cvtss2sd && ins.Op0Register == NativeReg.XMM0) sawCvtS2D = true;
            if (ins.Mnemonic == Mnemonic.Cvtsd2ss && ins.Op0Register == NativeReg.XMM0) sawCvtD2S = true;
            if (sawCvtD2S && ins.Mnemonic == Mnemonic.Ret) break;
            if (ins.Mnemonic == Mnemonic.Btr && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x3FUL) sawBtr63 = true;

            if (ins.Mnemonic == Mnemonic.Add && ins.Op0Kind == OpKind.Register && ins.Op0Register == NativeReg.EAX
                && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 1)
            {
                prevAddEax1 = true;
                continue;
            }
            if (prevAddEax1 && ins.Mnemonic == Mnemonic.And && ins.Op0Kind == OpKind.Register && ins.Op0Register == NativeReg.EAX
                && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 2)
                sawCosQuadrantShift = true;
            prevAddEax1 = false;

            if (ins.Op1Kind.IsImmediate())
            {
                var imm = ins.GetImmediate(1);
                if (imm == 0x7F800000UL) sawInfMask = true;
                if (imm == 0x3FE921FB54442D18UL) sawPiOver4 = true;
                if (imm == 0x3F20000000000000UL) sawSinfTinyConst = true;
            }
            if (ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8
                && pe.TryReadReadOnlyBytes(ins.IPRelativeMemoryAddress, 8, out var raw) && raw.Length == 8)
            {
                var bits = BitConverter.ToUInt64(raw, 0);
                if (bits == 0x3FE921FB54442D18UL) sawPiOver4 = true;
                else if (bits == 0x3FE45F306DC9C883UL) sawTwoOverPi = true;
                else if (bits == 0x3FF921FB54400000UL) sawPiOver2Hi = true;
                else if (bits is 0xBFC5555555555555UL or 0x3F81111111111111UL or 0xBF2A01A01A01A01AUL or 0xBE927E4FB7789F5CUL)
                    taylorCount++;
                else if (bits == 0x3F20000000000000UL) sawSinfTinyConst = true;
            }
        }

        if (!sawInfMask || !sawCvtS2D || !sawCvtD2S || !sawBtr63 || !sawPiOver4 || !sawTwoOverPi
            || !sawPiOver2Hi || taylorCount < 2 || !sawCosQuadrantShift || sawSinfTinyConst)
            return null;

        return FindSingleMathMethod(app, "Cos", 1);
    }

    // Recognizer C3: MSVC UCRT `expf(float)` -> `UnityEngine.Mathf::Exp(float)` (or `System.MathF::Exp`).
    private static MethodAnalysisContext? ProveUcrtExpf(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe) return null;
        if (!pe.TryReadReadOnlyExecutableBytes(address, 512, out var bytes) || bytes.Length < 80) return null;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;

        var sawCvtS2D = false;
        var sawCvtD2S = false;
        var saw64OverLn2 = false;
        var sawLn2Over64 = false;
        var sawOneSixth = false;
        var sawHalf = false;
        var sawExpBias = false;
        var sawExpShift = false;
        var sawMask63 = false;

        for (var i = 0; i < 100 && decoder.IP < address + (ulong)bytes.Length; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) break;

            if (ins.Mnemonic == Mnemonic.Cvtss2sd && ins.Op0Register == NativeReg.XMM0) sawCvtS2D = true;
            if (ins.Mnemonic == Mnemonic.Cvtsd2ss && ins.Op0Register == NativeReg.XMM0) sawCvtD2S = true;
            if (ins.Mnemonic == Mnemonic.Add && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x3FFUL) sawExpBias = true;
            if (ins.Mnemonic == Mnemonic.Shl && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x34UL) sawExpShift = true;
            if ((ins.Mnemonic == Mnemonic.And && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x3FUL)
                || (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x3FUL))
                sawMask63 = true;

            if (ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() is 8 or 16
                && pe.TryReadReadOnlyBytes(ins.IPRelativeMemoryAddress, 8, out var raw) && raw.Length == 8)
            {
                var bits = BitConverter.ToUInt64(raw, 0);
                if (bits == 0x40571547652B82FEUL) saw64OverLn2 = true;
                else if (bits == 0x3F862E42FEFA39EFUL) sawLn2Over64 = true;
                else if (bits == 0x3FC5555555555555UL) sawOneSixth = true;
                else if (bits == 0x3FE0000000000000UL) sawHalf = true;
            }
        }

        if (!sawCvtS2D || !sawCvtD2S || !saw64OverLn2 || !sawLn2Over64 || !sawOneSixth || !sawHalf
            || !sawExpBias || !sawExpShift || !sawMask63)
            return null;

        return FindSingleMathMethod(app, "Exp", 1);
    }

    // Recognizer C5: MSVC UCRT `sqrtf(float)` -> `UnityEngine.Mathf::Sqrt(float)` (or `System.MathF::Sqrt`).
    private static MethodAnalysisContext? ProveUcrtSqrtf(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe) return null;
        var cfg = DecodeBoundedFunction(pe, address, 64);
        if (cfg == null || cfg.Instructions.Count < 10) return null;

        var sawSqrtss = false;
        var sawExpMask = false;
        var sawMantMask = false;
        var sawAbsMask = false;
        var sawSqrtfName = false;
        foreach (var ins in cfg.Instructions)
        {
            if (ins.Mnemonic is Mnemonic.Sqrtss or Mnemonic.Vsqrtss) sawSqrtss = true;
            if (ins.Op1Kind.IsImmediate())
            {
                var imm = ins.GetImmediate(1);
                if (imm == 0x7F800000UL) sawExpMask = true;
                else if (imm == 0x7FFFFFUL) sawMantMask = true;
                else if (imm == 0x7FFFFFFFUL) sawAbsMask = true;
            }
            if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand
                && ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(app, ins.IPRelativeMemoryAddress, 32) == "sqrtf")
                sawSqrtfName = true;
        }
        if (!sawSqrtss || !sawExpMask || !sawMantMask || !sawAbsMask || !sawSqrtfName)
            return null;
        return FindSingleMathMethod(app, "Sqrt", 1);
    }

    // Recognizer C6: Outlined `System.Single::IsNaN(float)` (`btr r, 31` / `and r, 0x7FFFFFFF`, `cmp r, 0x7F800000`, `seta al`, `ret`).
    private static MethodAnalysisContext? ProveSingleIsNaNHelper(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe) return null;
        var cfg = DecodeBoundedFunction(pe, address, 40);
        if (cfg == null || cfg.Instructions.Count < 4) return null;
        var keys = app.GetOrCreateKeyFunctionAddresses();

        var sawSignClear = false;
        var sawInfCmp = false;
        var sawSetaAl = false;
        var sawRet = false;
        foreach (var ins in cfg.Instructions)
        {
            if (ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch) return null;
            if (ins.FlowControl == FlowControl.Call)
            {
                if (ins.Op0Kind != OpKind.NearBranch64) return null;
                var callee = ins.NearBranchTarget;
                if (callee != keys.il2cpp_codegen_initialize_runtime_metadata
                    && callee != keys.il2cpp_codegen_initialize_runtime_metadata_inline
                    && !X86ClassInitHelpers.IsMetadataInitializer(app, callee)
                    && !X86ClassInitHelpers.IsClassInitializer(app, callee))
                    return null;
            }
            if ((ins.Mnemonic == Mnemonic.Btr && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 31)
                || (ins.Mnemonic == Mnemonic.And && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x7FFFFFFFUL))
                sawSignClear = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0x7F800000UL)
                sawInfCmp = true;
            if (ins.Mnemonic == Mnemonic.Seta && ins.Op0Kind == OpKind.Register && ins.Op0Register == NativeReg.AL)
                sawSetaAl = true;
            if (ins.Mnemonic == Mnemonic.Ret) sawRet = true;
        }
        if (!sawSignClear || !sawInfCmp || !sawSetaAl || !sawRet) return null;
        return app.SystemTypes.SystemSingleType.Methods.FirstOrDefault(m =>
            m.IsStatic && m.Name == "IsNaN" && m.Parameters.Count == 1
            && m.Parameters[0].ParameterType.FullName == "System.Single"
            && m.ReturnType.FullName == "System.Boolean");
    }

    // Preserve the complete native midpoint algorithm, including its single-
    // precision addition/subtraction. The framework Round method is different.
    private static MethodAnalysisContext? ProveIl2CppRoundf(ApplicationAnalysisContext app, ulong address) =>
        NativeSingleRoundingRecovery.Find(app, address);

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

    // Generalized outlined internal-call wrapper prover (supports arg-saving across InternalCalls_Resolve
    // and trailing constant argument injection, e.g. `Transform::SetParent(Transform)` -> `SetParent(Transform, true)`).
    private static OutlinedIcallWrapper? ProveOutlinedInternalCallEx(ApplicationAnalysisContext app, ulong address)
    {
        var keys = app.GetOrCreateKeyFunctionAddresses();
        if (keys.InternalCalls_Resolve == 0) return null;
        var body = DecodeLinear(app, address, 192);
        if (body == null) return null;
        MethodAnalysisContext? icall = null;
        var proof = NativeOutlinedInternalCallProof.Prove(body, keys.InternalCalls_Resolve, nameAddress =>
        {
            var name = ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(app, nameAddress, 1024);
            if (string.IsNullOrEmpty(name)) return null;
            icall = KeyFunctionRecovery.ResolveInternalCallName(app, name);
            if (icall == null || icall.IsAbstract || (icall.ImplAttributes & System.Reflection.MethodImplAttributes.InternalCall) == 0
                || !MatchesInternalCallSignature(name, icall)
                || app.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(icall) == true) return null;
            var types = icall.Parameters.Select(parameter => parameter.ParameterType).ToList();
            if (!icall.IsStatic) types.Insert(0, icall.DeclaringType!);
            var widths = new List<int>(types.Count);
            foreach (var type in types)
            {
                if (IntegerSignature.WidthOf(type) is { } width) widths.Add(width);
                else if (!type.IsValueType || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || type.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr") widths.Add(64);
                else return null;
            }
            return widths;
        });
        if (proof == null || icall == null) return null;

        // Preserve the exact canonical MissingMethodException(name) failure path.
        var throwBody = DecodeLinear(app, proof.ThrowAddress, 48);
        if (throwBody == null || throwBody.Count != 5
            || throwBody[0].Mnemonic != Mnemonic.Lea || throwBody[0].Op0Register != NativeReg.RCX
            || !throwBody[0].IsIPRelativeMemoryOperand || throwBody[0].IPRelativeMemoryAddress != proof.NameAddress
            || throwBody[1].Mnemonic != Mnemonic.Call || throwBody[1].Op0Kind != OpKind.NearBranch64
            || X86ExceptionHelpers.GetMessageFactory(app, throwBody[1].NearBranchTarget) is not
                { FullTypeName: "System.MissingMethodException", Kind: X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage }
            || throwBody[2].Mnemonic != Mnemonic.Mov || throwBody[2].Op0Register != NativeReg.RCX || throwBody[2].Op1Register != NativeReg.RAX
            || throwBody[3].Mnemonic != Mnemonic.Xor || throwBody[3].Op0Register != NativeReg.EDX || throwBody[3].Op1Register != NativeReg.EDX
            || throwBody[4].Mnemonic != Mnemonic.Call || throwBody[4].Op0Kind != OpKind.NearBranch64) return null;
        var raiseVa = throwBody[4].NearBranchTarget;
        if (raiseVa != keys.il2cpp_raise_exception && raiseVa != keys.il2cpp_vm_exception_raise
            && raiseVa != keys.il2cpp_codegen_raise_exception && X86ExceptionHelpers.GetStackResetRaiser(app, raiseVa) == null) return null;
        return new OutlinedIcallWrapper(icall, proof.ForwardedSlots, proof.ConstantSlots);
    }

    private static bool MatchesInternalCallSignature(string name, MethodAnalysisContext method)
    {
        var open = name.IndexOf('(');
        if (open < 0) return true;
        if (!name.EndsWith(")", StringComparison.Ordinal)) return false;
        var list = name.Substring(open + 1, name.Length - open - 2);
        var parameters = list.Length == 0 ? Array.Empty<string>() : list.Split(',');
        return parameters.Length == method.Parameters.Count && parameters.Select((parameter, index) =>
            string.Equals(parameter.Trim().Replace('/', '+'), method.Parameters[index].ParameterType.FullName.Replace('/', '+'),
                StringComparison.Ordinal)).All(matches => matches);
    }

    // Generalized outlined RGCTX tail-forwarding wrapper (e.g. `0x18002D570`: optional metadata/cctor guard,
    // constant metadata-usage arg injection, `[methodInfo+0x38]` RGCTX lookup, indirect `jmp [mi+0/8]`).
    private static bool TryRecoverRgctxTailWrapper(MethodAnalysisContext method, Graphs.ISILControlFlowGraph cfg,
        ISIL.Instruction call, ulong targetVa, X64CallingConventionResolver convention, AppCache cache)
    {
        var wrapper = cache.RgctxTailWrapper.GetOrAdd(targetVa, va => ProveRgctxTailWrapper(method.AppContext, va));
        if (wrapper == null || ReferenceEquals(wrapper.Target, method) || wrapper.Target.IsAbstract
            || convention.ReturnsViaHiddenBuffer(wrapper.Target))
            return false;
        if (!HasValidNativeArgumentLayout(call)) return false;

        var target = wrapper.Target;
        var totalArgs = (target.IsStatic ? 0 : 1) + target.Parameters.Count;
        if (wrapper.ArgMap.Count != totalArgs) return false;

        if (target.IsVoid)
        {
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable retLocal
                && cfg.Instructions.Any(i => !ReferenceEquals(i, call) && DeadCodeEliminator.UsedLocals(i).Contains(retLocal)))
                return false;
        }
        else if (call.OpCode != OpCode.Call || call.Operands[1] is not LocalVariable result
            || result.Register.Name != convention.ReturnRegister(target).Name)
            return false;

        var argBase = call.OpCode == OpCode.Call ? 2 : 1;
        var regs = call.NativeArgumentRegisters!;
        var mapped = new List<IOperand>(totalArgs);
        for (var slot = 0; slot < totalArgs; slot++)
        {
            if (!wrapper.ArgMap.TryGetValue(slot, out var src)) return false;
            IOperand op;
            if (src.ConstantOperand != null)
            {
                op = src.ConstantOperand;
            }
            else if (src.CallerRegName != null)
            {
                var pos = regs.IndexOf(src.CallerRegName);
                if (pos < 0 || argBase + pos >= call.Operands.Count) return false;
                op = call.Operands[argBase + pos];
            }
            else return false;

            var expectedType = !target.IsStatic && slot == 0
                ? target.DeclaringType!
                : target.Parameters[slot - (target.IsStatic ? 0 : 1)].ParameterType;
            if (!NativeMethodInfoDispatchRecovery.Compatible(op, expectedType)
                && !NativeSharedCallRecovery.ScalarIntegerInput(method, call, op, expectedType))
                return false;
            mapped.Add(op);
        }

        if (wrapper.CctorType != null && wrapper.CctorType.Methods.Any(m => m.Name == ".cctor")
            && !ObjectAllocationRecovery.IsInitializedBefore(method, call, wrapper.CctorType))
        {
            var blk = cfg.FindBlockByInstruction(call);
            var idx = blk?.Instructions.IndexOf(call) ?? -1;
            if (blk != null && idx >= 0)
                blk.Instructions.Insert(idx, new ISIL.Instruction(call.Index, OpCode.RunClassConstructor, wrapper.CctorType));
        }

        if (target.IsVoid)
        {
            call.OpCode = OpCode.CallVoid;
            var ops = new List<IOperand>(1 + mapped.Count) { target };
            ops.AddRange(mapped);
            call.SetOperands(ops);
        }
        else
        {
            var res = (LocalVariable)call.Operands[1];
            var ops = new List<IOperand>(2 + mapped.Count) { target, res };
            ops.AddRange(mapped);
            call.SetOperands(ops);
            res.Type = target.ReturnType;
        }
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
        return true;
    }

    private static OutlinedRgctxTailWrapper? ProveRgctxTailWrapper(ApplicationAnalysisContext app, ulong address)
    {
        if (app.MetadataVersion is < 29 or > 31.1f) return null;
        var cctorInit = X86ClassInitHelpers.GetInitializer(app);
        if (cctorInit == null) return null;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var body = DecodeLinear(app, address, 192);
        if (body == null || body.Count < 10 || body.Count > 48) return null;
        var last = body[^1];
        if (last.Mnemonic != Mnemonic.Jmp) return null;
        var jmpIsMem = last.Op0Kind == OpKind.Memory && last.MemoryIndex == NativeReg.None
            && last.MemorySize.GetSize() == 8 && last.MemoryDisplacement64 is 0 or 8;
        if (last.Op0Kind != OpKind.Register && !jmpIsMem) return null;
        var jmpReg = jmpIsMem ? last.MemoryBase.GetFullRegister() : last.Op0Register.GetFullRegister();

        // Symbolically simulate register values across the linear stub (skipping verified metadata/cctor guards).
        var regVal = new Dictionary<NativeReg, object>
        {
            [NativeReg.RCX] = "rcx", [NativeReg.RDX] = "rdx", [NativeReg.R8] = "r8", [NativeReg.R9] = "r9",
        };
        TypeAnalysisContext? cctorType = null;

        for (var i = 0; i < body.Count - 1; i++)
        {
            var ins = body[i];
            if (ins.Mnemonic is Mnemonic.Push or Mnemonic.Pop) continue;
            if (ins.Mnemonic is Mnemonic.Sub or Mnemonic.Add && ins.Op0Register == NativeReg.RSP) continue;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.MemoryBase == NativeReg.RSP) continue;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory && ins.MemoryBase == NativeReg.RSP) continue;
            if (ins.HasLockPrefix && ins.Mnemonic == Mnemonic.Or && ins.MemoryBase == NativeReg.RSP) continue;

            // Skip proven metadata-init guard: `cmp [flag], 0; ... jne target` with `call initMeta`
            if (ins.Mnemonic == Mnemonic.Cmp && ins.IsIPRelativeMemoryOperand && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0)
                continue;
            if (ins.Mnemonic == Mnemonic.Mov && ins.IsIPRelativeMemoryOperand && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 1)
                continue;
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Register == NativeReg.RCX && ins.IsIPRelativeMemoryOperand
                && i + 1 < body.Count && body[i + 1].Mnemonic == Mnemonic.Call
                && (body[i + 1].NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata
                    || body[i + 1].NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata_inline))
            { i++; continue; }
            if (ins.Mnemonic == Mnemonic.Jne && ins.Op0Kind == OpKind.NearBranch64) continue;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Memory && (long)ins.MemoryDisplacement64 == cctorInit.CompletedOffset
                && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0) continue;
            if (ins.Mnemonic == Mnemonic.Call && ins.Op0Kind == OpKind.NearBranch64 && X86ClassInitHelpers.IsClassInitializer(app, ins.NearBranchTarget))
            {
                if (regVal.TryGetValue(NativeReg.RCX, out var ct) && ct is TypeAnalysisContext tCtx)
                    cctorType = tCtx;
                continue;
            }
            if (ins.FlowControl != FlowControl.Next) return null;

            if (ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsxd && ins.Op0Kind == OpKind.Register)
            {
                var dst = ins.Op0Register.GetFullRegister();
                if (ins.Op1Kind == OpKind.Register)
                {
                    var src = ins.Op1Register.GetFullRegister();
                    if (regVal.TryGetValue(src, out var sv)) regVal[dst] = sv;
                    else regVal.Remove(dst);
                }
                else if (ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8)
                {
                    var va = ins.IPRelativeMemoryAddress;
                    object? resolvedGlobal = null;
                    if (app.LibCpp2IlContext.GetMethodGlobalByAddress(va) is { IsValid: true } mu
                        && app.ResolveContextForMethod(mu) is { } mc)
                        resolvedGlobal = mc;
                    else if (app.LibCpp2IlContext.GetRawTypeGlobalByAddress(va) is { Type: MetadataUsageType.TypeInfo, IsValid: true } tu
                        && app.ResolveIl2CppType(tu.AsType()) is { } tc)
                        resolvedGlobal = tc;
                    else if (app.LibCpp2IlContext.GetLiteralByAddress(va) is { } strLit)
                        resolvedGlobal = new StringLiteral(strLit);
                    if (resolvedGlobal != null) regVal[dst] = resolvedGlobal;
                    else regVal.Remove(dst);
                }
                else if (ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == NativeReg.None && ins.MemorySize.GetSize() == 8
                    && regVal.TryGetValue(ins.MemoryBase.GetFullRegister(), out var baseVal))
                {
                    var disp = checked((long)ins.MemoryDisplacement64);
                    if (baseVal is MethodAnalysisContext ownerMi && disp == 0x38)
                        regVal[dst] = new RgctxBox(ownerMi, null);
                    else if (baseVal is TypeAnalysisContext ownerTy && disp == 0xC0)
                        regVal[dst] = new RgctxBox(null, ownerTy);
                    else if (baseVal is RgctxBox box && disp >= 0 && disp % 8 == 0)
                    {
                        var slot = (int)(disp / 8);
                        var entry = box.Method != null
                            ? RgctxResolver.ResolveMethodEntry(box.Method, slot)
                            : RgctxResolver.ResolveTypeEntry(box.Type!, slot);
                        if (entry is RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } rm })
                            regVal[dst] = rm;
                        else regVal.Remove(dst);
                    }
                    else if (baseVal is MethodAnalysisContext targetMi && disp is 0 or 8)
                        regVal[dst] = new TargetFuncPtr(targetMi, disp);
                    else regVal.Remove(dst);
                }
                else if (ins.Op1Kind.IsImmediate())
                {
                    regVal[dst] = new Immediate(unchecked((long)ins.GetImmediate(1)));
                }
                else regVal.Remove(dst);
            }
            else if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register)
            {
                regVal[ins.Op0Register.GetFullRegister()] = new Immediate(0);
            }
            else return null;
        }

        TargetFuncPtr? fp = null;
        if (jmpIsMem)
        {
            if (regVal.TryGetValue(jmpReg, out var miTargetObj) && miTargetObj is MethodAnalysisContext directMi)
                fp = new TargetFuncPtr(directMi, unchecked((long)last.MemoryDisplacement64));
        }
        else if (regVal.TryGetValue(jmpReg, out var fnObj) && fnObj is TargetFuncPtr directFp)
        {
            fp = directFp;
        }
        if (fp == null) return null;
        var target = fp.Method;
        if (target.UnderlyingPointer == 0 || target.IsAbstract || target.DeclaringType == null
            || target.GenericParameters.Count != 0 || !MetadataValueProof.IsClosedClassToken(target.DeclaringType)
            || target is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }
            || target.IsVirtual && !target.IsFinal
            || !target.IsStatic && target.DeclaringType.IsValueType)
            return null;
        if (fp.Offset == 8 && (target.DeclaringType.IsValueType
            || target is ConcreteGenericMethodAnalysisContext { NativeEntryRegistration.AdjustorThunkPtr: not 0 }))
            return null;

        var totalArgs = (target.IsStatic ? 0 : 1) + target.Parameters.Count;
        if (totalArgs > 3) return null; // hidden MethodInfo* sits in slot totalArgs (<= 3 = r9)
        var argRegs = new[] { NativeReg.RCX, NativeReg.RDX, NativeReg.R8, NativeReg.R9 };
        // Verify hidden MethodInfo* slot holds `target`!
        if (!regVal.TryGetValue(argRegs[totalArgs], out var miObj) || !ReferenceEquals(miObj, target))
            return null;

        var argMap = new Dictionary<int, OutlinedArgSource>();
        for (var s = 0; s < totalArgs; s++)
        {
            if (!regVal.TryGetValue(argRegs[s], out var v)) return null;
            if (v is string regName) argMap[s] = new OutlinedArgSource(regName, null);
            else if (v is IOperand constOp) argMap[s] = new OutlinedArgSource(null, constOp);
            else return null;
        }
        return new OutlinedRgctxTailWrapper(target, cctorType, argMap);
    }

    private sealed class RgctxBox(MethodAnalysisContext? m, TypeAnalysisContext? t)
    {
        internal readonly MethodAnalysisContext? Method = m;
        internal readonly TypeAnalysisContext? Type = t;
    }

    private sealed class TargetFuncPtr(MethodAnalysisContext m, long off)
    {
        internal readonly MethodAnalysisContext Method = m;
        internal readonly long Offset = off;
    }

    // Recognizer D: MSVC LTCG constant-MethodInfo* specialized generic clones
    // (`0x18000BD30` List<int>..ctor, `0x1803C0940` SetStruct<bool>, `0x1803C08D0` SetStruct<float>,
    //  `0x180013E20` Enumerable.ToList<long>, `0x18002C750` RepeatedField<float>.Equals,
    //  `0x180016100` List<object>.Add, `0x18000BE50` List<int>.Add, etc.).
    private static ConcreteGenericMethodAnalysisContext? ProveLtcgConstantMethodInfoClone(ApplicationAnalysisContext app, ulong cloneVa)
    {
        if (app.Binary is not PE { is32Bit: false } pe || app.MetadataVersion is < 29 or > 31.1f) return null;
        if (app.MethodsByAddress.ContainsKey(cloneVa)) return null;
        if (app.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention) return null;

        // Step 1: Scan entry linear block (up to 24 insns) for `mov miReg, [slotVa]` resolving to a closed ConcreteGenericMethod.
        var entry = DecodeEntryBlock(app, cloneVa, 24);
        if (entry == null || entry.Count < 4) return null;

        ulong slotVa = 0;
        NativeReg miReg = NativeReg.None;
        ConcreteGenericMethodAnalysisContext? candidate = null;
        var limit = Math.Min(entry.Count, 24);
        for (var i = 0; i < limit; i++)
        {
            var ins = entry[i];
            if (i > 0 && ins.FlowControl != FlowControl.Next) break;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 8
                && ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8)
            {
                var va = ins.IPRelativeMemoryAddress;
                if (app.LibCpp2IlContext.GetMethodGlobalByAddress(va) is { IsValid: true } mu
                    && app.ResolveContextForMethod(mu) is ConcreteGenericMethodAnalysisContext cgm
                    && !cgm.IsPartialInstantiation && !cgm.IsAbstract && cgm.DeclaringType != null
                    && MetadataValueProof.IsClosedClassToken(cgm.DeclaringType)
                    && !convention.ReturnsViaHiddenBuffer(cgm))
                {
                    slotVa = va;
                    miReg = ins.Op0Register;
                    candidate = cgm;
                    break;
                }
            }
        }
        if (candidate == null || slotVa == 0 || miReg == NativeReg.None) return null;

        var isValInst = !candidate.IsStatic && candidate.DeclaringType!.IsValueType;
        var orig = RuntimeGenericMethodResolution.Resolve(candidate.BaseMethodContext,
            candidate.TypeGenericParameters.ToArray(), candidate.MethodGenericParameters.ToArray(),
            allowValueTypeReceiver: isValInst);
        if (orig == null || orig.UnderlyingPointer == 0 || orig.UnderlyingPointer == cloneVa) return null;

        // Decode bounded CFGs of both cloneVa and orig.UnderlyingPointer and compare structural invariants!
        var cloneCfg = DecodeBoundedFunction(pe, cloneVa, 256);
        var origCfg = DecodeBoundedFunction(pe, orig.UnderlyingPointer, 256);
        if (cloneCfg == null || origCfg == null) return null;

        // Step 2: Verify `cloneVa` actually uses `miReg` for its OWN RGCTX (`[miReg+0x38]` or `[miReg+0x20] -> [+0xC0]`).
        var usesSelfRgctx = false;
        foreach (var ins in cloneCfg.Instructions)
        {
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == NativeReg.None
                && ins.MemorySize.GetSize() == 8 && ins.MemoryBase == miReg
                && ins.MemoryDisplacement64 is 0x38 or 0x20)
            {
                usesSelfRgctx = true;
                break;
            }
        }
        if (!usesSelfRgctx) return null;

        // Step 3: Structural equivalence checks between cloneVa and origVa!
        // (a) Instruction count within comparable budget.
        var diff = Math.Abs(cloneCfg.Instructions.Count - origCfg.Instructions.Count);
        if (diff > Math.Max(20, origCfg.Instructions.Count / 3)) return null;

        // (b) Direct external call targets (excluding metadata-init & class-init helpers) MUST be a subset of origVa's calls,
        //     and no extra user managed calls may exist in cloneVa.
        var keys = app.GetOrCreateKeyFunctionAddresses();
        bool IsBenignRuntimeHelper(ulong va) =>
            va == keys.il2cpp_codegen_initialize_runtime_metadata
            || va == keys.il2cpp_codegen_initialize_runtime_metadata_inline
            || X86ClassInitHelpers.IsClassInitializer(app, va)
            || X86ClassInitHelpers.IsMetadataInitializer(app, va)
            || X86ClassInitHelpers.IsMetadataInitializer2Arg(app, va);

        var origCalls = new HashSet<ulong>(origCfg.ExternalCalls.Where(va => !IsBenignRuntimeHelper(va)));
        var cloneCalls = new HashSet<ulong>(cloneCfg.ExternalCalls.Where(va => !IsBenignRuntimeHelper(va)));
        // Allow cloneCalls to omit a call (e.g. constant-folded branch) or match exactly, NEVER add an extra external call!
        if (!cloneCalls.IsSubsetOf(origCalls)) return null;

        // (c) RIP-relative global data accesses: every global in cloneVa MUST be in origVa OR be `slotVa` itself
        //     OR be a 1-byte metadata-init flag OR a known GC write-barrier global!
        var barrier = WriteBarrierRecovery.GetBarrierInfo(app);
        foreach (var g in cloneCfg.DataGlobals)
        {
            if (g == slotVa || origCfg.DataGlobals.Contains(g)) continue;
            if (g == barrier.FlagAddress || g == barrier.BitmapAddress) continue;
            // Allow 1-byte metadata-init flags (loaded/stored by cmp/mov byte).
            if (cloneCfg.ByteFlagGlobals.Contains(g)) continue;
            return null;
        }

        // (d) Indirect call/jump presence must agree (prevents confusing a direct call wrapper with an RGCTX-dispatch body).
        if (cloneCfg.IndirectDispatchCount > origCfg.IndirectDispatchCount + 1) return null;

        return candidate;
    }

    private sealed class BoundedNativeCfg
    {
        internal readonly List<NativeIns> Instructions = [];
        internal readonly HashSet<ulong> ExternalCalls = [];
        internal readonly HashSet<ulong> DataGlobals = [];
        internal readonly HashSet<ulong> ByteFlagGlobals = [];
        internal int IndirectDispatchCount;
    }

    private static BoundedNativeCfg? DecodeBoundedFunction(PE pe, ulong entryVa, int maxInsns)
    {
        var result = new BoundedNativeCfg();
        var visited = new HashSet<ulong>();
        var queue = new Queue<ulong>();
        queue.Enqueue(entryVa);
        var minVa = entryVa;
        var maxVa = entryVa + 0x4000;

        while (queue.Count > 0 && result.Instructions.Count < maxInsns)
        {
            var va = queue.Dequeue();
            while (visited.Add(va) && result.Instructions.Count < maxInsns)
            {
                if (!pe.TryReadReadOnlyExecutableBytes(va, 15, out var bytes) || bytes.Length == 0)
                    return null;
                var dec = Decoder.Create(64, new ByteArrayCodeReader(bytes));
                dec.IP = va;
                var ins = dec.Decode();
                if (ins.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(va, ins.Length, out _))
                    return null;
                result.Instructions.Add(ins);

                if (ins.IsIPRelativeMemoryOperand && ins.Mnemonic != Mnemonic.Lea)
                {
                    result.DataGlobals.Add(ins.IPRelativeMemoryAddress);
                    if (ins.MemorySize.GetSize() == 1)
                        result.ByteFlagGlobals.Add(ins.IPRelativeMemoryAddress);
                }
                else if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand)
                {
                    result.DataGlobals.Add(ins.IPRelativeMemoryAddress);
                }

                switch (ins.FlowControl)
                {
                    case FlowControl.Next:
                        va = ins.NextIP;
                        break;
                    case FlowControl.Call:
                        if (ins.Op0Kind == OpKind.NearBranch64)
                            result.ExternalCalls.Add(ins.NearBranchTarget);
                        va = ins.NextIP;
                        break;
                    case FlowControl.IndirectCall:
                        result.IndirectDispatchCount++;
                        va = ins.NextIP;
                        break;
                    case FlowControl.IndirectBranch:
                        result.IndirectDispatchCount++;
                        goto nextBlock;
                    case FlowControl.ConditionalBranch:
                        if (ins.Op0Kind == OpKind.NearBranch64 && ins.NearBranchTarget >= minVa && ins.NearBranchTarget < maxVa)
                            queue.Enqueue(ins.NearBranchTarget);
                        va = ins.NextIP;
                        break;
                    case FlowControl.UnconditionalBranch:
                        if (ins.Op0Kind == OpKind.NearBranch64)
                        {
                            if (ins.NearBranchTarget >= minVa && ins.NearBranchTarget < maxVa)
                                queue.Enqueue(ins.NearBranchTarget);
                            else
                                result.ExternalCalls.Add(ins.NearBranchTarget);
                        }
                        goto nextBlock;
                    case FlowControl.Return:
                    case FlowControl.Interrupt:
                    case FlowControl.Exception:
                        goto nextBlock;
                    default:
                        return null;
                }
            }
            nextBlock:;
        }
        if (result.Instructions.Count >= maxInsns) return null;
        return result;
    }

    private static bool TryRecoverExactLtcgDuplicate(MethodAnalysisContext method, ISIL.Instruction call, ulong targetVa,
        Dictionary<LocalVariable, ISIL.Instruction> definitions, AppCache cache)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } pe) return false;
        var argStart = call.OpCode == OpCode.Call ? 2 : 1;
        if (call.Operands.Count <= argStart) return false;

        // Case 1: MethodInfo*-taking LTCG duplicate (caller passes a proven RuntimeMethodInfoAnalysisContext).
        for (var i = argStart; i < call.Operands.Count; i++)
        {
            if (MetadataValueProof.Origin(call.Operands[i], definitions) is not RuntimeMethodInfoAnalysisContext mi)
                continue;
            ulong origVa = 0;
            if (mi.RepresentedMethod is ConcreteGenericMethodAnalysisContext cgm && !cgm.IsPartialInstantiation && !cgm.IsAbstract)
            {
                var isValInst = !cgm.IsStatic && cgm.DeclaringType?.IsValueType == true;
                var resolved = RuntimeGenericMethodResolution.Resolve(cgm.BaseMethodContext,
                    cgm.TypeGenericParameters.ToArray(), cgm.MethodGenericParameters.ToArray(),
                    allowValueTypeReceiver: isValInst);
                origVa = resolved?.UnderlyingPointer ?? cgm.UnderlyingPointer;
            }
            else if (mi.RepresentedMethod.UnderlyingPointer != 0)
            {
                origVa = mi.RepresentedMethod.UnderlyingPointer;
            }
            if (origVa != 0 && origVa != targetVa && method.AppContext.MethodsByAddress.ContainsKey(origVa)
                && cache.ExactDuplicates.GetOrAdd((targetVa, origVa), pair => AreExactCfgDuplicates(pe, pair.Item1, pair.Item2, method.AppContext)))
            {
                if (RewriteDuplicateCallTarget(method, call, origVa))
                    return true;
            }
        }

        // Case 2: MethodInfo*-free LTCG duplicate on a known closed receiver type (class, struct ref, or &struct).
        IOperand? rcxOp = null;
        if (call.NativeArgumentRegisters is { } nativeRegs)
        {
            var rcxIdx = nativeRegs.IndexOf("rcx");
            if (rcxIdx >= 0 && argStart + rcxIdx < call.Operands.Count) rcxOp = call.Operands[argStart + rcxIdx];
        }
        else if (argStart < call.Operands.Count)
        {
            rcxOp = call.Operands[argStart];
        }
        var recvType = rcxOp switch
        {
            LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true } vt } } => vt,
            AddressOf { Target: LocalVariable { Type: { IsValueType: true } vt2 } } => vt2,
            LocalVariable { Type: { } directT } when directT is not PointerTypeAnalysisContext and not ByRefTypeAnalysisContext => directT,
            _ => null,
        };
        if (recvType != null && MetadataValueProof.IsClosedClassToken(recvType))
        {
            var matchedVa = 0UL;
            var checkedVas = new HashSet<ulong>();
            var candidates = recvType is GenericInstanceTypeAnalysisContext git
                ? (IEnumerable<MethodAnalysisContext>)git.GenericType.Methods
                : recvType.Methods;
            foreach (var m in candidates)
            {
                if (m.IsStatic) continue;
                var candidateVa = m.UnderlyingPointer;
                if (recvType is GenericInstanceTypeAnalysisContext git2)
                {
                    var concrete = RuntimeGenericMethodResolution.Resolve(m, git2.GenericArguments.ToArray(), [],
                        allowValueTypeReceiver: git2.IsValueType);
                    candidateVa = concrete?.UnderlyingPointer ?? 0;
                }
                if (candidateVa == 0 || candidateVa == targetVa || !checkedVas.Add(candidateVa)
                    || !method.AppContext.MethodsByAddress.ContainsKey(candidateVa))
                    continue;
                if (cache.ExactDuplicates.GetOrAdd((targetVa, candidateVa), pair => AreExactCfgDuplicates(pe, pair.Item1, pair.Item2, method.AppContext)))
                {
                    if (matchedVa != 0 && matchedVa != candidateVa) return false;
                    matchedVa = candidateVa;
                }
            }
            if (matchedVa != 0)
            {
                return RewriteDuplicateCallTarget(method, call, matchedVa);
            }
        }

        return false;
    }

    private static bool RewriteDuplicateCallTarget(MethodAnalysisContext method, ISIL.Instruction call, ulong canonicalVa)
    {
        if (!method.AppContext.MethodsByAddress.TryGetValue(canonicalVa, out var targets) || targets.Count == 0)
            return false;
        if (targets.All(t => t.IsVoid) && call.OpCode == OpCode.Call)
        {
            // Unmapped calls are lifted as `Call target, rax, args...`; convert to CallVoid when the
            // canonical target is void and the dummy rax destination is unused.
            if (call.Operands.Count >= 2 && call.Operands[1] is LocalVariable dummyRet
                && method.ControlFlowGraph!.Instructions.Any(other => !ReferenceEquals(other, call) && DeadCodeEliminator.UsedLocals(other).Contains(dummyRet)))
                return false;
            call.OpCode = OpCode.CallVoid;
            call.RemoveOperandAt(1);
        }
        // Directly bind unique non-generic canonical methods because ResolveAll already ran before latePass
        // and ResolveAmbiguousCalls skips single-target entries.
        if (targets is [{ } singleTarget]
            && singleTarget is not ConcreteGenericMethodAnalysisContext
            && !singleTarget.IsAbstract
            && method.AppContext.InstructionSet.CallingConventionResolver is { } conv
            && !conv.ReturnsViaHiddenBuffer(singleTarget))
        {
            var retOk = singleTarget.IsVoid
                ? call.OpCode == OpCode.CallVoid
                : call.OpCode == OpCode.Call && call.Operands.Count >= 2
                    && call.Operands[1] is LocalVariable retLoc
                    && retLoc.Register.Name == conv.ReturnRegister(singleTarget).Name;
            if (retOk && (call.NativeArgumentRegisters == null || conv.HasCompleteRawArguments(call, singleTarget)))
            {
                call.SetOperand(0, singleTarget);
                if (call.NativeArgumentRegisters != null)
                    conv.RemapRawArguments(call, singleTarget);
                if (!singleTarget.IsVoid && call.Operands[1] is LocalVariable typedRet)
                    typedRet.Type = singleTarget.ReturnType;
                return true;
            }
        }
        call.SetOperand(0, new Immediate(unchecked((long)canonicalVa)));
        return true;
    }

    private static bool AreExactCfgDuplicates(PE pe, ulong vaA, ulong vaB, ApplicationAnalysisContext? app = null)
    {
        var cfgA = DecodeBoundedFunction(pe, vaA, 256);
        var cfgB = DecodeBoundedFunction(pe, vaB, 256);
        if (cfgA == null || cfgB == null) return false;
        return AreEquivalentNativeBodies(cfgA.Instructions, cfgB.Instructions, app);
    }

    internal static bool AreEquivalentNativeBodies(IEnumerable<NativeIns> bodyA, IEnumerable<NativeIns> bodyB,
        ApplicationAnalysisContext? app = null)
    {
        var listA = bodyA.Where(ins => ins.Mnemonic != Mnemonic.Nop).ToList();
        var listB = bodyB.Where(ins => ins.Mnemonic != Mnemonic.Nop).ToList();
        if (listA.Count == 0 || listA.Count != listB.Count)
            return false;

        var flagsA = app != null ? CollectInitGuardFlags(listA, app) : null;
        var flagsB = app != null ? CollectInitGuardFlags(listB, app) : null;
        var flagMap = new Dictionary<ulong, ulong>();

        var idxA = new Dictionary<ulong, int>(listA.Count);
        var idxB = new Dictionary<ulong, int>(listB.Count);
        for (var i = 0; i < listA.Count; i++)
        {
            idxA[listA[i].IP] = i;
            idxB[listB[i].IP] = i;
        }

        // Split into basic blocks at branch targets and right after non-Next instructions.
        var blocksA = PartitionBasicBlocks(listA, idxA);
        var blocksB = PartitionBasicBlocks(listB, idxB);
        if (blocksA.Count != blocksB.Count)
            return false;

        var blockOfA = new int[listA.Count];
        var blockOfB = new int[listB.Count];
        for (var bi = 0; bi < blocksA.Count; bi++)
        {
            var (sa, la) = blocksA[bi];
            var (sb, lb) = blocksB[bi];
            if (la != lb) return false;
            for (var k = 0; k < la; k++)
            {
                blockOfA[sa + k] = bi;
                blockOfB[sb + k] = bi;
            }
        }

        InstructionInfoFactory? infoFactory = null;
        for (var bi = 0; bi < blocksA.Count; bi++)
        {
            var (sa, len) = blocksA[bi];
            var (sb, _) = blocksB[bi];
            var savedFlagMap = flagMap.Count > 0 || flagsA != null ? new Dictionary<ulong, ulong>(flagMap) : null;
            var lockstepOk = true;
            for (var k = 0; k < len; k++)
            {
                if (!InstructionsEquivalent(listA[sa + k], listB[sb + k], idxA, idxB, blockOfA, blockOfB, flagsA, flagsB, flagMap))
                {
                    lockstepOk = false;
                    break;
                }
            }
            if (lockstepOk) continue;
            if (savedFlagMap != null) flagMap = savedFlagMap;

            // Allow proven data-independent straight-line scheduling swaps inside a matched basic block
            // (preserving exact terminator/call at the block end).
            var hasTerminator = listA[sa + len - 1].FlowControl != FlowControl.Next || listB[sb + len - 1].FlowControl != FlowControl.Next;
            var interiorLen = hasTerminator ? len - 1 : len;
            if (hasTerminator
                && !InstructionsEquivalent(listA[sa + len - 1], listB[sb + len - 1], idxA, idxB, blockOfA, blockOfB, flagsA, flagsB, flagMap))
                return false;
            if (interiorLen <= 1 || interiorLen > 32)
                return false;

            infoFactory ??= new InstructionInfoFactory();
            var matchedB = new bool[interiorLen];
            for (var ka = 0; ka < interiorLen; ka++)
            {
                var insA = listA[sa + ka];
                var found = false;
                for (var kb = 0; kb < interiorLen; kb++)
                {
                    if (matchedB[kb]) continue;
                    var insB = listB[sb + kb];
                    var candidateFlagMap = flagsA != null ? new Dictionary<ulong, ulong>(flagMap) : null;
                    if (!InstructionsEquivalent(insA, insB, idxA, idxB, blockOfA, blockOfB, flagsA, flagsB, flagMap))
                    {
                        if (candidateFlagMap != null) flagMap = candidateFlagMap;
                        continue;
                    }
                    // Verify insB can legally commute past every still-unmatched earlier instruction in block B.
                    var canHoist = true;
                    for (var m = 0; m < kb; m++)
                    {
                        if (!matchedB[m] && !AreDataIndependent(listB[sb + m], insB, infoFactory))
                        {
                            canHoist = false;
                            break;
                        }
                    }
                    if (!canHoist)
                    {
                        if (candidateFlagMap != null) flagMap = candidateFlagMap;
                        continue;
                    }
                    matchedB[kb] = true;
                    found = true;
                    break;
                }
                if (!found) return false;
            }
        }
        return true;

        static bool MnemonicsEquivalent(Mnemonic a, Mnemonic b) => a == b || (a, b) switch
        {
            (Mnemonic.Movaps, Mnemonic.Movups) or (Mnemonic.Movups, Mnemonic.Movaps) => true,
            (Mnemonic.Movapd, Mnemonic.Movupd) or (Mnemonic.Movupd, Mnemonic.Movapd) => true,
            (Mnemonic.Movdqa, Mnemonic.Movdqu) or (Mnemonic.Movdqu, Mnemonic.Movdqa) => true,
            _ => false,
        };

        static bool InstructionsEquivalent(
            NativeIns a, NativeIns b,
            Dictionary<ulong, int> idxA, Dictionary<ulong, int> idxB,
            int[] blockOfA, int[] blockOfB,
            HashSet<ulong>? flagsA, HashSet<ulong>? flagsB,
            Dictionary<ulong, ulong> flagMap)
        {
            if (!MnemonicsEquivalent(a.Mnemonic, b.Mnemonic) || a.OpCount != b.OpCount || a.FlowControl != b.FlowControl
                || a.HasLockPrefix != b.HasLockPrefix || a.HasRepPrefix != b.HasRepPrefix
                || a.HasRepnePrefix != b.HasRepnePrefix || a.SegmentPrefix != b.SegmentPrefix)
                return false;
            for (var op = 0; op < a.OpCount; op++)
            {
                var ka = a.GetOpKind(op);
                var kb = b.GetOpKind(op);
                if (ka != kb) return false;
                switch (ka)
                {
                    case OpKind.Register:
                        if (a.GetOpRegister(op) != b.GetOpRegister(op)) return false;
                        break;
                    case OpKind.Memory:
                        if (a.IsIPRelativeMemoryOperand != b.IsIPRelativeMemoryOperand || a.MemorySize != b.MemorySize) return false;
                        if (a.IsIPRelativeMemoryOperand)
                        {
                            var addrA = a.IPRelativeMemoryAddress;
                            var addrB = b.IPRelativeMemoryAddress;
                            if (addrA != addrB)
                            {
                                // Allow TU-local 1-byte metadata-init guard flags to differ 1-to-1 when
                                // both guard the exact same metadata slot inside identical init blocks.
                                if (a.MemorySize.GetSize() == 1 && flagsA != null && flagsB != null
                                    && flagsA.Contains(addrA) && flagsB.Contains(addrB))
                                {
                                    if (flagMap.TryGetValue(addrA, out var mapped) ? mapped != addrB : flagMap.ContainsValue(addrB)) return false;
                                    flagMap[addrA] = addrB;
                                }
                                else return false;
                            }
                        }
                        else if (a.MemoryBase != b.MemoryBase || a.MemoryIndex != b.MemoryIndex
                            || a.MemoryIndexScale != b.MemoryIndexScale || a.MemoryDisplacement64 != b.MemoryDisplacement64)
                            return false;
                        break;
                    case OpKind.NearBranch16:
                    case OpKind.NearBranch32:
                    case OpKind.NearBranch64:
                        var aIn = idxA.TryGetValue(a.NearBranchTarget, out var ta);
                        var bIn = idxB.TryGetValue(b.NearBranchTarget, out var tb);
                        if (aIn != bIn) return false;
                        if (aIn ? blockOfA[ta] != blockOfB[tb] : a.NearBranchTarget != b.NearBranchTarget) return false;
                        break;
                    default:
                        if (ka.IsImmediate() && a.GetImmediate(op) != b.GetImmediate(op)) return false;
                        break;
                }
            }
            return true;
        }

        static List<(int Start, int Length)> PartitionBasicBlocks(List<NativeIns> insns, Dictionary<ulong, int> idxMap)
        {
            var leaders = new bool[insns.Count];
            leaders[0] = true;
            for (var i = 0; i < insns.Count; i++)
            {
                var ins = insns[i];
                if (ins.FlowControl != FlowControl.Next && i + 1 < insns.Count)
                    leaders[i + 1] = true;
                if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    && ins.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                    && idxMap.TryGetValue(ins.NearBranchTarget, out var targetIdx))
                    leaders[targetIdx] = true;
            }
            var blocks = new List<(int Start, int Length)>();
            var start = 0;
            for (var i = 1; i < insns.Count; i++)
            {
                if (leaders[i])
                {
                    blocks.Add((start, i - start));
                    start = i;
                }
            }
            blocks.Add((start, insns.Count - start));
            return blocks;
        }

        static bool Schedulable(Mnemonic mnemonic) => mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx
            or Mnemonic.Movsxd or Mnemonic.Lea or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movapd or Mnemonic.Movupd
            or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Movss or Mnemonic.Movsd or Mnemonic.Movd or Mnemonic.Movq
            or Mnemonic.Add or Mnemonic.Sub or Mnemonic.Xor or Mnemonic.And or Mnemonic.Or or Mnemonic.Not
            or Mnemonic.Neg or Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Shl or Mnemonic.Shr or Mnemonic.Sar
            or Mnemonic.Addss or Mnemonic.Addsd or Mnemonic.Subss or Mnemonic.Subsd or Mnemonic.Mulss or Mnemonic.Mulsd
            or Mnemonic.Cvtss2sd or Mnemonic.Cvtsd2ss or Mnemonic.Cvtsi2ss or Mnemonic.Cvtsi2sd
            or Mnemonic.Cvttss2si or Mnemonic.Cvttsd2si;

        static bool AreDataIndependent(NativeIns earlier, NativeIns later, InstructionInfoFactory factory)
        {
            if (earlier.FlowControl != FlowControl.Next || later.FlowControl != FlowControl.Next
                || !Schedulable(earlier.Mnemonic) || !Schedulable(later.Mnemonic)) return false;
            if (earlier.HasLockPrefix || later.HasLockPrefix || earlier.Mnemonic == Mnemonic.Xchg || later.Mnemonic == Mnemonic.Xchg) return false;
            // Disallow reordering across flag producer/consumer pairs or two flag producers.
            var eModFlags = earlier.RflagsModified != RflagsBits.None;
            var lModFlags = later.RflagsModified != RflagsBits.None;
            var eReadFlags = earlier.RflagsRead != RflagsBits.None;
            var lReadFlags = later.RflagsRead != RflagsBits.None;
            if ((eModFlags && (lReadFlags || lModFlags)) || (lModFlags && eReadFlags)) return false;

            // Iced reuses the factory's backing arrays. Consume each result before requesting the next.
            var eInfo = factory.GetInfo(earlier);
            var eMemory = eInfo.GetUsedMemory().ToArray();
            var eReads = new HashSet<NativeReg>();
            var eWrites = new HashSet<NativeReg>();
            foreach (var r in eInfo.GetUsedRegisters())
            {
                var full = r.Register.GetFullRegister();
                if (r.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite) eReads.Add(full);
                if (r.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite) eWrites.Add(full);
            }
            var lInfo = factory.GetInfo(later);
            var lReads = new HashSet<NativeReg>();
            var lWrites = new HashSet<NativeReg>();
            foreach (var r in lInfo.GetUsedRegisters())
            {
                var full = r.Register.GetFullRegister();
                if (r.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite) lReads.Add(full);
                if (r.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite) lWrites.Add(full);
            }
            foreach (var w in eWrites)
                if (lReads.Contains(w) || lWrites.Contains(w)) return false;
            foreach (var w in lWrites)
                if (eReads.Contains(w)) return false;

            // Memory dependence check (Lea does not access memory).
            var eMem = false;
            var eWritesMem = false;
            if (earlier.Mnemonic != Mnemonic.Lea)
            {
                foreach (var m in eMemory)
                {
                    eMem = true;
                    if (m.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                        eWritesMem = true;
                }
            }
            var lMem = false;
            var lWritesMem = false;
            if (later.Mnemonic != Mnemonic.Lea)
            {
                foreach (var m in lInfo.GetUsedMemory())
                {
                    lMem = true;
                    if (m.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                        lWritesMem = true;
                }
            }
            if (eMem && lMem && (eWritesMem || lWritesMem))
            {
                // Allow disjoint fixed-offset accesses off the same base register (e.g. [rsp+20h] vs [rsp+30h]).
                if (earlier.MemoryBase == NativeReg.None || earlier.MemoryBase != later.MemoryBase
                    || earlier.MemoryIndex != NativeReg.None || later.MemoryIndex != NativeReg.None
                    || earlier.IsIPRelativeMemoryOperand || later.IsIPRelativeMemoryOperand)
                    return false;
                var eOff = unchecked((long)earlier.MemoryDisplacement64);
                var lOff = unchecked((long)later.MemoryDisplacement64);
                var eSize = earlier.MemorySize.GetSize();
                var lSize = later.MemorySize.GetSize();
                if (eSize <= 0 || lSize <= 0) return false;
                if (eOff < lOff + lSize && lOff < eOff + eSize) return false;
            }
            return true;
        }

        static HashSet<ulong> CollectInitGuardFlags(List<NativeIns> insns, ApplicationAnalysisContext appCtx)
        {
            var keys = appCtx.GetOrCreateKeyFunctionAddresses();
            var flags = new HashSet<ulong>();
            for (var i = 0; i < insns.Count; i++)
            {
                var ins = insns[i];
                if (ins.Mnemonic == Mnemonic.Cmp && ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 1
                    && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0)
                {
                    var flagVa = ins.IPRelativeMemoryAddress;
                    var sawInitCall = false;
                    var sawSetOne = false;
                    for (var k = i + 1; k < Math.Min(insns.Count, i + 12); k++)
                    {
                        var cur = insns[k];
                        if (cur.Mnemonic == Mnemonic.Call && cur.Op0Kind == OpKind.NearBranch64
                            && (cur.NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata
                                || cur.NearBranchTarget == keys.il2cpp_codegen_initialize_runtime_metadata_inline))
                            sawInitCall = true;
                        if (cur.Mnemonic == Mnemonic.Mov && cur.IsIPRelativeMemoryOperand && cur.MemorySize.GetSize() == 1
                            && cur.IPRelativeMemoryAddress == flagVa && cur.Op1Kind.IsImmediate() && cur.GetImmediate(1) == 1)
                            sawSetOne = true;
                    }
                    if (sawInitCall && sawSetOne) flags.Add(flagVa);
                }
            }
            return flags;
        }
    }

    private const int ExactLtcgMaxInsns = 96;
    private const int ExactLtcgPrefixLen = 8;

    private static bool TryComputeEntryPrefixFingerprint(PE pe, ReadOnlySpan<byte> raw, ulong entryVa, byte[] buf, out (int Count, ulong Hash) fingerprint)
    {
        fingerprint = default;
        if (!pe.TryMapVirtualAddressToRaw(entryVa, out var rawOffset) || rawOffset < 0 || rawOffset >= raw.Length)
            return false;
        var len = Math.Min(buf.Length, raw.Length - (int)rawOffset);
        if (len <= 0) return false;
        raw.Slice((int)rawOffset, len).CopyTo(buf);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(buf, 0, len));
        decoder.IP = entryVa;
        var endIp = entryVa + (ulong)len;

        var count = 0;
        ulong hash = 14695981039346656037UL;
        const ulong prime = 1099511628211UL;

        while (count < ExactLtcgPrefixLen && decoder.IP < endIp)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) return false;
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Nop) continue;
            count++;
            hash = (hash ^ (ulong)ins.Mnemonic) * prime;
            hash = (hash ^ (ulong)ins.OpCount) * prime;
            for (var op = 0; op < ins.OpCount; op++)
            {
                var kind = ins.GetOpKind(op);
                hash = (hash ^ (ulong)kind) * prime;
                if (kind == OpKind.Register)
                    hash = (hash ^ (ulong)ins.GetOpRegister(op)) * prime;
                else if (kind == OpKind.Memory && !ins.IsIPRelativeMemoryOperand)
                {
                    hash = (hash ^ (ulong)ins.MemoryBase) * prime;
                    hash = (hash ^ ins.MemoryDisplacement64) * prime;
                }
            }
            if (ins.FlowControl is FlowControl.Return or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch or FlowControl.Interrupt or FlowControl.Exception)
                break;
        }
        if (count == 0) return false;
        fingerprint = (count, hash);
        return true;
    }

    private static Dictionary<(int Count, ulong Hash), List<ulong>> GetOrBuildFingerprintIndex(ApplicationAnalysisContext app, AppCache cache)
    {
        var lazy = cache.FingerprintIndex;
        if (lazy == null)
        {
            var created = new Lazy<Dictionary<(int Count, ulong Hash), List<ulong>>>(
                () => BuildFingerprintIndex(app), System.Threading.LazyThreadSafetyMode.ExecutionAndPublication);
            lazy = System.Threading.Interlocked.CompareExchange(ref cache.FingerprintIndex, created, null) ?? created;
        }
        return lazy.Value;
    }

    private static Dictionary<(int Count, ulong Hash), List<ulong>> BuildFingerprintIndex(ApplicationAnalysisContext app)
    {
        var index = new Dictionary<(int Count, ulong Hash), List<ulong>>();
        if (app.Binary is not PE { is32Bit: false } pe) return index;
        var raw = pe.GetRawBinaryContent();
        var buf = new byte[128];
        foreach (var kv in app.MethodsByAddress)
        {
            var va = kv.Key;
            if (va == 0) continue;
            var methods = kv.Value;
            if (methods.Count == 0) continue;
            // Only index VAs that have at least one non-abstract, non-partial-generic method.
            var hasEligible = false;
            for (var i = 0; i < methods.Count; i++)
            {
                var m = methods[i];
                if (!m.IsAbstract && m is not ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true })
                { hasEligible = true; break; }
            }
            if (!hasEligible) continue;
            var nextStart = app.GetAddressOfNextFunctionStart(va);
            if (nextStart > va && nextStart - va > ExactLtcgMaxInsns * 8UL) continue;
            if (!TryComputeEntryPrefixFingerprint(pe, raw, va, buf, out var fp)) continue;
            if (fp.Count < 4) continue;
            if (!index.TryGetValue(fp, out var list))
                index[fp] = list = [];
            list.Add(va);
        }
        return index;
    }

    private static MethodAnalysisContext? ProvePackedByteConversion(ApplicationAnalysisContext app, PE pe, ulong address)
    {
        // A cheap entry filter is only candidate selection. Acceptance below
        // requires both complete unwind-bounded bodies and the exact ABI.
        if (!pe.TryReadReadOnlyExecutableBytes(address, 7, out var entry)
            || entry[0] != 0x48 || entry[1] != 0x8B || entry[2] != 0xC4
            || entry[3] != 0x48 || entry[4] != 0x89 || entry[5] != 0x50 || entry[6] != 0x10)
            return null;
        var packedType = app.Assemblies.Select(assembly => assembly.GetTypeByFullName("UnityEngine.Color32"))
            .FirstOrDefault(type => type != null);
        var candidates = packedType?.Methods.Where(method => method.IsStatic && !method.IsAbstract
            && method.Name == "op_Implicit" && method.Parameters.Count == 1
            && method.Parameters[0].ParameterType.FullName == "UnityEngine.Color"
            && NativeMethodInfoDispatchRecovery.SameType(method.ReturnType, packedType)).ToArray();
        if (candidates is not [var canonical] || app.InstructionSet.CallingConventionResolver is not X64CallingConventionResolver convention
            || convention.ReturnsViaHiddenBuffer(canonical) || TypeSizes.UnboxedSize(canonical.ReturnType, 8) != 4
            || TypeSizes.UnboxedSize(canonical.Parameters[0].ParameterType, 8) != 16
            || X86RegisterInputs.ForApplication(app)?.DoesNotRead(canonical.UnderlyingPointer, NativeReg.RDX) != true)
            return null;
        var outlinedBody = ReadWholeBody(address);
        var canonicalBody = ReadWholeBody(canonical.UnderlyingPointer);
        return outlinedBody != null && canonicalBody != null
            && NativePackedByteConversionProof.AreEquivalent(outlinedBody, canonicalBody) ? canonical : null;

        List<NativeIns>? ReadWholeBody(ulong va)
        {
            if (pe.GetRuntimeFunctionRange(va) is not { } range || range.Start != va || range.End <= va || range.End - va > 512
                || !pe.IsExceptionHandlerFree(va) || !pe.TryReadReadOnlyExecutableBytes(va, checked((int)(range.End - va)), out var bytes))
                return null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = va;
            var body = new List<NativeIns>();
            while (decoder.IP < range.End)
            {
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return null;
                body.Add(instruction);
            }
            return decoder.IP == range.End ? body : null;
        }
    }

    private static MethodAnalysisContext? ProveExactLtcgClone(ApplicationAnalysisContext app, ulong targetVa, AppCache cache)
    {
        if (app.Binary is not PE { is32Bit: false } pe || targetVa == 0 || app.MethodsByAddress.ContainsKey(targetVa))
            return null;
        // Never hijack runtime helpers (null checks, throw helpers, exception factories, class inits, interface invokers)
        // that happen to share a short structural body with a managed method (e.g. Instruction.NullCheck).
        if (X86NullCheckHelpers.GetThrowTarget(app, targetVa) != 0
            || X86ExceptionHelpers.IsPureRaiser(app, targetVa)
            || X86ExceptionHelpers.GetStackResetRaiser(app, targetVa) != null
            || X86ExceptionHelpers.GetThrownType(app, targetVa) != null
            || X86ExceptionHelpers.GetDefaultFactoryType(app, targetVa) != null
            || X86ExceptionHelpers.GetMessageFactory(app, targetVa) != null
            || X86ClassInitHelpers.IsClassInitializer(app, targetVa)
            || X86InterfaceInvoker.ForApplication(app)?.Describe(targetVa) != null)
            return null;
        if (ProvePackedByteConversion(app, pe, targetVa) is { } packedConversion)
            return packedConversion;
        var buf = new byte[128];
        if (!TryComputeEntryPrefixFingerprint(pe, pe.GetRawBinaryContent(), targetVa, buf, out var fp) || fp.Count < 4)
            return null;

        var fpIndex = GetOrBuildFingerprintIndex(app, cache);
        if (!fpIndex.TryGetValue(fp, out var candVas) || candVas.Count > 32) return null;

        var targetCfg = DecodeBoundedFunction(pe, targetVa, ExactLtcgMaxInsns);
        if (targetCfg == null || targetCfg.Instructions.Count(i => i.Mnemonic != Mnemonic.Nop) < 6) return null;

        var matchedVas = new List<ulong>();
        foreach (var candVa in candVas)
        {
            if (candVa == targetVa) continue;
            if (cache.ExactDuplicates.GetOrAdd((targetVa, candVa), pair => AreExactCfgDuplicates(pe, pair.Item1, pair.Item2, app)))
                matchedVas.Add(candVa);
        }
        if (matchedVas.Count == 0) return null;

        // Collect all eligible canonical methods across all structurally identical VAs.
        var matches = new List<(ulong Va, MethodAnalysisContext Method)>();
        foreach (var va in matchedVas)
        {
            if (!app.MethodsByAddress.TryGetValue(va, out var list)) continue;
            foreach (var m in list)
            {
                if (m.IsAbstract || m is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true })
                    continue;
                if (m.GenericParameters.Count > 0 && m is not ConcreteGenericMethodAnalysisContext)
                    continue;
                matches.Add((va, m));
            }
        }
        if (matches.Count == 0) return null;

        // Require the native body does not read the hidden MethodInfo* slot (or unique match only if safe).
        // When there is a unique canonical method match, accept it if it is a concrete/non-generic method
        // whose hidden MethodInfo* argument is unused by targetVa (or has no MethodInfo* needed).
        var convention = app.InstructionSet.CallingConventionResolver as X64CallingConventionResolver;
        if (convention == null) return null;

        if (matches.Count == 1)
        {
            var single = matches[0].Method;
            if (convention.ReturnsViaHiddenBuffer(single)) return null;
            if (!MethodInfoSlotUnused(app, targetVa, single, convention)) return null;
            return single;
        }

        // Check if an exact byte-for-byte (non-flag-remapped) match uniquely identifies one method.
        var exactMatches = new List<MethodAnalysisContext>();
        foreach (var (va, m) in matches)
        {
            if (AreExactCfgDuplicates(pe, targetVa, va, app: null))
                exactMatches.Add(m);
        }
        if (exactMatches.Count == 1 && !convention.ReturnsViaHiddenBuffer(exactMatches[0])
            && MethodInfoSlotUnused(app, targetVa, exactMatches[0], convention))
            return exactMatches[0];

        // Disambiguate identical value-type instance vs static by-value overloads
        // (e.g. `Vector3::get_magnitude()` vs `Vector3::Magnitude(Vector3)`):
        // all matches must belong to the same non-enum value type, have identical return type,
        // identical ABI parameter layout (instance `this` == static by-value param 0 of `vt`),
        // and the native body must never write through `rcx`.
        var firstDecl = matches[0].Method.DeclaringType;
        var firstRet = matches[0].Method.ReturnType;
        if (firstDecl is not { IsValueType: true, IsEnumType: false } || convention.ReturnsViaHiddenBuffer(matches[0].Method))
            return null;

        MethodAnalysisContext? staticOverload = null;
        var expectedParamTypes = GetAbiParamTypes(matches[0].Method, firstDecl);
        if (expectedParamTypes == null) return null;
        foreach (var (_, m) in matches)
        {
            if (m.DeclaringType == null || !ReferenceEquals(m.DeclaringType, firstDecl)
                || !NativeMethodInfoDispatchRecovery.SameType(m.ReturnType, firstRet)
                || convention.ReturnsViaHiddenBuffer(m))
                return null;
            var pt = GetAbiParamTypes(m, firstDecl);
            if (pt == null || pt.Count != expectedParamTypes.Count) return null;
            for (var i = 0; i < pt.Count; i++)
                if (!NativeMethodInfoDispatchRecovery.SameType(pt[i], expectedParamTypes[i]))
                    return null;
            if (m.IsStatic)
            {
                if (staticOverload != null) return null;
                staticOverload = m;
            }
        }
        if (staticOverload != null && DoesNotWriteThroughRcx(targetCfg)
            && MethodInfoSlotUnused(app, targetVa, staticOverload, convention))
            return staticOverload;

        return null;

        static List<TypeAnalysisContext>? GetAbiParamTypes(MethodAnalysisContext m, TypeAnalysisContext vt)
        {
            var list = new List<TypeAnalysisContext>();
            if (!m.IsStatic) list.Add(vt);
            foreach (var p in m.Parameters) list.Add(p.ParameterType);
            return list.Count > 0 ? list : null;
        }

        static bool MethodInfoSlotUnused(ApplicationAnalysisContext appCtx, ulong va, MethodAnalysisContext m, X64CallingConventionResolver conv)
        {
            var expected = conv.ResolveForManaged(m);
            var managedCount = (m.IsStatic ? 0 : 1) + m.Parameters.Count;
            if (managedCount >= expected.Length) return true;
            if (expected[managedCount] is ISIL.Register r)
            {
                var nr = r.Name switch
                {
                    "rcx" => NativeReg.RCX,
                    "rdx" => NativeReg.RDX,
                    "r8" => NativeReg.R8,
                    "r9" => NativeReg.R9,
                    _ => NativeReg.None,
                };
                if (nr == NativeReg.None) return false;
                return X86RegisterInputs.ForApplication(appCtx)?.DoesNotRead(va, nr) == true;
            }
            return false;
        }

        static bool DoesNotWriteThroughRcx(BoundedNativeCfg cfg)
        {
            // Conservative flow-insensitive alias closure of `rcx` (never writes through any alias,
            // and never passes any alias to a call unless overwritten first).
            // Track exact aliases in cfg order; since LTCG clones like Vector3::Magnitude save rcx
            // into rbx/rdi and call init_metadata/cctor_init with unrelated RIP-relative rcx, check
            // that no call receives an rcx-derived register and no memory write targets an rcx-derived reg.
            var info = new InstructionInfoFactory();
            var aliases = new HashSet<NativeReg> { NativeReg.RCX.GetFullRegister() };
            foreach (var ins in cfg.Instructions)
            {
                if (ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch)
                    return false;
                if (ins.FlowControl == FlowControl.Call)
                {
                    if (aliases.Contains(NativeReg.RCX.GetFullRegister())
                        || aliases.Contains(NativeReg.RDX.GetFullRegister())
                        || aliases.Contains(NativeReg.R8.GetFullRegister())
                        || aliases.Contains(NativeReg.R9.GetFullRegister()))
                        return false;
                    aliases.Remove(NativeReg.RAX.GetFullRegister());
                    aliases.Remove(NativeReg.RCX.GetFullRegister());
                    aliases.Remove(NativeReg.RDX.GetFullRegister());
                    aliases.Remove(NativeReg.R8.GetFullRegister());
                    aliases.Remove(NativeReg.R9.GetFullRegister());
                    aliases.Remove(NativeReg.R10.GetFullRegister());
                    aliases.Remove(NativeReg.R11.GetFullRegister());
                    continue;
                }
                if (ins.Op0Kind == OpKind.Memory
                    && ((ins.MemoryBase != NativeReg.None && aliases.Contains(ins.MemoryBase.GetFullRegister()))
                        || (ins.MemoryIndex != NativeReg.None && aliases.Contains(ins.MemoryIndex.GetFullRegister()))))
                {
                    var access = info.GetInfo(ins).GetOpAccess(0);
                    if (access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        return false;
                }
                if (ins.Op0Kind == OpKind.Register)
                {
                    var dst = ins.Op0Register.GetFullRegister();
                    if ((ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Register && aliases.Contains(ins.Op1Register.GetFullRegister()))
                        || (ins.Mnemonic == Mnemonic.Lea && ins.MemoryBase != NativeReg.None && aliases.Contains(ins.MemoryBase.GetFullRegister())))
                    {
                        aliases.Add(dst);
                    }
                    else
                    {
                        var access = info.GetInfo(ins).GetOpAccess(0);
                        if (access == OpAccess.Write)
                            aliases.Remove(dst);
                    }
                }
            }
            return true;
        }
    }

    private static List<NativeIns>? DecodeEntryBlock(ApplicationAnalysisContext app, ulong address, int maxInsns)
    {
        if (address == 0 || !app.Binary.TryMapVirtualAddressToRaw(address, out var rawOffset)) return null;
        var raw = app.Binary.GetRawBinaryContent();
        if (rawOffset < 0 || rawOffset >= raw.Length) return null;
        var len = Math.Min(maxInsns * 15, raw.Length - (int)rawOffset);
        var bytes = raw.Slice((int)rawOffset, len).ToArray();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var list = new List<NativeIns>();
        while (list.Count < maxInsns && decoder.IP < address + (ulong)len)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid)
                return list.Count > 0 && decoder.IP >= address + (ulong)len ? list : null;
            if (ins.Mnemonic == Mnemonic.Int3) break;
            list.Add(ins);
            if (ins.FlowControl != FlowControl.Next) break;
        }
        return list;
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
