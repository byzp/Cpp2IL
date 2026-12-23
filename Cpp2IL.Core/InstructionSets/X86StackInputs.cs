using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Sound non-leaf incoming stack-slot non-read proof for managed x64 IL2CPP methods
// whose parameters cannot alias the caller's outgoing MethodInfo stack slot
// (no ValueType receiver, no ByRef/Pointer/IntPtr/UIntPtr or >8B struct params).
internal static class X86StackInputs
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<(ulong, long), bool>> Cache = new();

    internal static bool DoesNotRead(ApplicationAnalysisContext app, ulong address, long incomingOffset)
    {
        if (address == 0 || incomingOffset < 0x28 || incomingOffset % 8 != 0 || incomingOffset > 1 << 20
            || app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet)
            return false;

        return Cache.GetValue(app, _ => new()).GetOrAdd((address, incomingOffset),
            key => Prove(app, pe, key.Item1, key.Item2));
    }

    internal static bool IsManagedNonAliasingCallee(MethodAnalysisContext method)
    {
        if (method.Definition == null || method.GenericParameters.Count != 0 || method is ConcreteGenericMethodAnalysisContext
            || method.Definition.IsUnmanagedCallersOnly
            || (method.Attributes & (MethodAttributes.PinvokeImpl | MethodAttributes.Abstract)) != 0
            || (method.Definition.MethodImplAttributes & (MethodImplAttributes.CodeTypeMask
                | MethodImplAttributes.ManagedMask | MethodImplAttributes.InternalCall)) != 0
            || method.DeclaringType is not { IsValueType: false, GenericParameters.Count: 0 })
            return false;

        foreach (var p in method.Parameters)
        {
            var t = p.ParameterType;
            if (t is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext)
                return false;
            if (t.FullName is "System.IntPtr" or "System.UIntPtr")
                return false;
            if (t.IsValueType && !t.IsEnumType && NativeScalarValueLayout.Width(t) == null)
                return false;
        }
        return true;
    }

    internal static bool IsManagedAbiMethod(MethodAnalysisContext method, ulong address) =>
        method.UnderlyingPointer == address && method.Definition != null && method.GenericParameters.Count == 0
        && !method.Definition.IsUnmanagedCallersOnly
        && (method.Attributes & (MethodAttributes.PinvokeImpl | MethodAttributes.Abstract)) == 0
        && (method.Definition.MethodImplAttributes & (MethodImplAttributes.CodeTypeMask
            | MethodImplAttributes.ManagedMask | MethodImplAttributes.InternalCall)) == 0
        && method.DeclaringType is { GenericParameters.Count: 0 } && method is not ConcreteGenericMethodAnalysisContext;

    private sealed class AliasMap(long?[] values) : IEquatable<AliasMap>
    {
        internal readonly long?[] Values = values;
        internal static readonly AliasMap Empty = new(new long?[15]);
        internal bool TryGet(Register r, out long offset)
        {
            var idx = RegIndex(r);
            if (idx >= 0 && Values[idx] is { } v) { offset = v; return true; }
            offset = 0;
            return false;
        }
        internal bool Contains(Register r) => RegIndex(r) is >= 0 and var idx && Values[idx].HasValue;
        internal AliasMap CloneWith(Register r, long? value)
        {
            var next = (long?[])Values.Clone();
            var idx = RegIndex(r);
            if (idx >= 0) next[idx] = value;
            return new AliasMap(next);
        }
        internal AliasMap CloneWithoutVolatile(long? raxValue = null)
        {
            var next = (long?[])Values.Clone();
            next[RegIndex(Register.RAX)] = raxValue;
            next[RegIndex(Register.RCX)] = null;
            next[RegIndex(Register.RDX)] = null;
            next[RegIndex(Register.R8)] = null;
            next[RegIndex(Register.R9)] = null;
            next[RegIndex(Register.R10)] = null;
            next[RegIndex(Register.R11)] = null;
            return new AliasMap(next);
        }
        public bool Equals(AliasMap? other)
        {
            if (other == null) return false;
            for (var i = 0; i < 15; i++)
                if (Values[i] != other.Values[i]) return false;
            return true;
        }
        public override bool Equals(object? obj) => obj is AliasMap m && Equals(m);
        public override int GetHashCode()
        {
            var h = 17;
            for (var i = 0; i < 15; i++) h = unchecked(h * 31 + (Values[i]?.GetHashCode() ?? 0));
            return h;
        }
    }

    private readonly record struct State(ulong Address, long Stack, AliasMap Aliases);

    internal static bool Prove(ApplicationAnalysisContext app, PE pe, ulong entryAddress, long incomingOffset, int maximumInstructions = 4096)
    {
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var resolver = app.InstructionSet.CallingConventionResolver as X64CallingConventionResolver;
        if (resolver == null) return false;
        var infoFactory = new InstructionInfoFactory();
        var decoded = new Dictionary<ulong, Instruction?>();

        Instruction? Decode(ulong ip)
        {
            if (decoded.TryGetValue(ip, out var cached)) return cached;
            if (!pe.TryReadReadOnlyBytes(ip, 15, out var bytes)) return decoded[ip] = null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
            decoder.IP = ip;
            var ins = decoder.Decode();
            return decoded[ip] = ins.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(ip, ins.Length, out _) ? null : ins;
        }

        bool IsKnownNonReturning(ulong target) => target != 0 && (
            ThrowHelperRecovery.GetThrownException(app, target) != null
            || X86ExceptionHelpers.IsPureRaiser(app, target)
            || X86ExceptionHelpers.GetStackResetRaiser(app, target) != null
            || X86ExceptionHelpers.IsInvalidCastRaiser(app, target)
            || X86NativeNonReturningCalls.ForApplication(app, target));

        bool IsKnownSmallCAbiHelper(ulong target) => target != 0 && (
            target == keys.il2cpp_vm_object_is_inst
            || target == keys.il2cpp_object_new || target == keys.il2cpp_vm_object_new || target == keys.il2cpp_codegen_object_new
            || target == keys.il2cpp_value_box || target == keys.il2cpp_vm_object_box
            || target == keys.il2cpp_raise_exception || target == keys.il2cpp_vm_exception_raise
            || target == keys.il2cpp_codegen_initialize_runtime_metadata
            || target == keys.il2cpp_codegen_initialize_runtime_metadata_inline
            || X86ClassInitHelpers.IsClassInitializer(app, target)
            || X86RuntimeMetadataProtocol.IsOutlinedFencedWrapper(app, target)
            || NativeArrayHelperRecovery.Find(app, target) != null
            || ThrowHelperRecovery.GetThrownException(app, target) != null
            || X86ExceptionHelpers.GetDefaultFactoryType(app, target) != null
            || X86ExceptionHelpers.GetMessageFactory(app, target) != null
            || X86ExceptionHelpers.GetStackResetRaiser(app, target) != null
            || X86ExceptionHelpers.IsInvalidCastRaiser(app, target));

        var pending = new Stack<State>();
        pending.Push(new State(entryAddress, 0, AliasMap.Empty));
        var seen = new HashSet<State>();
        var remaining = maximumInstructions;

        while (pending.Count > 0)
        {
            var state = pending.Pop();
            if (!seen.Add(state)) continue;
            if (remaining-- <= 0 || !pe.IsExceptionHandlerFree(state.Address)
                || Decode(state.Address) is not { } ins || ins.IsInvalid || ins.IP != state.Address || ins.NextIP <= state.Address
                || ins.SegmentPrefix is Register.FS or Register.GS)
                return false;

            if (ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch or FlowControl.Interrupt or FlowControl.Exception)
                return false;

            var used = infoFactory.GetInfo(ins);

            // Step 1: Verify every memory operand (read or write) on this instruction.
            foreach (var mem in used.GetUsedMemory())
            {
                if (mem.Segment is not (Register.None or Register.SS or Register.DS)) return false;
                var isRead = mem.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
                var isWrite = mem.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
                var width = mem.MemorySize.GetSize();
                if ((isRead || isWrite) && (width <= 0 || width > 16)) return false;

                var indexFull = mem.Index.GetFullRegister();
                if (indexFull == Register.RSP || state.Aliases.Contains(indexFull)) return false;

                var baseFull = mem.Base.GetFullRegister();
                long baseOffset;
                var isStackBased = false;
                if (baseFull == Register.RSP)
                {
                    baseOffset = state.Stack;
                    isStackBased = true;
                }
                else if (state.Aliases.TryGet(baseFull, out baseOffset))
                {
                    isStackBased = true;
                }

                if (isStackBased)
                {
                    if (mem.Index != Register.None) return false;
                    long start, end;
                    try { start = checked(baseOffset + unchecked((long)mem.Displacement)); end = checked(start + width - 1); }
                    catch (OverflowException) { return false; }

                    if (isRead && start <= incomingOffset + 7 && end >= incomingOffset) return false;
                    if (isWrite && end >= incomingOffset) return false;
                }
            }

            // Step 2: Strict whitelist on any instruction reading RSP or any tracked FrameAlias register!
            // Determine whether any read register is RSP or in state.Aliases.
            if (!TryStepRegistersAndStack(ins, used, state, out var nextStack, out var nextAliases, out var isCallHandled))
                return false;

            if (nextStack is < -(1 << 20) or > 0) return false;

            switch (ins.FlowControl)
            {
                case FlowControl.Return:
                    if (state.Stack != 0 || ins.Code != Code.Retnq) return false;
                    break;
                case FlowControl.Call:
                {
                    if (ins.Op0Kind != OpKind.NearBranch64) return false;
                    var target = ins.NearBranchTarget;
                    if (target == 0 || state.Stack > -0x20) return false;

                    // No FrameAlias may be passed in RDX, R8, or R9.
                    if (state.Aliases.Contains(Register.RDX) || state.Aliases.Contains(Register.R8) || state.Aliases.Contains(Register.R9))
                        return false;

                    // Compute targetOffset of [entry_rsp + incomingOffset] relative to callee_rsp = state.Stack - 8.
                    long targetOffset;
                    try { targetOffset = checked(incomingOffset - state.Stack + 8); }
                    catch (OverflowException) { return false; }

                    long? raxAliasAfterCall = null;
                    var rcxIsAlias = state.Aliases.TryGet(Register.RCX, out var rcxOffset);

                    if (app.MethodsByAddress.TryGetValue(target, out var methods) && methods is [{ } callee]
                        && IsManagedAbiMethod(callee, target))
                    {
                        // Check callee's maximum incoming stack parameter offset is strictly below targetOffset.
                        var maxCalleeOffset = MaxIncomingStackOffset(callee, resolver);
                        if (maxCalleeOffset < 0 || maxCalleeOffset + 7 >= targetOffset) return false;

                        if (rcxIsAlias)
                        {
                            if (!resolver.ReturnsViaHiddenBuffer(callee)) return false;
                            var structSize = TypeSizes.UnboxedSize(callee.ReturnType, 8);
                            if (structSize is not (> 0 and <= 4096)) return false;
                            if (rcxOffset < state.Stack + 0x20 || checked(rcxOffset + structSize) > 0) return false;
                            // Win64 ABI guarantees hidden-return-buffer callees return RCX in RAX.
                            raxAliasAfterCall = rcxOffset;
                        }
                    }
                    else if (IsKnownSmallCAbiHelper(target))
                    {
                        if (rcxIsAlias) return false;
                        // All small C-ABI helpers take <= 4 register args (0 stack args; shadow ends at +0x27).
                        if (0x27 >= targetOffset) return false;
                    }
                    else
                    {
                        // Unknown callee: only allow if no FrameAlias is held anywhere and leaf proof confirms
                        // callee never reads [callee_rsp + targetOffset].
                        if (rcxIsAlias || !Equals(state.Aliases, AliasMap.Empty)) return false;
                        if (!X86LeafStackInputs.DoesNotRead(pe, target, targetOffset)) return false;
                    }

                    if (!IsKnownNonReturning(target))
                        pending.Push(new State(ins.NextIP, state.Stack, state.Aliases.CloneWithoutVolatile(raxAliasAfterCall)));
                    break;
                }
                case FlowControl.ConditionalBranch:
                    if (ins.Op0Kind != OpKind.NearBranch64) return false;
                    pending.Push(new State(ins.NearBranchTarget, nextStack, nextAliases));
                    pending.Push(new State(ins.NextIP, nextStack, nextAliases));
                    break;
                case FlowControl.UnconditionalBranch:
                    if (ins.Op0Kind != OpKind.NearBranch64) return false;
                    pending.Push(new State(ins.NearBranchTarget, nextStack, nextAliases));
                    break;
                case FlowControl.Next:
                    pending.Push(new State(ins.NextIP, nextStack, nextAliases));
                    break;
                default:
                    return false;
            }
        }

        return true;
    }

    private static bool TryStepRegistersAndStack(Instruction ins, InstructionInfo used, State state,
        out long nextStack, out AliasMap nextAliases, out bool isCall)
    {
        nextStack = state.Stack;
        nextAliases = state.Aliases;
        isCall = ins.FlowControl == FlowControl.Call;
        if (isCall) return true;
        if (ins.FlowControl == FlowControl.Return) return true;

        // Check explicit whitelisted stack-adjustment / frame-alias forms first.
        // 1. push r64 (must not push RSP or a FrameAlias register, which would escape it to stack memory).
        if (ins.Mnemonic == Mnemonic.Push)
        {
            if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetSize() != 8) return false;
            var reg = ins.Op0Register;
            if (reg == Register.RSP || state.Aliases.Contains(reg)) return false;
            nextStack = checked(state.Stack - 8);
            return true;
        }
        // 2. pop r64 (must not pop RSP).
        if (ins.Mnemonic == Mnemonic.Pop)
        {
            if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetSize() != 8 || ins.Op0Register == Register.RSP) return false;
            nextStack = checked(state.Stack + 8);
            nextAliases = state.Aliases.CloneWith(ins.Op0Register, null);
            return true;
        }
        // 3. sub/add rsp, imm
        if (ins.Mnemonic is Mnemonic.Sub or Mnemonic.Add && ins.Op0Kind == OpKind.Register
            && ins.Op0Register == Register.RSP && ins.Op1Kind.IsImmediate())
        {
            var imm = unchecked((long)ins.GetImmediate(1));
            nextStack = ins.Mnemonic == Mnemonic.Sub ? checked(state.Stack - imm) : checked(state.Stack + imm);
            return true;
        }
        // 4. mov r64, rsp | mov r64, alias64 | mov rsp, alias64
        if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
        {
            var dstFull = ins.Op0Register.GetFullRegister();
            var srcFull = ins.Op1Register.GetFullRegister();
            if (srcFull == Register.RSP)
            {
                if (ins.Op0Register.GetSize() != 8 || ins.Op1Register.GetSize() != 8) return false;
                if (dstFull != Register.RSP) nextAliases = state.Aliases.CloneWith(dstFull, state.Stack);
                return true;
            }
            if (state.Aliases.TryGet(srcFull, out var srcOff))
            {
                if (ins.Op0Register.GetSize() != 8 || ins.Op1Register.GetSize() != 8) return false;
                if (dstFull == Register.RSP) nextStack = srcOff;
                else nextAliases = state.Aliases.CloneWith(dstFull, srcOff);
                return true;
            }
            if (dstFull == Register.RSP) return false; // mov rsp, unknown
            nextAliases = state.Aliases.CloneWith(dstFull, null);
            return true;
        }
        // 5. lea r64|rsp, [rsp|alias64 + disp] (no index, no segment)
        if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory)
        {
            var dstFull = ins.Op0Register.GetFullRegister();
            var baseFull = ins.MemoryBase.GetFullRegister();
            var indexFull = ins.MemoryIndex.GetFullRegister();
            if (indexFull == Register.RSP || state.Aliases.Contains(indexFull)) return false;

            if (baseFull == Register.RSP || state.Aliases.Contains(baseFull))
            {
                if (ins.Op0Register.GetSize() != 8 || ins.MemoryIndex != Register.None) return false;
                var baseOff = baseFull == Register.RSP ? state.Stack : (state.Aliases.TryGet(baseFull, out var bOff) ? bOff : 0);
                var resultOff = checked(baseOff + unchecked((long)ins.MemoryDisplacement64));
                if (dstFull == Register.RSP) nextStack = resultOff;
                else nextAliases = state.Aliases.CloneWith(dstFull, resultOff);
                return true;
            }
            if (dstFull == Register.RSP) return false;
            nextAliases = state.Aliases.CloneWith(dstFull, null);
            return true;
        }

        // For all other instructions:
        // - Must NOT write RSP.
        // - Must NOT read RSP or any FrameAlias register EXCEPT as a memory base already verified in Step 1!
        var memBase = ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory ? ins.MemoryBase.GetFullRegister() : Register.None;
        foreach (var regUse in used.GetUsedRegisters())
        {
            var full = regUse.Register.GetFullRegister();
            var isWrite = regUse.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
            var isRead = regUse.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite;

            if (full == Register.RSP && isWrite) return false;
            if (isRead && (full == Register.RSP || state.Aliases.Contains(full)))
            {
                // Allowed ONLY if this exact register is used strictly as the MemoryBase of a memory operand (not as a value operand!).
                if (full != memBase || HasRegisterValueOperand(ins, full))
                    return false;
            }
        }

        // Invalidate any FrameAlias register written by this instruction.
        long?[]? updated = null;
        foreach (var regUse in used.GetUsedRegisters())
        {
            if (regUse.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
            {
                var idx = RegIndex(regUse.Register.GetFullRegister());
                if (idx >= 0 && state.Aliases.Values[idx].HasValue)
                {
                    updated ??= (long?[])state.Aliases.Values.Clone();
                    updated[idx] = null;
                }
            }
        }
        if (updated != null) nextAliases = new AliasMap(updated);
        return true;
    }

    private static bool HasRegisterValueOperand(Instruction ins, Register fullReg)
    {
        for (var i = 0; i < ins.OpCount; i++)
            if (ins.GetOpKind(i) == OpKind.Register && ins.GetOpRegister(i).GetFullRegister() == fullReg)
                return true;
        return false;
    }

    private static long MaxIncomingStackOffset(MethodAnalysisContext callee, X64CallingConventionResolver resolver)
    {
        long maxOff = 0x20; // Win64 shadow space [callee_rsp+0x08 .. callee_rsp+0x27]
        foreach (var op in resolver.ResolveForManagedAtEntry(callee))
            if (op is ISIL.StackOffset slot && slot.Offset > maxOff)
                maxOff = slot.Offset;
        return maxOff;
    }

    private static int RegIndex(Register r) => r.GetFullRegister() switch
    {
        Register.RAX => 0, Register.RCX => 1, Register.RDX => 2, Register.RBX => 3,
        Register.RBP => 4, Register.RSI => 5, Register.RDI => 6, Register.R8 => 7,
        Register.R9 => 8, Register.R10 => 9, Register.R11 => 10, Register.R12 => 11,
        Register.R13 => 12, Register.R14 => 13, Register.R15 => 14,
        _ => -1,
    };
}
