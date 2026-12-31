using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// A guessed argument can disappear only when its original register is never
// read, on any path or in any direct callee, before a full independent write.
internal sealed class X86RegisterInputs(Func<ulong, Instruction?> read, int maximumInstructions = 1024,
    Func<ulong, bool>? nonReturning = null, Func<Instruction, Register, bool>? importedCallDoesNotRead = null,
    Func<ulong, Register, bool>? semanticCallDoesNotRead = null, Func<ulong, IReadOnlyList<ulong>?>? indirectBranchTargets = null,
    Func<ulong, ulong, IReadOnlyList<ulong>?>? functionBranchTargets = null,
    Func<ulong, ulong, ulong>? branchFunctionEntry = null)
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, X86RegisterInputs> Cache = new();
    private readonly Dictionary<ulong, Instruction?> instructions = [];
    private readonly Dictionary<(ulong, Register), Result> results = [];
    private readonly HashSet<(ulong, Register)> closedNonUses = [];
    private readonly InstructionInfoFactory info = new();
    private readonly object gate = new();
    private readonly Dictionary<ulong, bool> dwordReturns = [];
    private Func<Instruction, bool> validReturnInstruction = _ => true;

    internal static X86RegisterInputs? ForApplication(ApplicationAnalysisContext app)
    {
        if (app.Binary is not PE { is32Bit: false } pe) return null;
        return Cache.GetValue(app, context =>
        {
            Instruction? Read(ulong address)
            {
                if (!pe.TryReadReadOnlyBytes(address, 15, out var bytes)) return null;
                var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
                var instruction = decoder.Decode();
                return instruction.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(address, instruction.Length, out _) ? null : instruction;
            }
            IReadOnlyList<Instruction>? Body(ulong address)
            {
                if (!pe.IsExceptionHandlerFree(address)) return null;
                var body = new List<Instruction>();
                for (var count = 0; count < 64; count++)
                {
                    if (Read(address) is not { } instruction) return null;
                    body.Add(instruction);
                    if (instruction.FlowControl is not (FlowControl.Next or FlowControl.Call)) return body;
                    address = instruction.NextIP;
                }
                return null;
            }
            var keys = context.GetOrCreateKeyFunctionAddresses();
            var memoryCallbacks = X86MemoryCallbackInputs.ForBinary(pe);
            var trusted = new HashSet<ulong>(new[] { keys.il2cpp_vm_exception_raise, keys.il2cpp_raise_exception }.Where(address => address != 0));
            bool DoesNotReturn(ulong address)
            {
                var hasCached = context.NonReturningFunctionsByAddress.TryGetValue(address, out var cached);
                if (hasCached && cached) return true;
                // Complete exception construction/raise proofs can establish a
                // non-returning path beyond the generic shallow call walk.
                if (ThrowHelperRecovery.GetThrownException(context, address) != null
                    || X86NativeNonReturningCalls.ForApplication(context, address))
                {
                    context.NonReturningFunctionsByAddress[address] = true;
                    return true;
                }
                if (hasCached) return false;
                var proven = X86NonReturningCalls.Prove(address, trusted, Body);
                context.NonReturningFunctionsByAddress[address] = proven;
                return proven;
            }
            return new X86RegisterInputs(Read, maximumInstructions: 8192, nonReturning: DoesNotReturn,
                importedCallDoesNotRead: (instruction, register) => ImportedCallDoesNotRead(pe, instruction, register)
                    || memoryCallbacks.DoesNotRead(instruction, register),
                semanticCallDoesNotRead: (address, register) => SemanticCallDoesNotRead(context, address, register),
                functionBranchTargets: X86NativeSwitchTargets.ForBinary(pe).TargetsForFunction,
                branchFunctionEntry: X86NativeSwitchTargets.ForBinary(pe).EntryForBranch)
            { validReturnInstruction = instruction => pe.IsExceptionHandlerFree(instruction.IP) };
        });
    }

    internal bool ReturnsWithZeroHighDword(ulong address)
    {
        lock (gate)
        {
            if (dwordReturns.TryGetValue(address, out var cached)) return cached;
            var pending = new Stack<(ulong Address, bool ZeroHigh)>(); pending.Push((address, false));
            var seen = new HashSet<(ulong, bool)>(); var remaining = maximumInstructions; var returned = false;
            while (pending.Count > 0)
            {
                var (current, zeroHigh) = pending.Pop();
                if (!seen.Add((current, zeroHigh))) continue;
                if (remaining-- <= 0) return dwordReturns[address] = false;
                if (!instructions.TryGetValue(current, out var decoded)) instructions[current] = decoded = read(current);
                if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != current
                    || instruction.NextIP <= current || !validReturnInstruction(instruction)) return dwordReturns[address] = false;
                foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                {
                    if (used.Register.GetFullRegister() != Register.RAX) continue;
                    // Iced reports an EAX write as a full RAX write because
                    // the architecture also clears its upper dword.
                    var dword = instruction.Op0Kind == OpKind.Register
                        && instruction.Op0Register.GetFullRegister() == Register.RAX && instruction.Op0Register.GetSize() == 4;
                    if (used.Access is OpAccess.Write or OpAccess.ReadWrite)
                    {
                        if (dword || used.Register.GetSize() == 4) zeroHigh = true;
                        else if (used.Register.GetSize() == 8) zeroHigh = instruction.Mnemonic is Mnemonic.Xor or Mnemonic.Sub
                            && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                            && instruction.Op0Register == instruction.Op1Register;
                    }
                    else if (!dword && used.Register.GetSize() == 8 && used.Access is OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        zeroHigh = false;
                }
                switch (instruction.FlowControl)
                {
                    case FlowControl.Return:
                        if (!zeroHigh) return dwordReturns[address] = false;
                        returned = true; break;
                    case FlowControl.Call:
                        if (instruction.Op0Kind != OpKind.NearBranch64) return dwordReturns[address] = false;
                        if (nonReturning?.Invoke(instruction.NearBranchTarget) != true) pending.Push((instruction.NextIP, false));
                        break;
                    case FlowControl.IndirectCall:
                        pending.Push((instruction.NextIP, false)); break;
                    case FlowControl.UnconditionalBranch:
                    case FlowControl.ConditionalBranch:
                        if (instruction.Op0Kind != OpKind.NearBranch64) return dwordReturns[address] = false;
                        pending.Push((instruction.NearBranchTarget, zeroHigh));
                        if (instruction.FlowControl == FlowControl.ConditionalBranch) pending.Push((instruction.NextIP, zeroHigh));
                        break;
                    case FlowControl.Next:
                        pending.Push((instruction.NextIP, zeroHigh)); break;
                    default:
                        return dwordReturns[address] = false;
                }
            }
            return dwordReturns[address] = returned;
        }
    }

    internal static Register NormalizeRegister(Register register)
    {
        var full = register.GetFullRegister();
        if (full >= Register.ZMM0 && full <= Register.ZMM15)
            return (Register)((int)Register.XMM0 + ((int)full - (int)Register.ZMM0));
        return full;
    }

    private static bool IsXmm(Register register) => register >= Register.XMM0 && register <= Register.XMM15;

    [ThreadStatic]
    private static HashSet<ulong>? _activeSemanticCalls;

    // Recovered managed behavior uses its complete signature, including the
    // IL2CPP MethodInfo and structure-return slots. Unspecified extra native
    // registers are not additional managed arguments. Runtime APIs below have
    // their documented C ABI rather than an implicit managed MethodInfo slot.
    internal static bool SemanticCallDoesNotRead(ApplicationAnalysisContext app, ulong address, Register register)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet) return false;
        var active = _activeSemanticCalls ??= new HashSet<ulong>();
        if (!active.Add(address)) return false;
        try
        {
            return SemanticCallDoesNotReadCore(app, address, register);
        }
        finally
        {
            active.Remove(address);
        }
    }

    private static bool SemanticCallDoesNotReadCore(ApplicationAnalysisContext app, ulong address, Register register)
    {
        register = NormalizeRegister(register);
        if (register == Register.RCX && NativeCachedPredicateInputs.DoesNotReadMethodInfo(app, address)) return true;
        var isXmm = IsXmm(register);
        if (register is Register.R8 or Register.R9 || isXmm)
        {
            var keys = app.GetOrCreateKeyFunctionAddresses();
            if (X86ClassInitHelpers.IsClassInitializer(app, address) || address == keys.il2cpp_vm_object_is_inst
                || address == keys.il2cpp_object_new || address == keys.il2cpp_vm_object_new || address == keys.il2cpp_codegen_object_new
                || address == keys.il2cpp_raise_exception || address == keys.il2cpp_vm_exception_raise
                || address == keys.il2cpp_value_box || address == keys.il2cpp_vm_object_box
                || address == keys.il2cpp_array_new_specific || address == keys.il2cpp_vm_array_new_specific
                || address == keys.SzArrayNew
                || address == keys.il2cpp_resolve_icall || address == keys.InternalCalls_Resolve) return true;
            // A completely matched checked access has two input slots for a
            // load and three for a store. Its bounds exception and GC barrier
            // remain effects; extra registers are not managed array inputs.
            if (NativeArrayHelperRecovery.Find(app, address) is { } helper
                && (isXmm || register == Register.R9 || !helper.Store)) return true;
            // These complete proofs construct a fresh default exception from
            // fixed class data (or a proven private empty string). They retain
            // construction/raise effects and have no incoming managed inputs.
            if (ThrowHelperRecovery.GetThrownException(app, address) != null
                || X86ExceptionHelpers.GetDefaultFactoryType(app, address) != null
                || X86ExceptionHelpers.GetMessageFactory(app, address) != null
                || X86ExceptionHelpers.GetStackResetRaiser(app, address) != null
                || X86ExceptionHelpers.IsInvalidCastRaiser(app, address)
                || X86RuntimeMetadataProtocol.IsOutlinedFencedWrapper(app, address)
                || NativeOutlinedHelperRecovery.IsOutlinedListGetItem(app, address)
                || NativeOutlinedHelperRecovery.IsOutlinedStaticGetter(app, address)
                || NativeOutlinedHelperRecovery.GetTailForwardingTarget(app, address) != null) return true;
        }
        if (NativeOutlinedHelperRecovery.IsOutlinedStaticGetter(app, address)
            && (register is Register.RCX or Register.RDX or Register.R8 or Register.R9 || isXmm))
            return true;
        if (NativeOutlinedHelperRecovery.GetOutlinedInternalCallEx(app, address) is { } icallEx)
        {
            if (register >= Register.XMM4 && register <= Register.XMM15) return true;
            var slot = register switch
            {
                Register.RCX or Register.XMM0 => 0,
                Register.RDX or Register.XMM1 => 1,
                Register.R8 or Register.XMM2 => 2,
                Register.R9 or Register.XMM3 => 3,
                _ => -1,
            };
            if (slot >= icallEx.ForwardedManagedSlots) return true;
        }
        if ((register is Register.RDX or Register.R8 or Register.R9 || isXmm)
            && (X86ClassInitHelpers.IsMetadataInitializer(app, address)
                || X86ClassInitHelpers.IsClassInitializer(app, address)
                || X86RuntimeMetadataProtocol.IsOutlinedFencedWrapper(app, address)
                || X86RuntimeMetadataProtocol.Get(app) is { } metaProto
                    && (address == metaProto.Initializer || metaProto.InlineThunk != 0 && address == metaProto.InlineThunk)))
            return true;
        if ((register is Register.R8 or Register.R9 || isXmm)
            && X86ClassInitHelpers.IsMetadataInitializer2Arg(app, address)) return true;
        if (register == Register.RDX && (X86ExceptionHelpers.GetMessageFactory(app, address) is { Kind: not X86ExceptionHelpers.MessageFactoryKind.ArgumentParamAndMessage }
            || X86RuntimeMetadataProtocol.IsOutlinedFencedWrapper(app, address))) return true;
        if (NativeOutlinedHelperRecovery.GetLtcgConstantMethodInfoClone(app, address) is { } ltcgClone
            && app.InstructionSet.CallingConventionResolver is Utils.X64CallingConventionResolver ltcgResolver)
        {
            var ltcgName = register.ToString().ToLowerInvariant();
            var ltcgArgs = ltcgResolver.ResolveForManaged(ltcgClone);
            // Exclude trailing MethodInfo* (baked into clone) and check if `register` is a real managed parameter.
            if (!ltcgArgs.Take(Math.Max(0, ltcgArgs.Length - 1)).Any(arg => arg is ISIL.Register r && r.Name == ltcgName))
                return true;
        }
        if (NativeOutlinedHelperRecovery.GetRgctxTailWrapper(app, address) is { } rtw
            && app.InstructionSet.CallingConventionResolver is Utils.X64CallingConventionResolver rtwResolver)
        {
            var rtwName = register.ToString().ToLowerInvariant();
            var rtwArgs = rtwResolver.ResolveForManaged(rtw.Target);
            var managedCount = (rtw.Target.IsStatic ? 0 : 1) + rtw.Target.Parameters.Count;
            if (!rtwArgs.Take(managedCount).Any(arg => arg is ISIL.Register r && r.Name == rtwName)
                && !rtw.ArgMap.Values.Any(src => src.CallerRegName == rtwName))
                return true;
        }
        if (NativeOutlinedHelperRecovery.GetExactLtcgClone(app, address) is { } exactClone
            && app.InstructionSet.CallingConventionResolver is Utils.X64CallingConventionResolver exactResolver)
        {
            var exName = register.ToString().ToLowerInvariant();
            var exArgs = exactResolver.ResolveForManaged(exactClone);
            var managedCount = (exactClone.IsStatic ? 0 : 1) + exactClone.Parameters.Count;
            if (!exArgs.Take(managedCount).Any(arg => arg is ISIL.Register r && r.Name == exName))
                return true;
        }
        if (NativeOutlinedHelperRecovery.GetMathHelper(app, address) is { } mathHelper
            && app.InstructionSet.CallingConventionResolver is Utils.X64CallingConventionResolver mathResolver)
        {
            var mName = register.ToString().ToLowerInvariant();
            var mArgs = mathResolver.ResolveForManaged(mathHelper);
            if (!mArgs.Take(mathHelper.Parameters.Count).Any(arg => arg is ISIL.Register r && r.Name == mName))
                return true;
        }
        if ((register == Register.R9 || isXmm)
            && X86InterfaceInvoker.ForApplication(app)?.Describe(address) is { } ifaceInvoker)
        {
            // Interface invokers read only: rcx (slot, if dynamic), rdx (iface, if dynamic), r8 (receiver),
            // and their declared forwarded argument slots (IncomingR9 / IncomingXmm3).
            if (register == Register.R9
                ? !ifaceInvoker.Arguments.Any(arg => arg.SourceKind == X86InterfaceInvoker.ArgSourceKind.IncomingR9)
                : register == Register.XMM3
                    ? !ifaceInvoker.Arguments.Any(arg => arg.SourceKind == X86InterfaceInvoker.ArgSourceKind.IncomingXmm3)
                    : true)
                return true;
        }
        if (!app.MethodsByAddress.TryGetValue(address, out var methods) || methods is not [{ } method]
            || method.UnderlyingPointer != address || method.Definition == null || method.GenericParameters.Count != 0
            || method.Definition.IsUnmanagedCallersOnly
            || (method.Attributes & (System.Reflection.MethodAttributes.PinvokeImpl | System.Reflection.MethodAttributes.Abstract)) != 0
            || (method.Definition.MethodImplAttributes & (System.Reflection.MethodImplAttributes.CodeTypeMask
                | System.Reflection.MethodImplAttributes.ManagedMask | System.Reflection.MethodImplAttributes.InternalCall)) != 0
            || method.DeclaringType is not { GenericParameters.Count: 0 } || method is ConcreteGenericMethodAnalysisContext
            || method.ReturnType.IsValueType && !method.ReturnType.IsEnumType && NativeScalarValueLayout.Width(method.ReturnType) == null
                && Utils.TypeSizes.UnboxedSize(method.ReturnType, 8) == 0
            || app.InstructionSet.CallingConventionResolver is not Utils.X64CallingConventionResolver resolver) return false;
        var name = register.ToString().ToLowerInvariant();
        return resolver.HiddenReturnBufferRegister(method)?.Name != name
            && resolver.ResolveForManagedAtEntry(method).All(operand => operand is not ISIL.Register formal || formal.Name != name);
    }

    internal static bool ImportedCallDoesNotRead(PE pe, Instruction instruction, Register register = Register.None)
    {
        if (pe.is32Bit || instruction.Mnemonic is not (Mnemonic.Call or Mnemonic.Jmp) || instruction.Op0Kind != OpKind.Memory
            || !instruction.IsIPRelativeMemoryOperand || instruction.MemoryIndex != Register.None
            || instruction.SegmentPrefix is Register.FS or Register.GS || instruction.HasLockPrefix
            || pe.GetImportByAddress(instruction.IPRelativeMemoryAddress) is not { } symbol) return false;
        // These documented zero-argument thread-ID/error APIs have no incoming argument
        // values. Keep the call and continue tracking registers after it: the ABI
        // does not promise that the callee overwrites their previous contents.
        var noArguments = string.Equals(symbol.Module, "KERNEL32.dll", StringComparison.OrdinalIgnoreCase)
                && symbol.Name is "GetCurrentThreadId" or "GetLastError"
            || string.Equals(symbol.Module, "baselib.dll", StringComparison.OrdinalIgnoreCase)
                && symbol.Name == "?Baselib_Thread_GetCurrentThreadId@il2cpp_baselib@@YA_JXZ";
        if (noArguments) return true;
        if (register == Register.R9 && string.Equals(symbol.Module, "KERNEL32.dll", StringComparison.OrdinalIgnoreCase)
            && symbol.Name is "HeapAlloc" or "HeapFree") return true; // HANDLE, DWORD and size/pointer occupy RCX, RDX and R8.
        // SRW synchronization APIs take only the lock address. Their real
        // synchronization/return effects remain; an ignored input is not a clobber.
        if (register is Register.RDX or Register.R8 or Register.R9 && string.Equals(symbol.Module, "KERNEL32.dll", StringComparison.OrdinalIgnoreCase)
            && symbol.Name is "InitializeSRWLock" or "AcquireSRWLockShared" or "AcquireSRWLockExclusive"
                or "ReleaseSRWLockShared" or "ReleaseSRWLockExclusive" or "TryAcquireSRWLockShared" or "TryAcquireSRWLockExclusive") return true;
        if (register is Register.R8 or Register.R9 && string.Equals(symbol.Module, "KERNEL32.dll", StringComparison.OrdinalIgnoreCase)
            && symbol.Name is "InitializeCriticalSection" or "InitializeCriticalSectionAndSpinCount"
                or "EnterCriticalSection" or "LeaveCriticalSection" or "DeleteCriticalSection" or "TryEnterCriticalSection") return true;
        // The native semaphore contracts take one handle and, for release or a
        // timed acquisition, one UInt32. Their effects remain real calls; R8/R9
        // are outside these two integer argument slots.
        return register is Register.R8 or Register.R9
            && string.Equals(symbol.Module, "baselib.dll", StringComparison.OrdinalIgnoreCase)
            && symbol.Name is "?Baselib_SystemSemaphore_Acquire@il2cpp_baselib@@YAXUBaselib_SystemSemaphore_Handle@1@@Z"
                or "?Baselib_SystemSemaphore_Release@il2cpp_baselib@@YAXUBaselib_SystemSemaphore_Handle@1@I@Z"
                or "?Baselib_SystemSemaphore_TryAcquire@il2cpp_baselib@@YA_NUBaselib_SystemSemaphore_Handle@1@@Z"
                or "?Baselib_SystemSemaphore_TryTimedAcquire@il2cpp_baselib@@YA_NUBaselib_SystemSemaphore_Handle@1@I@Z";
    }

    internal bool DoesNotRead(ulong address, Register register)
    {
        register = NormalizeRegister(register);
        if (register is not (Register.RCX or Register.RDX or Register.R8 or Register.R9) && !IsXmm(register)) return false;
        if (semanticCallDoesNotRead?.Invoke(address, register) == true) return true;
        lock (gate)
        {
            if (closedNonUses.Contains((address, register))) return true;
            var remaining = maximumInstructions;
            var result = Prove(address, register, new HashSet<(ulong, Register)>(), 0, ref remaining);
            if (result is Result.Proven or Result.Independent) return true;
            // Recursion can prevent the return/clobber summary from settling.
            // Prove non-use separately over a closed graph, assuming callees
            // preserve the input unless an existing independent proof says otherwise.
            if (result != Result.Limit || !ClosedNonUse(address, register)) return false;
            closedNonUses.Add((address, register));
            return true;
        }
    }

    private readonly Dictionary<(ulong, Register), (bool Ok, bool Overwrites)> bodyInputCache = [];

    // Like DoesNotRead, but allows RET without reading XMM0 (because the caller
    // continues tracking XMM0 after the call). Also reports whether every path
    // unconditionally overwrote all bits of `register`.
    internal bool DoesNotReadBodyInput(ulong address, Register register, out bool overwritesAll)
    {
        overwritesAll = false;
        register = NormalizeRegister(register);
        if (register != Register.XMM0)
        {
            var ok = DoesNotRead(address, register);
            if (ok)
            {
                lock (gate)
                    overwritesAll = results.TryGetValue((address, register), out var r) && r == Result.Independent;
            }
            return ok;
        }
        lock (gate)
        {
            if (bodyInputCache.TryGetValue((address, register), out var cached))
            {
                overwritesAll = cached.Overwrites;
                return cached.Ok;
            }
            if (semanticCallDoesNotRead?.Invoke(address, register) == true)
            {
                bodyInputCache[(address, register)] = (true, false);
                return true;
            }
            var pending = new Stack<(ulong Address, ulong Owner)>();
            pending.Push((address, address));
            var seen = new HashSet<(ulong, ulong)>();
            var remaining = Math.Min(maximumInstructions, 256);
            var preservedOnAnyReturn = false;
            while (pending.Count > 0)
            {
                var (current, owner) = pending.Pop();
                if (!seen.Add((current, owner))) continue;
                if (remaining-- <= 0) { bodyInputCache[(address, register)] = (false, false); return false; }
                if (!instructions.TryGetValue(current, out var decoded)) instructions[current] = decoded = read(current);
                if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != current || instruction.NextIP <= current)
                { bodyInputCache[(address, register)] = (false, false); return false; }
                if (instruction.Mnemonic is Mnemonic.Fxsave or Mnemonic.Fxsave64 or Mnemonic.Xsave or Mnemonic.Xsave64
                    or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64 or Mnemonic.Xsavec or Mnemonic.Xsavec64 or Mnemonic.Xsaves or Mnemonic.Xsaves64)
                { bodyInputCache[(address, register)] = (false, false); return false; }
                if (IsVectorZero(instruction, register)) continue;
                var fullWrite = false;
                foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                {
                    if (used.Register.GetFullRegister() != register) continue;
                    if (used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    { bodyInputCache[(address, register)] = (false, false); return false; }
                    if (used.Access == OpAccess.Write && instruction.Op0Kind == OpKind.Register
                        && instruction.Op0Register.GetFullRegister() == register
                        && used.Register.GetSize() >= 16 && instruction.Op0Register.GetSize() >= 16)
                        fullWrite = true;
                }
                if (fullWrite) continue;
                switch (instruction.FlowControl)
                {
                    case FlowControl.Return:
                        preservedOnAnyReturn = true;
                        break;
                    case FlowControl.Next:
                        pending.Push((instruction.NextIP, owner));
                        break;
                    case FlowControl.UnconditionalBranch:
                        if (instruction.Op0Kind != OpKind.NearBranch64) { bodyInputCache[(address, register)] = (false, false); return false; }
                        pending.Push((instruction.NearBranchTarget, Entry(owner, instruction.NearBranchTarget)));
                        break;
                    case FlowControl.ConditionalBranch:
                        if (instruction.Op0Kind != OpKind.NearBranch64) { bodyInputCache[(address, register)] = (false, false); return false; }
                        pending.Push((instruction.NearBranchTarget, Entry(owner, instruction.NearBranchTarget)));
                        pending.Push((instruction.NextIP, owner));
                        break;
                    case FlowControl.Call:
                        if (instruction.Op0Kind != OpKind.NearBranch64) { bodyInputCache[(address, register)] = (false, false); return false; }
                        if (semanticCallDoesNotRead?.Invoke(instruction.NearBranchTarget, register) != true)
                        { bodyInputCache[(address, register)] = (false, false); return false; }
                        if (nonReturning?.Invoke(instruction.NearBranchTarget) != true) pending.Push((instruction.NextIP, owner));
                        break;
                    default:
                        bodyInputCache[(address, register)] = (false, false);
                        return false;
                }
            }
            overwritesAll = !preservedOnAnyReturn;
            bodyInputCache[(address, register)] = (true, overwritesAll);
            return true;
        }
    }

    private bool ClosedNonUse(ulong address, Register register)
    {
        var functions = new Queue<ulong>(); functions.Enqueue(address);
        var collected = new HashSet<ulong>();
        var remaining = maximumInstructions;
        while (functions.Count != 0)
        {
            var entry = functions.Dequeue();
            if (!collected.Add(entry) || closedNonUses.Contains((entry, register))) continue;
            var pending = new Stack<(ulong Address, ulong Entry)>(); pending.Push((entry, entry));
            var seen = new HashSet<(ulong, ulong)>();
            while (pending.Count != 0)
            {
                var (current, owner) = pending.Pop();
                if (!seen.Add((current, owner))) continue;
                if (remaining-- <= 0) return false;
                if (!instructions.TryGetValue(current, out var decoded)) instructions[current] = decoded = read(current);
                if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != current || instruction.NextIP <= current) return false;
                if (IsVector(register) && instruction.Mnemonic is Mnemonic.Fxsave or Mnemonic.Fxsave64
                    or Mnemonic.Xsave or Mnemonic.Xsave64 or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64
                    or Mnemonic.Xsavec or Mnemonic.Xsavec64 or Mnemonic.Xsaves or Mnemonic.Xsaves64) return false;
                if (instruction.Mnemonic is Mnemonic.Xor or Mnemonic.Sub && instruction.Op0Kind == OpKind.Register
                    && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register
                    && instruction.Op0Register.GetFullRegister() == register && instruction.Op0Register.GetSize() is 4 or 8
                    || IsVector(register) && IsVectorZero(instruction, register)) continue;
                if (info.GetInfo(instruction).GetUsedRegisters().Any(used => used.Register.GetFullRegister() == register.GetFullRegister()
                    && used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)) return false;
                if (IndependentWrite(instruction, register)) continue;
                switch (instruction.FlowControl)
                {
                    case FlowControl.Return:
                        if (register == Register.XMM0) return false;
                        break;
                    case FlowControl.Call:
                        if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                        var target = instruction.NearBranchTarget;
                        if (results.TryGetValue((target, register), out var known) && known == Result.Independent) break;
                        if (semanticCallDoesNotRead?.Invoke(target, register) != true) functions.Enqueue(target);
                        if (nonReturning?.Invoke(target) != true) pending.Push((instruction.NextIP, owner));
                        break;
                    case FlowControl.IndirectCall:
                        if (importedCallDoesNotRead?.Invoke(instruction, register) != true) return false;
                        pending.Push((instruction.NextIP, owner));
                        break;
                    case FlowControl.IndirectBranch:
                        if (importedCallDoesNotRead?.Invoke(instruction, register) == true) break;
                        if (Targets(owner, current) is not { Count: > 0 } closedTargets) return false;
                        foreach (var destination in closedTargets) pending.Push((destination, owner));
                        break;
                    case FlowControl.ConditionalBranch:
                        if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                        pending.Push((instruction.NearBranchTarget, Entry(owner, instruction.NearBranchTarget)));
                        pending.Push((instruction.NextIP, owner));
                        break;
                    case FlowControl.UnconditionalBranch:
                        if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                        pending.Push((instruction.NearBranchTarget, Entry(owner, instruction.NearBranchTarget)));
                        break;
                    case FlowControl.Next:
                        pending.Push((instruction.NextIP, owner));
                        break;
                    default:
                        return false;
                }
            }
        }
        // No provisional summaries are cached. Every dependency, including
        // recursive back edges, has been checked before this graph succeeds.
        return true;
    }

    private Result Prove(ulong address, Register register, HashSet<(ulong, Register)> active, int depth, ref int remaining)
    {
        var key = (address, register);
        if (results.TryGetValue(key, out var cached)) return cached;
        if (depth >= 16 || !active.Add(key)) return Result.Limit;
        var result = Walk(address, register, active, depth, ref remaining);
        if (result == Result.Proven)
        {
            if (IndependentReturns(address, register, active, depth, ref remaining)) result = Result.Independent;
        }
        active.Remove(key);
        // A weak non-use result can have encountered an incomplete return
        // summary in a nested query. Allow a later fresh budget to strengthen it.
        if (result is Result.Independent or Result.Unknown) results[key] = result;
        return result;
    }

    private Result Walk(ulong address, Register register, HashSet<(ulong, Register)> active, int depth, ref int remaining)
    {
        var pending = new Stack<(ulong Address, ulong Entry)>();
        var seen = new HashSet<(ulong, ulong)>();
        pending.Push((address, address));
        while (pending.Count != 0)
        {
            var (current, owner) = pending.Pop();
            if (!seen.Add((current, owner))) continue;
            if (remaining-- <= 0) return Result.Limit;
            if (!instructions.TryGetValue(current, out var decoded)) instructions[current] = decoded = read(current);
            if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != current
                || instruction.NextIP <= current) return Result.Unknown;

            // State-save instructions can observe XMM values without listing
            // those implicit reads in Iced's used-register information.
            if (IsVector(register) && instruction.Mnemonic is Mnemonic.Fxsave or Mnemonic.Fxsave64
                or Mnemonic.Xsave or Mnemonic.Xsave64 or Mnemonic.Xsaveopt or Mnemonic.Xsaveopt64
                or Mnemonic.Xsavec or Mnemonic.Xsavec64 or Mnemonic.Xsaves or Mnemonic.Xsaves64)
                return Result.Unknown;

            // XOR/SUB of a full register with itself has no dependency on its
            // old bits, including the zero extension of a dword destination.
            if (instruction.Mnemonic is Mnemonic.Xor or Mnemonic.Sub && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register
                && instruction.Op0Register.GetFullRegister() == register && instruction.Op0Register.GetSize() is 4 or 8)
                continue;

            // A vector zero idiom defines the complete incoming XMM value.
            // Scalar register moves and upper-lane writes still read/preserve
            // old bits and must not be treated as independent definitions.
            if (IsVector(register) && IsVectorZero(instruction, register)) continue;

            var fullWrite = false;
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
            {
                if (used.Register.GetFullRegister() != register.GetFullRegister()) continue;
                if (used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    return Result.Unknown;
                if (used.Access == OpAccess.Write && instruction.Op0Kind == OpKind.Register
                    && instruction.Op0Register.GetFullRegister() == register.GetFullRegister()
                    && (IsVector(register) ? used.Register.GetSize() >= 16 && instruction.Op0Register.GetSize() >= 16
                        : instruction.Op0Register.GetSize() is 4 or 8))
                    fullWrite = true;
            }
            if (fullWrite) continue;

            switch (instruction.FlowControl)
            {
                case FlowControl.Return:
                    // Windows also returns floating-point values in XMM0.
                    // RET can therefore expose its incoming bits even without
                    // an explicit native register read in the method body.
                    if (register == Register.XMM0) return Result.Unknown;
                    break;
                case FlowControl.IndirectBranch:
                    if (importedCallDoesNotRead?.Invoke(instruction, register) == true) break;
                    if (Targets(owner, current) is not { Count: > 0 } targets) return Result.Unknown;
                    foreach (var destination in targets) pending.Push((destination, owner));
                    break;
                case FlowControl.IndirectCall:
                    if (importedCallDoesNotRead?.Invoke(instruction, register) != true) return Result.Unknown;
                    pending.Push((instruction.NextIP, owner));
                    break;
                case FlowControl.Call:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    if (semanticCallDoesNotRead?.Invoke(instruction.NearBranchTarget, register) == true)
                    {
                        if (nonReturning?.Invoke(instruction.NearBranchTarget) != true) pending.Push((instruction.NextIP, owner));
                        break;
                    }
                    var called = Prove(instruction.NearBranchTarget, register, active, depth + 1, ref remaining);
                    if (called is Result.Unknown or Result.Limit) return called;
                    // Every path eliminated the incoming dependency before a
                    // normal return, so later caller reads see a new value.
                    // A mere non-use result can still preserve the old value.
                    if (called == Result.Independent) break;
                    if (nonReturning?.Invoke(instruction.NearBranchTarget) == true) break;
                    // The callee may preserve this register. Its non-use does
                    // not prove a clobber, so keep tracking it after return.
                    pending.Push((instruction.NextIP, owner));
                    break;
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    pending.Push((instruction.NearBranchTarget, Entry(owner, instruction.NearBranchTarget)));
                    pending.Push((instruction.NextIP, owner));
                    break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    pending.Push((instruction.NearBranchTarget, Entry(owner, instruction.NearBranchTarget)));
                    break;
                case FlowControl.Next:
                    pending.Push((instruction.NextIP, owner));
                    break;
                default:
                    return Result.Unknown;
            }
        }
        return Result.Proven;
    }

    private bool IndependentReturns(ulong address, Register register, HashSet<(ulong, Register)> active, int depth, ref int remaining)
    {
        var pending = new Stack<(ulong Address, bool Written, ulong Entry)>();
        var seen = new HashSet<(ulong, bool, ulong)>();
        var returned = false;
        pending.Push((address, false, address));
        while (pending.Count != 0)
        {
            var (current, written, owner) = pending.Pop();
            if (!seen.Add((current, written, owner))) continue;
            if (remaining-- <= 0) return false;
            if (!instructions.TryGetValue(current, out var decoded)) instructions[current] = decoded = read(current);
            if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != current || instruction.NextIP <= current) return false;
            written |= IndependentWrite(instruction, register);
            switch (instruction.FlowControl)
            {
                case FlowControl.Return:
                    if (!written) return false;
                    returned = true;
                    break;
                case FlowControl.Call:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    if (nonReturning?.Invoke(instruction.NearBranchTarget) == true) break;
                    if (!written)
                    {
                        if (semanticCallDoesNotRead?.Invoke(instruction.NearBranchTarget, register) != true)
                        {
                            var called = Prove(instruction.NearBranchTarget, register, active, depth + 1, ref remaining);
                            if (called is Result.Unknown or Result.Limit) return false;
                            written = called == Result.Independent;
                        }
                    }
                    pending.Push((instruction.NextIP, written, owner));
                    break;
                case FlowControl.IndirectCall:
                    if (!written && importedCallDoesNotRead?.Invoke(instruction, register) != true) return false;
                    pending.Push((instruction.NextIP, written, owner));
                    break;
                case FlowControl.IndirectBranch:
                    if (importedCallDoesNotRead?.Invoke(instruction, register) == true)
                    { if (!written) return false; returned = true; break; }
                    if (Targets(owner, current) is not { Count: > 0 } targets) return false;
                    foreach (var destination in targets) pending.Push((destination, written, owner));
                    break;
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    pending.Push((instruction.NearBranchTarget, written, Entry(owner, instruction.NearBranchTarget)));
                    pending.Push((instruction.NextIP, written, owner));
                    break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    pending.Push((instruction.NearBranchTarget, written, Entry(owner, instruction.NearBranchTarget)));
                    break;
                case FlowControl.Next:
                    pending.Push((instruction.NextIP, written, owner));
                    break;
                default:
                    return false;
            }
        }
        return returned;
    }

    private bool IndependentWrite(Instruction instruction, Register register)
    {
        if (instruction.Mnemonic is Mnemonic.Xor or Mnemonic.Sub && instruction.Op0Kind == OpKind.Register
            && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register
            && instruction.Op0Register.GetFullRegister() == register && instruction.Op0Register.GetSize() is 4 or 8) return true;
        if (IsVector(register) && IsVectorZero(instruction, register)) return true;
        return info.GetInfo(instruction).GetUsedRegisters().Any(used => used.Access == OpAccess.Write
            && used.Register.GetFullRegister() == register.GetFullRegister() && instruction.Op0Kind == OpKind.Register
            && instruction.Op0Register.GetFullRegister() == register.GetFullRegister()
            && (IsVector(register) ? used.Register.GetSize() >= 16 && instruction.Op0Register.GetSize() >= 16
                : instruction.Op0Register.GetSize() is 4 or 8));
    }

    private IReadOnlyList<ulong>? Targets(ulong entry, ulong address)
        => functionBranchTargets?.Invoke(entry, address) ?? indirectBranchTargets?.Invoke(address);

    private ulong Entry(ulong entry, ulong destination) => branchFunctionEntry?.Invoke(entry, destination) ?? entry;

    private static bool IsVector(Register register) => register is Register.XMM0 or Register.XMM1 or Register.XMM2 or Register.XMM3;

    private static bool IsVectorZero(Instruction instruction, Register register)
    {
        if (instruction.Op0Kind != OpKind.Register || instruction.Op0Register.GetSize() < 16
            || instruction.Op0Register.GetFullRegister() != register.GetFullRegister()) return false;
        return instruction.Mnemonic switch
        {
            Mnemonic.Pxor or Mnemonic.Xorps or Mnemonic.Xorpd => instruction.OpCount == 2
                && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register,
            Mnemonic.Vpxor or Mnemonic.Vxorps or Mnemonic.Vxorpd => instruction.OpCount == 3
                && instruction.Op1Kind == OpKind.Register && instruction.Op2Kind == OpKind.Register
                && instruction.Op1Register == instruction.Op2Register,
            _ => false,
        };
    }

    private enum Result { Proven, Independent, Unknown, Limit }
}
