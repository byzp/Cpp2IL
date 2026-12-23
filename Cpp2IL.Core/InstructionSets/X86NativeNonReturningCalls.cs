using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Prove every normal path to a documented Windows terminal operation. Earlier
// calls, exception construction and memory effects remain in the original call.
internal sealed class X86NativeNonReturningCalls(Func<ulong, Instruction?> read,
    Func<Instruction, (string Module, string Name)?> imported, ISet<ulong> trusted, int maximumInstructions = 1024,
    Func<ulong, bool>? handlerFree = null, bool cacheFailedQueries = false)
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, X86NativeNonReturningCalls> Cache = new();
    private readonly Dictionary<ulong, Instruction?> instructions = [];
    private readonly HashSet<ulong> proven = [];
    private readonly Dictionary<ulong, int> failedQueries = [];
    private readonly InstructionInfoFactory info = new();
    private readonly object gate = new();
    private readonly record struct Inputs(uint? Flags = null, bool RaxIsCurrentProcess = false, bool RcxIsCurrentProcess = false);

    internal static bool ForApplication(ApplicationAnalysisContext app, ulong address)
    {
        if (address == 0 || app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet) return false;
        return Cache.GetValue(app, context =>
        {
            var keys = context.GetOrCreateKeyFunctionAddresses();
            var raisers = new HashSet<ulong>();
            if (keys.il2cpp_vm_exception_raise != 0) raisers.Add(keys.il2cpp_vm_exception_raise);
            if (keys.il2cpp_raise_exception != 0) raisers.Add(keys.il2cpp_raise_exception);
            Instruction? Read(ulong current)
            {
                if (!pe.TryReadReadOnlyBytes(current, 15, out var bytes)) return null;
                var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = current;
                var instruction = decoder.Decode();
                return instruction.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(current, instruction.Length, out _) ? null : instruction;
            }
            return new X86NativeNonReturningCalls(Read, instruction => ResolveImport(pe, instruction), raisers,
                handlerFree: pe.IsExceptionSearchHandlerFree, cacheFailedQueries: true);
        }).DoesNotReturn(address);
    }

    internal static (string Module, string Name)? ResolveImport(PE pe, Instruction instruction) => !pe.is32Bit
        && instruction.Mnemonic is Mnemonic.Call or Mnemonic.Jmp && instruction.Op0Kind == OpKind.Memory
        && instruction.IsIPRelativeMemoryOperand && instruction.MemoryIndex == Register.None
        && instruction.SegmentPrefix == Register.None && !instruction.HasLockPrefix
        ? pe.GetImportByAddress(instruction.IPRelativeMemoryAddress) : null;

    internal bool DoesNotReturn(ulong address)
    {
        lock (gate)
        {
            // Application code and trusted terminals are immutable. A failed
            // root query has the same budget and inputs on its next attempt,
            // until another query proves an additional terminal callee.
            var generation = proven.Count;
            if (cacheFailedQueries && failedQueries.TryGetValue(address, out var failedGeneration)
                && failedGeneration == generation) return false;
            var remaining = maximumInstructions;
            var result = Visit(address, 0, new HashSet<ulong>(), ref remaining);
            // Keep the generation from before the query: a nested proof can
            // spend the last instruction and leave its caller unproven. That
            // caller needs a fresh budget on its next query.
            if (cacheFailedQueries && !result) failedQueries[address] = generation;
            return result;
        }
    }

    private bool Visit(ulong address, int depth, HashSet<ulong> active, ref int remaining)
    {
        if (trusted.Contains(address) || proven.Contains(address)) return true;
        if (address == 0 || depth >= 8 || handlerFree?.Invoke(address) == false || !active.Add(address)) return false;
        try
        {
            var attempted = new HashSet<ulong>();
            while (remaining > 0)
            {
                var calls = new List<ulong>();
                var states = new Dictionary<(ulong, Inputs), bool>();
                var path = new HashSet<(ulong, Inputs)>();
                if (Walk(address, default, calls, states, path, ref remaining))
                {
                    proven.Add(address);
                    return true;
                }
                // Try callees closest to a failed exit first. This avoids
                // exploring returning constructors/reporters when a later
                // terminal callee already proves the complete caller path.
                var changed = false;
                for (var i = calls.Count - 1; i >= 0; i--)
                    if (attempted.Add(calls[i]) && Visit(calls[i], depth + 1, active, ref remaining))
                    { changed = true; break; }
                if (!changed) return false;
            }
            return false;
        }
        finally { active.Remove(address); }
    }

    private bool Walk(ulong address, Inputs inputs, List<ulong> calls, Dictionary<(ulong, Inputs), bool> states,
        HashSet<(ulong, Inputs)> path, ref int remaining)
    {
        var key = (address, inputs);
        if (states.TryGetValue(key, out var cached)) return cached;
        if (remaining-- <= 0 || !path.Add(key)) return false;
        try
        {
            if (!instructions.TryGetValue(address, out var decoded)) instructions[address] = decoded = read(address);
            if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != address || instruction.NextIP <= address
                || handlerFree?.Invoke(address) == false) return false;
            var terminal = false;
            var next = inputs;
            switch (instruction.FlowControl)
            {
                case FlowControl.Call:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    var target = instruction.NearBranchTarget;
                    terminal = trusted.Contains(target) || proven.Contains(target);
                    if (!terminal) calls.Add(target);
                    next = default; // A returning call has no promised volatile contents.
                    break;
                case FlowControl.IndirectCall:
                case FlowControl.IndirectBranch:
                    var symbol = imported(instruction);
                    var kernel = symbol is { } named && string.Equals(named.Module, "KERNEL32.dll", StringComparison.OrdinalIgnoreCase);
                    // RaiseException flags are a DWORD. Only its documented
                    // exact NONCONTINUABLE value establishes no normal return.
                    terminal = kernel && (symbol!.Value.Name == "RaiseException" && inputs.Flags == 1
                        || symbol.Value.Name == "TerminateProcess" && inputs.RcxIsCurrentProcess);
                    if (instruction.FlowControl == FlowControl.IndirectBranch) return Remember(terminal);
                    next = new Inputs(RaxIsCurrentProcess: kernel && symbol!.Value.Name == "GetCurrentProcess");
                    break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    if (trusted.Contains(instruction.NearBranchTarget) || proven.Contains(instruction.NearBranchTarget)) return Remember(true);
                    // A tail branch keeps the current input facts; the target
                    // can be a local block rather than a function entry.
                    return Remember(Walk(instruction.NearBranchTarget, inputs, calls, states, path, ref remaining));
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    return Remember(Walk(instruction.NextIP, inputs, calls, states, path, ref remaining)
                        && Walk(instruction.NearBranchTarget, inputs, calls, states, path, ref remaining));
                case FlowControl.Interrupt:
                    // Windows x64 __fastfail is int 29h. INT3 and other traps
                    // can continue under a handler/debugger and are not proof.
                    return Remember(instruction.Code == Code.Int_imm8 && instruction.Immediate8 == 0x29);
                case FlowControl.Next:
                    next = Update(instruction, inputs);
                    break;
                default:
                    return Remember(false);
            }
            return Remember(terminal || Walk(instruction.NextIP, next, calls, states, path, ref remaining));
        }
        finally { path.Remove(key); }

        bool Remember(bool value) { states[key] = value; return value; }
    }

    private Inputs Update(Instruction instruction, Inputs inputs)
    {
        var result = inputs;
        foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
        {
            if (used.Access is not (OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)) continue;
            switch (used.Register.GetFullRegister())
            {
                case Register.RDX: result = result with { Flags = null }; break;
                case Register.RAX: result = result with { RaxIsCurrentProcess = false }; break;
                case Register.RCX: result = result with { RcxIsCurrentProcess = false }; break;
            }
        }
        if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register)
        {
            if (instruction.Op0Register is Register.EDX or Register.RDX)
            {
                uint? flags = instruction.Op1Kind switch
                {
                    OpKind.Immediate32 => instruction.Immediate32,
                    OpKind.Immediate32to64 => unchecked((uint)instruction.Immediate32to64),
                    OpKind.Immediate64 => unchecked((uint)instruction.Immediate64),
                    OpKind.Register when instruction.Op1Register is Register.EDX or Register.RDX => inputs.Flags,
                    _ => null,
                };
                result = result with { Flags = flags };
            }
            if (instruction.Op0Register is Register.RCX or Register.RAX && instruction.Op1Kind == OpKind.Register)
            {
                var current = instruction.Op1Register == Register.RAX && inputs.RaxIsCurrentProcess
                    || instruction.Op1Register == Register.RCX && inputs.RcxIsCurrentProcess;
                result = instruction.Op0Register == Register.RCX ? result with { RcxIsCurrentProcess = current }
                    : result with { RaxIsCurrentProcess = current };
            }
        }
        if (instruction.Mnemonic is Mnemonic.Xor or Mnemonic.Sub && instruction.Op0Kind == OpKind.Register
            && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register
            && instruction.Op0Register is Register.EDX or Register.RDX) result = result with { Flags = 0 };
        return result;
    }
}
