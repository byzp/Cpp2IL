using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// A guessed argument can disappear only when its original register is never
// read, on any path or in any direct callee, before a full independent write.
internal sealed class X86RegisterInputs(Func<ulong, Instruction?> read, int maximumInstructions = 1024,
    Func<ulong, bool>? nonReturning = null)
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, X86RegisterInputs> Cache = new();
    private readonly Dictionary<ulong, Instruction?> instructions = [];
    private readonly Dictionary<(ulong, Register), bool> results = [];
    private readonly InstructionInfoFactory info = new();
    private readonly object gate = new();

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
            var trusted = new HashSet<ulong>(new[] { keys.il2cpp_vm_exception_raise, keys.il2cpp_raise_exception }.Where(address => address != 0));
            bool DoesNotReturn(ulong address)
            {
                if (context.NonReturningFunctionsByAddress.TryGetValue(address, out var cached)) return cached;
                var proven = X86NonReturningCalls.Prove(address, trusted, Body);
                context.NonReturningFunctionsByAddress.TryAdd(address, proven);
                return proven;
            }
            return new X86RegisterInputs(Read, nonReturning: DoesNotReturn);
        });
    }

    internal bool DoesNotRead(ulong address, Register register)
    {
        if (register is not (Register.RCX or Register.RDX or Register.R8 or Register.R9)) return false;
        lock (gate)
        {
            var remaining = maximumInstructions;
            return Prove(address, register, new HashSet<(ulong, Register)>(), 0, ref remaining) == Result.Proven;
        }
    }

    private Result Prove(ulong address, Register register, HashSet<(ulong, Register)> active, int depth, ref int remaining)
    {
        var key = (address, register);
        if (results.TryGetValue(key, out var cached)) return cached ? Result.Proven : Result.Unknown;
        if (depth >= 16 || !active.Add(key)) return Result.Limit;
        var result = Walk(address, register, active, depth, ref remaining);
        active.Remove(key);
        if (result != Result.Limit) results[key] = result == Result.Proven;
        return result;
    }

    private Result Walk(ulong address, Register register, HashSet<(ulong, Register)> active, int depth, ref int remaining)
    {
        var pending = new Stack<ulong>();
        var seen = new HashSet<ulong>();
        pending.Push(address);
        while (pending.Count != 0)
        {
            var current = pending.Pop();
            if (!seen.Add(current)) continue;
            if (remaining-- <= 0) return Result.Limit;
            if (!instructions.TryGetValue(current, out var decoded)) instructions[current] = decoded = read(current);
            if (decoded is not { } instruction || instruction.IsInvalid || instruction.IP != current
                || instruction.NextIP <= current) return Result.Unknown;

            // XOR/SUB of a full register with itself has no dependency on its
            // old bits, including the zero extension of a dword destination.
            if (instruction.Mnemonic is Mnemonic.Xor or Mnemonic.Sub && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register
                && instruction.Op0Register.GetFullRegister() == register && instruction.Op0Register.GetSize() is 4 or 8)
                continue;

            var fullWrite = false;
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
            {
                if (used.Register.GetFullRegister() != register) continue;
                if (used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    return Result.Unknown;
                if (used.Access == OpAccess.Write && instruction.Op0Kind == OpKind.Register
                    && instruction.Op0Register.GetFullRegister() == register && instruction.Op0Register.GetSize() is 4 or 8)
                    fullWrite = true;
            }
            if (fullWrite) continue;

            switch (instruction.FlowControl)
            {
                case FlowControl.Return:
                    break;
                case FlowControl.Call:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    var called = Prove(instruction.NearBranchTarget, register, active, depth + 1, ref remaining);
                    if (called != Result.Proven) return called;
                    if (nonReturning?.Invoke(instruction.NearBranchTarget) == true) break;
                    // The callee may preserve this register. Its non-use does
                    // not prove a clobber, so keep tracking it after return.
                    pending.Push(instruction.NextIP);
                    break;
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    pending.Push(instruction.NearBranchTarget);
                    pending.Push(instruction.NextIP);
                    break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return Result.Unknown;
                    pending.Push(instruction.NearBranchTarget);
                    break;
                case FlowControl.Next:
                    pending.Push(instruction.NextIP);
                    break;
                default:
                    return Result.Unknown;
            }
        }
        return Result.Proven;
    }

    private enum Result { Proven, Unknown, Limit }
}
