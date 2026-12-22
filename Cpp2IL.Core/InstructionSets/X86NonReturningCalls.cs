using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

internal static class X86NonReturningCalls
{
    internal static HashSet<int> Find(MethodAnalysisContext context, IReadOnlyList<Instruction> native)
    {
        var result = new HashSet<int>();
        // A proven throw cannot return through NOP padding or another call
        // either. The target's complete contract, rather than its next byte,
        // decides whether the caller's fall-through exists.
        var candidates = Enumerable.Range(0, native.Count).Where(i => native[i].Mnemonic == Mnemonic.Call
            && native[i].Op0Kind == OpKind.NearBranch64).ToList();
        if (candidates.Count == 0) return result;
        var app = context.AppContext;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var trusted = new HashSet<ulong>(new[] { keys.il2cpp_vm_exception_raise, keys.il2cpp_raise_exception }.Where(a => a != 0));
        foreach (var index in candidates)
        {
            var target = native[index].NearBranchTarget;
            if (!app.NonReturningFunctionsByAddress.TryGetValue(target, out var proven))
            {
                proven = Prove(target, trusted, ReadBody);
                app.NonReturningFunctionsByAddress.TryAdd(target, proven);
            }
            if (!proven && X86NativeNonReturningCalls.ForApplication(app, target))
                app.NonReturningFunctionsByAddress[target] = proven = true;
            if (proven) result.Add(index);
        }
        return result;

        IReadOnlyList<Instruction>? ReadBody(ulong address)
        {
            if (app.Binary is LibCpp2IL.PE.PE { is32Bit: false } pe && !pe.IsExceptionSearchHandlerFree(address)) return null;
            if (!app.Binary.TryMapVirtualAddressToRaw(address, out var offset)) return null;
            var raw = app.Binary.GetRawBinaryContent();
            if (offset < 0 || offset >= raw.Length) return null;
            var bytes = raw.Slice((int)offset, Math.Min(512, raw.Length - (int)offset)).ToArray();
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
            var body = new List<Instruction>();
            while (decoder.IP < address + (ulong)bytes.Length)
            {
                var instruction = decoder.Decode();
                if (app.Binary is LibCpp2IL.PE.PE { is32Bit: false } windows
                    && (!windows.IsExceptionSearchHandlerFree(instruction.IP)
                        || !windows.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _))) return null;
                body.Add(instruction);
                if (instruction.IsInvalid || instruction.FlowControl is FlowControl.Return or FlowControl.Interrupt or FlowControl.Exception) break;
            }
            return body;
        }
    }

    internal static bool Prove(ulong address, ISet<ulong> trusted, Func<ulong, IReadOnlyList<Instruction>?> readBody)
    {
        return Visit(address, 0, new HashSet<ulong>());
        bool Visit(ulong target, int depth, HashSet<ulong> path)
        {
            if (trusted.Contains(target)) return true;
            if (depth >= 4 || !path.Add(target)) return false;
            var body = readBody(target);
            if (body == null) { path.Remove(target); return false; }
            foreach (var instruction in body)
            {
                if (instruction.IsInvalid) break;
                if (instruction.FlowControl == FlowControl.Call && instruction.Op0Kind == OpKind.NearBranch64)
                {
                    if (Visit(instruction.NearBranchTarget, depth + 1, path)) { path.Remove(target); return true; }
                    continue; // an earlier call can return or throw; neither permits bypassing the terminal call
                }
                if (instruction.FlowControl == FlowControl.UnconditionalBranch && instruction.Op0Kind == OpKind.NearBranch64)
                {
                    var proven = Visit(instruction.NearBranchTarget, depth + 1, path); path.Remove(target); return proven;
                }
                if (instruction.FlowControl != FlowControl.Next) break;
            }
            path.Remove(target); return false;
        }
    }
}
