using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class NativeNullCheckRecovery
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MethodAnalysisContext?>> Constructors = new();

    internal static void Run(MethodAnalysisContext method) => Run(method, address =>
        Constructors.GetValue(method.AppContext, _ => new()).GetOrAdd(address, target =>
        {
            var throwTarget = X86NullCheckHelpers.GetThrowTarget(method.AppContext, target);
            return throwTarget != 0 && ThrowHelperRecovery.GetDefaultConstruction(method.AppContext, throwTarget)
                is { Throws: true } construction ? construction.Constructor : null;
        }));

    internal static void Run(MethodAnalysisContext method, Func<ulong, MethodAnalysisContext?> constructorFor)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        Dictionary<LocalVariable, HashSet<Instruction>>? readers = null;
        foreach (var call in cfg.Instructions.ToArray())
        {
            if (!call.IsCall || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
                || call.Operands[0] is not Immediate target
                || method.AppContext.MethodsByAddress.ContainsKey(target.UnsignedValue)
                || call.NativeArgumentRegisters is not { Count: > 0 } registers || registers[0] != "rcx") continue;
            var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
            if (call.Operands.Count <= first || call.Operands[first] is not LocalVariable argument
                || !CompareExchangeRecovery.IsManagedReference(argument.Type)) continue;
            if (constructorFor(target.UnsignedValue) is not { } constructor
                || !ReferenceEquals(ThrowHelperRecovery.FindDefaultConstructor(constructor.DeclaringType!), constructor)) continue;
            // The helper has no defined native return value. Never replace a
            // caller that observes that register with an invented managed one.
            if (call.OpCode == OpCode.Call && (call.Destination is not LocalVariable result
                || ReadByOtherInstruction(result, call))) continue;
            if (readers != null)
                foreach (var local in DeadCodeEliminator.UsedLocals(call))
                    if (readers.TryGetValue(local, out var uses)) uses.Remove(call);
            call.OpCode = OpCode.NullCheck;
            call.SetOperands(argument, constructor);
            call.NativeArgumentRegisters = null;
            if (readers != null)
            {
                if (!readers.TryGetValue(argument, out var uses)) readers[argument] = uses = [];
                uses.Add(call);
            }
            changed = true;
        }
        if (changed)
            foreach (var block in cfg.Blocks) block.CalculateBlockType();

        bool ReadByOtherInstruction(LocalVariable local, Instruction producer)
        {
            if (readers == null)
            {
                readers = new();
                foreach (var instruction in cfg.Instructions)
                foreach (var read in DeadCodeEliminator.UsedLocals(instruction))
                {
                    if (!readers.TryGetValue(read, out var uses)) readers[read] = uses = [];
                    uses.Add(instruction);
                }
            }
            return readers.TryGetValue(local, out var found) && found.Any(instruction => !ReferenceEquals(instruction, producer));
        }
    }
}
