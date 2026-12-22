using System;
using System.Collections.Concurrent;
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
        foreach (var call in cfg.Instructions.ToArray())
        {
            if (!call.IsCall || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
                || call.Operands[0] is not Immediate target
                || method.AppContext.MethodsByAddress.ContainsKey(target.UnsignedValue)
                || call.NativeArgumentRegisters is not { Count: > 0 } registers || registers[0] != "rcx") continue;
            var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
            if (call.Operands.Count <= first || call.Operands[first] is not LocalVariable argument
                || !CompareExchangeRecovery.IsManagedReference(argument.Type)) continue;
            // The helper has no defined native return value. Never replace a
            // caller that observes that register with an invented managed one.
            if (call.OpCode == OpCode.Call && (call.Destination is not LocalVariable result
                || cfg.Instructions.Any(instruction => !ReferenceEquals(instruction, call)
                    && DeadCodeEliminator.UsedLocals(instruction).Contains(result)))) continue;
            if (constructorFor(target.UnsignedValue) is not { } constructor
                || !ReferenceEquals(ThrowHelperRecovery.FindDefaultConstructor(constructor.DeclaringType!), constructor)) continue;
            call.OpCode = OpCode.NullCheck;
            call.SetOperands(argument, constructor);
            call.NativeArgumentRegisters = null;
            changed = true;
        }
        if (changed)
            foreach (var block in cfg.Blocks) block.CalculateBlockType();
    }
}
