using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Preserve the selected MethodInfo on each incoming edge. Copying the common
// read/call prefix onto those edges keeps every read and call after the original
// selection, and exposes one exact target to the existing argument binder.
internal static class NativeMethodInfoBranchRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet || method.AppContext.MetadataVersion is < 29 or > 31.1f
            || !graph.Blocks.Any(block => block.Predecessors.Count > 1 && block.Instructions.Any(instruction => instruction.OpCode == OpCode.IndirectCall)))
            return false;
        var changed = false;
        foreach (var block in graph.Blocks.ToArray()) changed |= Split(method, block);
        return changed;
    }

    internal static bool Split(MethodAnalysisContext method, Block block)
    {
        var graph = method.ControlFlowGraph!;
        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        var calls = block.Instructions.Where(instruction => instruction.OpCode == OpCode.IndirectCall).ToArray();
        if (block.Predecessors.Count < 2 || block.Predecessors.Distinct().Count() != block.Predecessors.Count
            || calls.Length != 1 || convention == null) return false;
        var call = calls[0];
        if (call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning || !convention.HasRawArgumentLayout(call, method.AppContext)
            || call.Operands.Count < 3 || call.Operands[0] is not LocalVariable pointer
            || call.Operands[1] is not LocalVariable result || pointer.ParameterIndex != null || pointer.Register.IsStorage
            || result.ParameterIndex != null || result.Register.IsStorage
            || graph.Instructions.Any(instruction => DeadCodeEliminator.UsedLocals(instruction).Contains(result))) return false;
        if (call.Operands.Skip(1).Any(operand => Instruction.EnumerateOperandLocals(operand).Contains(pointer))) return false;
        var index = block.Instructions.IndexOf(call);
        var prefix = block.Instructions.Take(index + 1).ToArray();
        var loads = prefix.Where(instruction => ReferenceEquals(instruction.Destination, pointer)).ToArray();
        if (loads.Length != 1 || loads[0] is not { OpCode: OpCode.Move, Operands: [_,
                MemoryOperand { Base: LocalVariable metadata, Index: null, Scale: 0, Addend: 0 or 8, WidthBits: 64,
                    RequiredAlignment: 0, IsLocalStorage: false, IsFloatingPoint: false, SignExtend: false, ClearUpper32: false,
                    IsWholeValue: false, ValueViewType: null }] }
            || metadata.ParameterIndex != null || metadata.Register.IsStorage) return false;
        var load = loads[0];
        if (prefix.Take(index).Any(instruction => instruction.OpCode != OpCode.Nop && instruction is not
                { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or MemoryOperand] })
            || block.Instructions.Skip(index + 1).Any(instruction => instruction.OpCode is not (OpCode.Nop or OpCode.Jump))
            || block.Instructions.Skip(index + 1).Count(instruction => instruction.OpCode == OpCode.Jump) > 1) return false;
        // No selected metadata or entry address may escape, be observed, or
        // acquire an additional writer outside the exact incoming assignments.
        foreach (var instruction in graph.Instructions)
        {
            if (!ReferenceEquals(instruction, call) && !ReferenceEquals(instruction, load)
                && instruction.Operands.Any(operand => Instruction.EnumerateOperandLocals(operand).Contains(pointer))) return false;
            if (ReferenceEquals(instruction, load) || ReferenceEquals(instruction, call)) continue;
            if (instruction.Operands.Any(operand => Instruction.EnumerateOperandLocals(operand).Contains(metadata))
                && !(block.Predecessors.Any(predecessor => predecessor.Instructions.Contains(instruction))
                    && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, RuntimeMethodInfoAnalysisContext] }
                    && ReferenceEquals(destination, metadata))) return false;
        }
        var plans = new List<(Block Predecessor, RuntimeMethodInfoAnalysisContext Info)>();
        foreach (var predecessor in block.Predecessors)
        {
            if (ReferenceEquals(predecessor, block) || predecessor.Successors.Count != 1 || predecessor.Successors[0] != block
                || predecessor.Instructions.Take(predecessor.Instructions.Count - 1).Any(instruction => instruction.OpCode == OpCode.Jump)
                || predecessor.Instructions.Any(instruction => instruction.OpCode is OpCode.Phi or OpCode.ConditionalJump
                    or OpCode.Return or OpCode.Throw or OpCode.IndirectJump || instruction.IsNonReturning)) return false;
            var assignments = predecessor.Instructions.Where(instruction => ReferenceEquals(instruction.Destination, metadata)).ToArray();
            if (assignments.Length != 1 || assignments[0] is not { OpCode: OpCode.Move,
                    Operands: [_, RuntimeMethodInfoAnalysisContext info] }
                || info.RepresentedMethod is not { IsStatic: false, IsAbstract: false, IsVoid: true,
                    Visibility: MethodAttributes.Public, DeclaringType: { IsValueType: false } owner } target
                || target.GenericParameters.Count != 0 || !MetadataValueProof.IsValidClassTokenInMethod(owner, method)
                || target.IsVirtual && !target.IsFinal && !owner.IsSealed
                || (target.Attributes & MethodAttributes.PinvokeImpl) != 0
                || (target.ImplAttributes & (MethodImplAttributes.Native | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) != 0
                || target.Parameters.Any(parameter => parameter.ParameterType.IsValueType || parameter.ParameterType is ByRefTypeAnalysisContext
                    || !MetadataValueProof.IsValidClassTokenInMethod(parameter.ParameterType, method))
                || !convention.HasCompleteRawArgumentsInCaller(call, target, method)) return false;
            var expected = convention.ResolveForManagedInCaller(target, method);
            if (expected.Any(operand => operand is not Register register || register.Name.StartsWith("xmm"))
                || expected.LastOrDefault() is not Register hidden || call.NativeArgumentRegisters is not { } identities) return false;
            var hiddenIndex = identities.IndexOf(hidden.Name) + 2;
            if (hiddenIndex < 2 || hiddenIndex >= call.Operands.Count || !ReferenceEquals(call.Operands[hiddenIndex], metadata)
                || call.Operands.Skip(2).Count(operand => Instruction.EnumerateOperandLocals(operand).Contains(metadata)) != 1) return false;
            plans.Add((predecessor, info));
        }
        if (plans.Select(plan => plan.Info.RepresentedMethod).Distinct().Count() < 2) return false;
        // All checks above are read-only. Each new block executes the original
        // prefix once, after the selection and before the same continuation.
        // Retain instruction origins and semantic flags, including exception
        // helper identities: this is an edge subdivision, not call hoisting.
        foreach (var (predecessor, info) in plans)
        {
            var edge = graph.SplitEdge(predecessor, block);
            var name = "methodInfoEntry_" + edge.ID;
            while (method.Locals.Any(local => local.Register.Name == name)) name += "_";
            var entry = new LocalVariable(name, new Register(null, name), pointer.Type);
            method.Locals.Add(entry);
            var copies = new List<Instruction>();
            foreach (var instruction in prefix)
            {
                var operands = instruction.Operands.Select(operand => ReferenceEquals(operand, pointer) ? entry
                    : ReferenceEquals(operand, metadata) ? info : operand is MemoryOperand memory && ReferenceEquals(memory.Base, metadata)
                        ? new MemoryOperand(info, memory.Index, memory.Addend, memory.Scale)
                        {
                            WidthBits = memory.WidthBits, RequiredAlignment = memory.RequiredAlignment,
                            IsFloatingPoint = memory.IsFloatingPoint, SignExtend = memory.SignExtend,
                            ClearUpper32 = memory.ClearUpper32, IsLocalStorage = memory.IsLocalStorage,
                            IsWholeValue = memory.IsWholeValue, ValueViewType = memory.ValueViewType,
                        } : operand).ToList();
                copies.Add(new Instruction(instruction.Index, instruction.OpCode, operands)
                {
                    NativeArgumentRegisters = instruction.NativeArgumentRegisters?.ToList(),
                    NativeStackArgumentOffsets = instruction.NativeStackArgumentOffsets?.ToList(),
                    NativeStackArgumentWidths = instruction.NativeStackArgumentWidths?.ToList(),
                    ImplicitDefinition = instruction.ImplicitDefinition,
                    NativeValueProducer = instruction.NativeValueProducer,
                    NativeAllocatorInitializesClass = instruction.NativeAllocatorInitializesClass,
                    ManagedCallTarget = instruction.ManagedCallTarget,
                    IsRuntimeDispatchLookup = instruction.IsRuntimeDispatchLookup,
                    IsVirtualCall = instruction.IsVirtualCall,
                    IsVirtualDelegateMethod = instruction.IsVirtualDelegateMethod,
                    IsNonReturning = instruction.IsNonReturning,
                    HasNativeReturnBuffer = instruction.HasNativeReturnBuffer,
                });
            }
            edge.Instructions.InsertRange(0, copies);
            edge.CalculateBlockType();
        }
        foreach (var instruction in prefix) { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); }
        block.CalculateBlockType();
        return true;
    }
}
