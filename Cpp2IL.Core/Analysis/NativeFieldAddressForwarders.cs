using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using NativeRegister = Iced.Intel.Register;

namespace Cpp2IL.Core.Analysis;

// Inlining a public value-type method can expose references to its internal
// fields. Recover the original call only from its complete native forwarding
// body and the caller's unchanged references to the exact same storage.
internal static class NativeFieldAddressForwarders
{
    private const string CacheKey = "NativeFieldAddressForwarders";

    internal static void Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet) return;
        var calls = graph.Instructions.Where(instruction => instruction is
            { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { IsStatic: true, Parameters.Count: 2 }, _, _, _] }
            or { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext { IsStatic: true, Parameters.Count: 2 }, _, _] }).ToArray();
        if (calls.Length == 0) return;
        var definitions = MetadataValueProof.Definitions(graph.Instructions);
        var homes = graph.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        DominatorInfo? dominators = null;
        var discarded = new HashSet<Instruction>();
        foreach (var call in calls)
        {
            var target = (MethodAnalysisContext)call.Operands[0];
            var argBase = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.IsVirtualCall || call.HasNativeReturnBuffer || call.NativeArgumentRegisters != null
                || call.NativeStackArgumentOffsets != null || target.GenericParameters.Count != 0
                || target.UnderlyingPointer == 0
                || target.Parameters[0].ParameterType is not ByRefTypeAnalysisContext bufferType
                || target.Parameters[1].ParameterType is not ByRefTypeAnalysisContext stateType) continue;
            var copies = new HashSet<Instruction>();
            var (state, stateAt) = Origin(call.Operands[argBase + 1], call, copies);
            if (state is not AddressOf { Target: FieldReference stateField }
                || !PlainField(stateField.Field) || stateField.Offset != stateField.Field.Offset
                || !NativeMethodInfoDispatchRecovery.SameType(stateType.ElementType, stateField.Field.FieldType)) continue;
            var root = Origin(stateField.Local, stateAt, copies).Operand as LocalVariable;
            if (root is not { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: true } owner } }
                || !(root.IsThis || root.ParameterIndex != null) || !ReferenceEquals(owner, stateField.Field.DeclaringType)
                || owner.GenericParameters.Count != 0 || !NativePropertyFieldReads.HasPublicStorageType(owner)
                || graph.Instructions.Any(instruction => ReferenceEquals(instruction.Destination, root)
                    || instruction.Operands.Any(operand => operand is AddressOf { Target: LocalVariable escaped } && ReferenceEquals(escaped, root)))) continue;
            if (root.ParameterIndex is { } parameterIndex && parameterIndex < method.Parameters.Count
                && (method.Parameters[parameterIndex].Attributes & ParameterAttributes.In) != 0) continue;
            var buffers = owner.Fields.Where(field => PlainField(field) && field.Offset == 0
                && NativeMethodInfoDispatchRecovery.SameType(field.FieldType, bufferType.ElementType)).ToArray();
            if (buffers.Length != 1) continue;
            var (buffer, bufferAt) = Origin(call.Operands[argBase], call, copies);
            if (!ReferenceEquals(buffer, root)
                && !(buffer is AddressOf { Target: FieldReference bufferField } && ReferenceEquals(bufferField.Field, buffers[0])
                    && bufferField.Offset == 0 && ReferenceEquals(Origin(bufferField.Local, bufferAt, copies).Operand, root))) continue;
            var cache = owner.GetExtraData<Dictionary<(MethodAnalysisContext, FieldAnalysisContext), MethodAnalysisContext?>>(CacheKey);
            if (cache == null) owner.PutExtraData(CacheKey, cache = new());
            if (!cache.TryGetValue((target, stateField.Field), out var forwarder))
            {
                var candidates = owner.Methods.Where(candidate => Prove(candidate, target, stateField.Field)).ToArray();
                cache[(target, stateField.Field)] = forwarder = candidates.Length == 1 ? candidates[0] : null;
            }
            if (forwarder == null) continue;
            call.SetOperands(call.OpCode == OpCode.Call ? [forwarder, call.Operands[1], root] : [forwarder, root]);
            discarded.UnionWith(copies);
        }
        // Remove only the now-unused copy/address chain. Original instructions
        // remain valid branch targets, and observed references retain their uses.
        while (discarded.Count > 0)
        {
            var read = new HashSet<LocalVariable>();
            foreach (var instruction in graph.Instructions)
                instruction.ForEachReadLocal(read, static (local, values) => values.Add(local));
            var removed = false;
            foreach (var instruction in discarded.ToArray())
                if (instruction.Destination is LocalVariable local && !read.Contains(local))
                {
                    instruction.OpCode = OpCode.Nop; instruction.SetOperands(); discarded.Remove(instruction); removed = true;
                }
            if (!removed) break;
        }

        (IOperand Operand, Instruction At) Origin(IOperand operand, Instruction consumer, HashSet<Instruction> copies)
        {
            var visited = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] }
                && source is LocalVariable or AddressOf && Dominates(definition, consumer))
            {
                copies.Add(definition); operand = source; consumer = definition;
            }
            return (operand, consumer);
        }

        bool Dominates(Instruction producer, Instruction consumer) => homes[producer] == homes[consumer]
            ? homes[producer].Instructions.IndexOf(producer) < homes[consumer].Instructions.IndexOf(consumer)
            : (dominators ??= new DominatorInfo(graph)).Dominates(homes[producer], homes[consumer]);
    }

    private static bool PlainField(FieldAnalysisContext field) => !field.IsStatic
        && (field.BackingData == null || field.BackingData.Field.RawFieldType is { NumMods: 0, Byref: 0, Pinned: 0 })
        && field.GetExtraData<FieldDefinition>("AsmResolverField")?.Signature?.FieldType is not CustomModifierTypeSignature;

    private static bool Prove(MethodAnalysisContext wrapper, MethodAnalysisContext target, FieldAnalysisContext state)
    {
        if (wrapper.Visibility != MethodAttributes.Public || wrapper.IsStatic || wrapper.IsVirtual || wrapper.IsAbstract
            || wrapper.Parameters.Count != 0 || wrapper.GenericParameters.Count != 0 || wrapper.UnderlyingPointer == 0
            || (wrapper.Attributes & MethodAttributes.PinvokeImpl) != 0 || (wrapper.ImplAttributes & MethodImplAttributes.Synchronized) != 0
            || !NativeMethodInfoDispatchRecovery.SameType(wrapper.ReturnType, target.ReturnType)
            || wrapper.AppContext.InstructionSet.CallingConventionResolver is not { } convention
            || convention.ReturnsViaHiddenBuffer(wrapper) || convention.ReturnsViaHiddenBuffer(target)
            || wrapper.AppContext.Binary is not PE pe || !pe.IsExceptionHandlerFree(wrapper.UnderlyingPointer)) return false;
        if (wrapper.RawBytes.Length == 0) wrapper.EnsureRawBytes();
        var bytes = wrapper.RawBytes.ToArray();
        if (bytes.Length < 3) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = wrapper.UnderlyingPointer;
        var address = decoder.Decode(); var metadata = decoder.Decode(); var jump = decoder.Decode();
        var length = checked((int)(decoder.IP - wrapper.UnderlyingPointer));
        if (new[] { address, metadata, jump }.Any(instruction => instruction.IsInvalid || instruction.HasLockPrefix
                || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix || instruction.SegmentPrefix != NativeRegister.None)
            || address.Mnemonic != Mnemonic.Lea || address.OpCount != 2 || address.Op0Kind != OpKind.Register
            || address.Op0Register != NativeRegister.RDX || address.Op1Kind != OpKind.Memory
            || address.MemoryBase != NativeRegister.RCX || address.MemoryIndex != NativeRegister.None
            || state.Offset <= 0 || address.MemoryDisplacement64 != (ulong)state.Offset
            || metadata.Mnemonic != Mnemonic.Xor || metadata.OpCount != 2 || metadata.Op0Kind != OpKind.Register || metadata.Op1Kind != OpKind.Register
            || metadata.Op0Register != NativeRegister.R8D || metadata.Op1Register != NativeRegister.R8D
            || jump.Mnemonic != Mnemonic.Jmp || jump.OpCount != 1 || jump.Op0Kind != OpKind.NearBranch64
            || jump.NearBranchTarget != target.UnderlyingPointer
            || !pe.TryReadReadOnlyExecutableBytes(wrapper.UnderlyingPointer, length, out var immutable)
            || !bytes.Take(length).SequenceEqual(immutable)) return false;
        return true;
    }
}
