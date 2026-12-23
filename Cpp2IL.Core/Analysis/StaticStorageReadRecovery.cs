using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class StaticStorageReadRecovery
{
    internal static void Run(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Instructions;
        var used = new HashSet<LocalVariable>(instructions.SelectMany(DeadCodeEliminator.UsedLocals));
        foreach (var instruction in ProvenReads(method))
        {
            if (used.Contains((LocalVariable)instruction.Destination!)) continue;
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
        }
        DeadCodeEliminator.Run(method);
    }

    // A proven metadata read is harmless once its storage address has no
    // application use. The GC recovery also proves that all region outputs die.
    internal static HashSet<Instruction> ProvenReads(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Instructions;
        var definitions = MetadataValueProof.Definitions(instructions);
        var reads = new HashSet<Instruction>();
        var offset = method.AppContext.Binary.is32Bit ? 0x5c : 0xb8;
        foreach (var instruction in instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: StaticFieldStorageTypeAnalysisContext storage } result,
                    MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0, IsFloatingPoint: false } memory] }
                || memory.Addend != offset
                || memory.WidthBits != method.AppContext.Binary.PointerSizeBytes * 8
                || MetadataValueProof.ExactType(owner, definitions, method) is not { } exactOwner
                || !NativeMethodInfoDispatchRecovery.SameType(exactOwner, storage.OwnerType)) continue;
            var ownerDef = storage.OwnerType is GenericInstanceTypeAnalysisContext git ? git.GenericType : storage.OwnerType;
            if (!ObjectAllocationRecovery.IsInitializedBefore(method, instruction, storage.OwnerType)
                    && (ownerDef.Attributes & System.Reflection.TypeAttributes.BeforeFieldInit) == 0
                || !ownerDef.Fields.Any(f => f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0)
                || instructions.SelectMany(i => i.Operands).OfType<FieldReference>().Any(f => ReferenceEquals(f.Local, result)
                    && (!f.Field.IsStatic || !NativeMethodInfoDispatchRecovery.SameType(f.Field.DeclaringType, storage.OwnerType)))) continue;
            reads.Add(instruction);
        }
        return reads;
    }
}
