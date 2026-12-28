using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Delegate dispatch recovery can leave unused native dispatch loads behind.
// They have no managed representation. Preserve the null fault of each normal
// unused read at its original instruction unless the receiver is proven non-null.
internal static class UnusedDelegateMetadataReads
{
    internal static void Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        if (!graph.Instructions.Any(instruction => instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, FieldReference { Field.Name: "method" or "method_code" or "invoke_impl" }] })) return;
        var read = new HashSet<LocalVariable>();
        foreach (var instruction in graph.Instructions)
            instruction.ForEachReadLocal(read, static (local, values) => values.Add(local));
        var owner = method.AppContext.AssembliesByName["mscorlib"].GetTypeByFullName("System.Delegate");
        foreach (var instruction in graph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, FieldReference field] }
                || read.Contains(destination) || !ReferenceEquals(field.Field.DeclaringType, owner)
                || field.Field.IsStatic || field.Field.Name is not ("method" or "method_code" or "invoke_impl")
                || field.Offset != field.Field.Offset || field.Field.FieldType != method.AppContext.SystemTypes.SystemIntPtrType
                || field.Field.BackingData?.Field.RawFieldType is not { NumMods: 0, Byref: 0, Pinned: 0 }
                || field.Local.Type is not { } type
                || !(type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType.IsDelegate : type.IsDelegate)) continue;
            if (NonNullReceiverProof.Prove(method, instruction, field.Local))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }
            else
            {
                instruction.OpCode = OpCode.NullCheck;
                instruction.SetOperands(field.Local);
            }
        }
    }
}
