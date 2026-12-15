using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class CompareExchangeRecovery
{
    internal static TypeAnalysisContext? StorageType(IOperand storage, int pointerSize) => storage switch
    {
        FieldReference field => field.Field.FieldType,
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
        MemoryOperand { Base: LocalVariable { Type: ByRefTypeAnalysisContext reference }, Addend: 0, Index: null, Scale: 0 } => reference.ElementType,
        MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext pointer } } => pointer.ElementType.IsValueType ? null : pointer.ElementType,
        MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext array } } memory
            when memory.WidthBits == pointerSize * 8 && memory.Addend >= 4L * pointerSize
                && (memory.Index == null && memory.Scale == 0 && (memory.Addend - 4L * pointerSize) % pointerSize == 0
                    || memory.Index != null && memory.Scale == pointerSize && memory.Addend == 4L * pointerSize)
            => array.ElementType,
        _ => null,
    };

    internal static bool IsManagedReference(TypeAnalysisContext? type) => type is { IsValueType: false }
        && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext or GenericParameterTypeAnalysisContext);

    internal static bool ResolveResultTypes(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Instructions;
        var exchanges = instructions.Where(i => i.OpCode == OpCode.CompareExchange).ToList();
        if (exchanges.Count == 0)
            return false;
        var copies = instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable] })
            .GroupBy(i => (LocalVariable)i.Operands[1]).ToDictionary(g => g.Key, g => g.ToList());
        var definitions = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.Count());
        var changed = false;
        foreach (var instruction in exchanges)
        {
            if (instruction is not { OpCode: OpCode.CompareExchange, Operands: [LocalVariable observed, var storage, _, _, Immediate width] })
                continue;
            var type = StorageType(storage, method.AppContext.Binary.PointerSizeBytes);
            if (width.Value == 64 && IsManagedReference(type))
            {
                var queue = new Queue<LocalVariable>();
                var visited = new HashSet<LocalVariable>();
                queue.Enqueue(observed);
                while (queue.Count > 0)
                {
                    var local = queue.Dequeue();
                    if (!visited.Add(local)) continue;
                    if (!SameType(local.Type, type!))
                    {
                        local.Type = type;
                        changed = true;
                    }
                    if (!copies.TryGetValue(local, out var readers)) continue;
                    foreach (var reader in readers)
                        if (reader.Destination is LocalVariable destination && definitions[destination] == 1
                            && destination.ParameterIndex == null && !destination.IsThis && !destination.IsMethodInfo)
                            queue.Enqueue(destination);
                }
            }
            else if (observed.Type == null && (type is { IsValueType: true }
                || storage is MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext { ElementType.IsValueType: true } } }))
            {
                observed.Type = width.Value == 32 ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type;
                changed = true;
            }
        }
        return changed;
    }

    private static bool SameType(TypeAnalysisContext? left, TypeAnalysisContext right) => ReferenceEquals(left, right)
        || left != null && left.FullName == right.FullName && ReferenceEquals(left.DeclaringAssembly, right.DeclaringAssembly);
}
