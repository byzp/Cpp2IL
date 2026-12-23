using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recovers an array's actual element class without assuming its static element type.</summary>
internal static class DynamicArrayTypeTestRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        // These layouts put element_class after four pointers and two Il2CppType values.
        if (app.MetadataVersion < 24 || app.MetadataVersion > 31 || app.UnityVersion.Major < 2019 || app.UnityVersion.Major > 2022)
            return false;
        var graph = method.ControlFlowGraph!;
        var calls = graph.Instructions.Where(instruction => instruction is
        {
            OpCode: OpCode.Call,
            Operands: [StringLiteral { Value: nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst) }, _, _, LocalVariable, ..]
        }).ToList();
        if (calls.Count == 0) return false;
        var definitions = graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single());
        var readers = new Dictionary<LocalVariable, HashSet<Instruction>>();
        foreach (var instruction in graph.Instructions)
        foreach (var local in DeadCodeEliminator.UsedLocals(instruction))
        {
            if (!readers.TryGetValue(local, out var uses)) readers[local] = uses = [];
            uses.Add(instruction);
        }
        var pointerBits = app.Binary.PointerSizeBytes * 8;
        var changed = false;
        foreach (var call in calls)
        {
            if (call.OpCode != OpCode.Call || !IsObject(call.Operands[2])) continue;
            var chain = new List<Instruction>();
            var seen = new HashSet<LocalVariable>();
            Instruction? Follow(IOperand operand)
            {
                while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition))
                {
                    chain.Add(definition);
                    if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) operand = source;
                    else return definition;
                }
                return null;
            }
            var elementRead = Follow(call.Operands[3]);
            if (elementRead is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand elementMemory] }
                || elementMemory is not { Base: LocalVariable klass, Index: null, Scale: 0, IsFloatingPoint: false }
                || elementMemory.Addend != 8L * app.Binary.PointerSizeBytes || elementMemory.WidthBits != pointerBits) continue;
            var headerRead = Follow(klass);
            if (headerRead is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand headerMemory] }
                || headerMemory is not { Base: LocalVariable { Type: SzArrayTypeAnalysisContext } array, Index: null, Scale: 0, Addend: 0, IsFloatingPoint: false }
                || headerMemory.WidthBits != pointerBits) continue;
            var allowed = new HashSet<Instruction>(chain) { call };
            // Keep native pointer values if anything outside this exact chain still observes them.
            if (seen.Any(local => readers.TryGetValue(local, out var uses) && uses.Any(use => !allowed.Contains(use)))) continue;
            var block = graph.Blocks.FirstOrDefault(candidate => candidate.Instructions.Contains(call));
            if (block == null || chain.Any(instruction => !block.Instructions.Contains(instruction))) continue;
            var headerIndex = block.Instructions.IndexOf(headerRead);
            var elementIndex = block.Instructions.IndexOf(elementRead);
            var previousIndex = block.Instructions.IndexOf(call);
            var ordered = true;
            foreach (var definition in chain)
            {
                var index = block.Instructions.IndexOf(definition);
                if (index >= previousIndex) { ordered = false; break; }
                previousIndex = index;
            }
            if (!ordered || headerIndex >= elementIndex) continue;
            headerRead.OpCode = OpCode.GetType;
            headerRead.SetOperands(headerRead.Operands[0], array);
            elementRead.OpCode = OpCode.GetElementType;
            elementRead.SetOperands(elementRead.Operands[0], klass);
            foreach (var instruction in chain)
                if (instruction.Destination is LocalVariable reflected) reflected.Type = app.SystemTypes.SystemTypeType;
            var destination = call.Operands[1];
            var value = call.Operands[2];
            var target = call.Operands[3];
            call.OpCode = OpCode.DynamicIsInst;
            call.SetOperands(destination, target, value);
            if (destination is LocalVariable result) result.Type = app.SystemTypes.SystemObjectType;
            changed = true;
        }
        return changed;
    }

    private static bool IsObject(IOperand value) => value is Immediate { Value: 0 } or StringLiteral
        || value is LocalVariable { Type: { } type } && !type.IsValueType
            && type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
                or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or StaticFieldStorageTypeAnalysisContext
                or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext)
            && type.FullName is not ("System.IntPtr" or "System.UIntPtr");
}
