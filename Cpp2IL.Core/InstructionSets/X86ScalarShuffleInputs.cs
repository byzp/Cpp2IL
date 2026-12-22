using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Capture the original scalar fields before an intervening call. Register
// shuffles select those captured bits rather than re-reading their owner.
internal static class X86ScalarShuffleInputs
{
    private readonly record struct Lane(int Load, int Index);

    internal static Dictionary<int, List<ISIL.Instruction>> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context, ISet<int> pairs)
    {
        var result = new Dictionary<int, List<ISIL.Instruction>>();
        if (pairs.Count == 0 || context.AppContext.Binary is not PE { is32Bit: false } pe
            || context.ReturnType.IsValueType && TypeSizes.UnboxedSize(context.ReturnType, 8) > 8) return result;
        var objects = new Dictionary<Register, TypeAnalysisContext>();
        var parameters = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        for (var index = 0; index < context.Parameters.Count; index++)
        {
            var position = index + (context.IsStatic ? 0 : 1);
            if (position < parameters.Count && parameters[position] is ISIL.Register parameter
                && !context.Parameters[index].ParameterType.IsValueType)
                foreach (var register in new[] { Register.RCX, Register.RDX, Register.R8, Register.R9 })
                    if (X86Utils.GetRegisterName(register) == parameter.Name) objects[register] = context.Parameters[index].ParameterType;
        }
        var vectors = new Dictionary<Register, Lane[]>();
        var loads = new Dictionary<int, Instruction>(); var invalid = new HashSet<int>(); var needed = new HashSet<int>();
        var dependencies = new List<HashSet<int>>();
        var lastUses = new Dictionary<int, int>();
        var copies = new Dictionary<int, (Register Destination, Lane[] Source)>(); var info = new InstructionInfoFactory();
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            var destination = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetFullRegister() : Register.None;
            Lane[]? produced = null;
            if (instruction.Mnemonic is Mnemonic.Movups or Mnemonic.Movdqu && instruction.Op0Kind == OpKind.Register
                && instruction.Op0Register.GetSize() == 16 && instruction.Op1Kind == OpKind.Memory
                && instruction.MemorySize.GetSize() == 16 && instruction.MemoryIndex == Register.None
                && instruction.MemoryBase != Register.None && instruction.SegmentPrefix is not (Register.FS or Register.GS)
                && objects.TryGetValue(instruction.MemoryBase.GetFullRegister(), out var owner)
                && owner is not GenericInstanceTypeAnalysisContext && owner.GenericParameters.Count == 0
                && owner.Definition is { } definition && instruction.MemoryDisplacement64 <= int.MaxValue
                && instruction.MemoryDisplacement64 + 16 <= definition.RawSizes.instance_size
                && (context.UnderlyingPointer == 0 || pe.IsExceptionHandlerFree(instruction.IP)
                    && pe.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _))
                && Enumerable.Range(0, 4).All(lane => ScalarField(owner, (long)instruction.MemoryDisplacement64 + lane * 4, 0)))
            {
                loads[index] = instruction;
                produced = Enumerable.Range(0, 4).Select(lane => new Lane(index, lane)).ToArray();
            }
            else if (instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register.GetSize() == 16 && vectors.TryGetValue(instruction.Op1Register.GetFullRegister(), out var copied))
                produced = copied;
            else if (instruction.Mnemonic == Mnemonic.Shufps && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind == OpKind.Register && vectors.TryGetValue(destination, out var first)
                && vectors.TryGetValue(instruction.Op1Register.GetFullRegister(), out var second))
                produced = [first[instruction.Immediate8 & 3], first[(instruction.Immediate8 >> 2) & 3],
                    second[(instruction.Immediate8 >> 4) & 3], second[(instruction.Immediate8 >> 6) & 3]];
            var read = new HashSet<int>();
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                if (used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite
                    && vectors.TryGetValue(used.Register.GetFullRegister(), out var source)) read.UnionWith(source.Select(lane => lane.Load));
            if (read.Count != 0)
            {
                dependencies.Add(read);
                foreach (var load in read) lastUses[load] = index;
                if (pairs.Contains(index)) needed.UnionWith(read);
                else if (produced == null) invalid.UnionWith(read);
            }
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // A known managed call cannot observe non-argument vector
                // registers; the Win64 ABI retains XMM6 through XMM15.
                if (instruction.FlowControl != FlowControl.Call
                    || !context.AppContext.MethodsByAddress.TryGetValue(instruction.NearBranchTarget, out var targets) || targets.Count != 1)
                    invalid.UnionWith(vectors.Values.SelectMany(lanes => lanes).Select(lane => lane.Load));
                else
                    foreach (var operand in context.AppContext.InstructionSet.GetParameterOperandsFromMethod(targets[0]))
                        if (operand is ISIL.Register argument)
                            foreach (var pair in vectors)
                                if (VectorName(pair.Key) == argument.Name) invalid.UnionWith(pair.Value.Select(lane => lane.Load));
                foreach (var register in new[] { Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3, Register.XMM4, Register.XMM5 }) vectors.Remove(register.GetFullRegister());
                foreach (var register in new[] { Register.RAX, Register.RCX, Register.RDX, Register.R8, Register.R9, Register.R10, Register.R11 }) objects.Remove(register);
            }
            else if (instruction.FlowControl is not (FlowControl.Next or FlowControl.Return))
                invalid.UnionWith(vectors.Values.SelectMany(lanes => lanes).Select(lane => lane.Load));
            var objectCopy = instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register
                && instruction.Op0Register.IsGPR64() && instruction.Op1Kind == OpKind.Register
                && objects.TryGetValue(instruction.Op1Register.GetFullRegister(), out var copiedOwner) ? copiedOwner : null;
            foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
                if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                { vectors.Remove(used.Register.GetFullRegister()); objects.Remove(used.Register.GetFullRegister()); }
            if (produced != null)
            {
                vectors[destination] = produced;
                if (!loads.ContainsKey(index)) copies[index] = (instruction.Op0Register, produced);
            }
            if (objectCopy != null) objects[destination] = objectCopy;
        }
        // No edge may enter after a capture and manufacture an initialized
        // snapshot local on a path where the native load never happened.
        foreach (var load in loads.Keys)
        {
            if (!lastUses.TryGetValue(load, out var last)) continue;
            for (var index = 0; index < body.Count; index++)
            {
                var instruction = body[index];
                if (index < load && instruction.FlowControl is FlowControl.IndirectBranch or FlowControl.IndirectCall)
                    invalid.Add(load);
                if (instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch or FlowControl.Call
                    && instruction.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                    && instruction.NearBranchTarget > body[load].IP && instruction.NearBranchTarget <= body[last].IP) invalid.Add(load);
            }
        }
        for (var iteration = 0; iteration <= dependencies.Count; iteration++)
        {
            var count = invalid.Count;
            foreach (var dependency in dependencies) if (dependency.Overlaps(invalid)) invalid.UnionWith(dependency);
            if (count == invalid.Count) break;
        }
        needed.ExceptWith(invalid);
        foreach (var load in needed)
        {
            var instruction = loads[load]; var output = new List<ISIL.Instruction>();
            for (var lane = 0; lane < 4; lane++)
                output.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move, Snapshot(new Lane(load, lane)),
                    new ISIL.MemoryOperand(new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase)),
                        addend: (long)instruction.MemoryDisplacement64 + lane * 4) { WidthBits = 32, IsFloatingPoint = true }));
            output.Add(new ISIL.Instruction(-1, ISIL.OpCode.Move,
                new ISIL.Register(null, X86Utils.GetRegisterName(instruction.Op0Register)), Snapshot(new Lane(load, 0))));
            result[load] = output;
        }
        foreach (var copy in copies)
            if (copy.Value.Source.All(lane => needed.Contains(lane.Load)))
                result[copy.Key] = [new ISIL.Instruction(-1, ISIL.OpCode.Move,
                    new ISIL.Register(null, X86Utils.GetRegisterName(copy.Value.Destination)), Snapshot(copy.Value.Source[0]))];
        return result;

        static ISIL.Register Snapshot(Lane lane) => new(null, "TEMP_SHUFFLE_" + lane.Load + "_" + lane.Index);
    }

    private static bool ScalarField(TypeAnalysisContext type, long offset, int depth)
    {
        if (depth > 16 || type is GenericInstanceTypeAnalysisContext || type.GenericParameters.Count != 0) return false;
        if (NativeScalarValueLayout.Width(type) is { } width) return width == 4 && offset == 0;
        var matches = new List<FieldAnalysisContext>();
        for (var owner = type; owner != null; owner = owner.BaseType)
            matches.AddRange(owner.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0
                && field.Offset >= 0 && field.Offset <= offset && field.FieldType.IsValueType
                && TypeSizes.UnboxedSize(field.FieldType, type.AppContext.Binary.PointerSizeBytes) is > 0 and <= 4096
                && offset - field.Offset < TypeSizes.UnboxedSize(field.FieldType, type.AppContext.Binary.PointerSizeBytes)));
        return matches.Count == 1 && ScalarField(matches[0].FieldType, offset - matches[0].Offset, depth + 1);
    }

    private static string VectorName(Register register) => X86Utils.GetRegisterName(
        (Register)((int)Register.XMM0 + (int)register.GetFullRegister() - (int)Register.ZMM0));
}
