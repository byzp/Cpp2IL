using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Recover an inlined public operation from its exact registered native body.
// This keeps private collection storage private in the emitted CSharp.
internal static class NativeListClearRecovery
{
    internal sealed record Clear(MethodAnalysisContext Method, int VersionOffset, int SizeOffset,
        int? ItemsOffset = null, MethodAnalysisContext? ArrayClear = null);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<TypeAnalysisContext, Clear?>> Cache = new();

    internal static void Run(MethodAnalysisContext method) => Run(method, type => Find(method.AppContext, type));

    internal static void Run(MethodAnalysisContext method, Func<GenericInstanceTypeAnalysisContext, Clear?> find)
    {
        var graph = method.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(graph.Instructions);
        var changed = false;
        foreach (var block in graph.Blocks)
        {
            var body = block.Instructions.Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
            for (var index = 0; index < body.Length; index++)
            {
                if (body[index] is not { OpCode: OpCode.Move, Operands: [LocalVariable loaded, var storage] } load
                    || Receiver(storage) is not { Type: GenericInstanceTypeAnalysisContext type } receiver
                    || find(type) is not { ItemsOffset: null } clear || !Field(storage, receiver, clear.VersionOffset, "_version")) continue;
                var end = index + 1;
                var locals = new HashSet<LocalVariable> { loaded };
                var value = loaded;
                if (end < body.Length && Mask(body[end], value) is { } masked)
                { locals.Add(masked); value = masked; end++; }
                if (end >= body.Length || body[end] is not { OpCode: OpCode.Add, Operands: [LocalVariable incremented, var source, Immediate { Value: 1 }] }
                    || !ReferenceEquals(source, value)) continue;
                locals.Add(incremented); value = incremented; end++;
                if (end < body.Length && Mask(body[end], value) is { } truncated)
                { locals.Add(truncated); value = truncated; end++; }
                if (end + 1 >= body.Length
                    || body[end] is not { OpCode: OpCode.Move, Operands: [var version, var updated] }
                    || !ReferenceEquals(updated, value) || !Field(version, receiver, clear.VersionOffset, "_version")
                    || body[end + 1] is not { OpCode: OpCode.Move, Operands: [var size, Immediate { Value: 0 }] }
                    || !Field(size, receiver, clear.SizeOffset, "_size")) continue;
                var region = new HashSet<Instruction>(body.Skip(index).Take(end + 2 - index));
                if (locals.Contains(receiver) || locals.Any(local => !definitions.TryGetValue(local, out var definition) || !region.Contains(definition))
                    || graph.Instructions.Any(instruction => !region.Contains(instruction) && DeadCodeEliminator.UsedLocals(instruction).Any(locals.Contains))) continue;
                // The replacement first reads/writes the same version and then
                // clears the same count. Null faults remain at the original load.
                load.OpCode = OpCode.CallVoid; load.SetOperands(clear.Method, receiver);
                foreach (var instruction in region.Where(instruction => !ReferenceEquals(instruction, load)))
                { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); }
                index = end + 1; changed = true;
            }
        }
        changed |= NativeReferenceListClearRecovery.Run(method, find);
        if (changed) DeadCodeEliminator.Run(method);
    }

    internal static LocalVariable? Mask(Instruction instruction, LocalVariable source) => instruction switch
    {
        { OpCode: OpCode.And, Operands: [LocalVariable destination, var value, Immediate { UnsignedValue: uint.MaxValue }] }
            when ReferenceEquals(source, value) => destination,
        { OpCode: OpCode.IntegerExtract, Operands: [LocalVariable destination, var value, Immediate { Value: 32 }, Immediate { Value: 0 }, Immediate { Value: 0 }] }
            when ReferenceEquals(source, value) => destination,
        _ => null,
    };

    internal static LocalVariable? Receiver(IOperand operand) => operand switch
    {
        MemoryOperand { Base: LocalVariable local, Index: null, Scale: 0, WidthBits: 32, IsFloatingPoint: false, IsLocalStorage: false } => local,
        FieldReference { Field.IsStatic: false, Field.FieldType.FullName: "System.Int32", Local: { } local } => local,
        _ => null,
    };

    internal static bool Field(IOperand operand, LocalVariable receiver, int offset, string name) => operand switch
    {
        MemoryOperand { Addend: var addend } => addend == offset && ReferenceEquals(Receiver(operand), receiver),
        FieldReference field => field.Offset == offset && ReferenceEquals(Receiver(field), receiver)
            && field.Field.Name == name && field.Field.DeclaringType is GenericInstanceTypeAnalysisContext owner
            && ReferenceEquals(owner.GenericType, ((GenericInstanceTypeAnalysisContext)receiver.Type!).GenericType)
            && owner.GenericArguments.Count == 1 && ReferenceEquals(owner.GenericArguments[0], ((GenericInstanceTypeAnalysisContext)receiver.Type!).GenericArguments[0])
            && field.Field is ConcreteGenericFieldAnalysisContext concrete && owner.GenericType.Fields.Contains(concrete.BaseFieldContext),
        _ => false,
    };

    private static Clear? Find(ApplicationAnalysisContext app, GenericInstanceTypeAnalysisContext type)
    {
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet) return null;
        return Cache.GetValue(app, _ => new()).GetOrAdd(type, _ =>
        {
            var list = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1");
            if (!ReferenceEquals(type.GenericType, list) || list?.Methods.SingleOrDefault(method => method.Name == "Clear" && method.Parameters.Count == 0) is not { Definition: { } definition }
                || !app.Binary.ConcreteGenericMethods.TryGetValue(definition, out var references)) return null;
            return Find(type, references.Select(reference => (reference.GenericVariantPtr, (MethodAnalysisContext)app.ResolveContextForMethod(reference)!)), Read);
        });

        byte[]? Read(ulong address, int length) => pe.TryReadReadOnlyExecutableBytes(address, length, out var bytes) ? bytes : null;
    }

    internal static Clear? Find(GenericInstanceTypeAnalysisContext type,
        IEnumerable<(ulong Address, MethodAnalysisContext Method)> candidates, Func<ulong, int, byte[]?> read)
    {
        var list = type.AppContext.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1");
        if (!ReferenceEquals(type.GenericType, list) || type.GenericArguments is not [{ } argument]
            || !MetadataValueProof.IsClosedClassToken(argument) || list!.GenericParameters.Count != 1) return null;
        var referenceFree = ReferenceFree(argument, new HashSet<TypeAnalysisContext>());
        // The reference body consumes neither T nor MethodInfo. Its array
        // operation is identical for every closed reference element type.
        if (!referenceFree && argument.IsValueType) return null;
        var fields = list.Fields.Where(field => !field.IsStatic).ToArray();
        if (fields.Length != 4 || fields[0] is not { Name: "_items", FieldType: SzArrayTypeAnalysisContext items }
            || !ReferenceEquals(items.ElementType, list.GenericParameters[0])
            || fields[1] is not { Name: "_size", FieldType.FullName: "System.Int32" }
            || fields[2] is not { Name: "_version", FieldType.FullName: "System.Int32" }
            || fields[3] is not { Name: "_syncRoot", FieldType.FullName: "System.Object" }) return null;
        var clear = list.Methods.SingleOrDefault(method => method.Name == "Clear" && method.Parameters.Count == 0);
        var arrayClear = type.AppContext.AssembliesByName["mscorlib"].GetTypeByFullName("System.Array")?.Methods.SingleOrDefault(method =>
            method.Name == "Clear" && method.IsStatic && method.IsVoid && method.Visibility == MethodAttributes.Public
            && method.Parameters.Select(parameter => parameter.ParameterType.FullName).SequenceEqual(new[] { "System.Array", "System.Int32", "System.Int32" }));
        foreach (var (address, method) in candidates)
        {
            if (address == 0 || method is not ConcreteGenericMethodAnalysisContext concrete || !ReferenceEquals(concrete.BaseMethodContext, clear)
                || method.IsStatic || !method.IsVoid || method.Parameters.Count != 0 || method.IsAbstract
                || method.IsVirtual && (method.Attributes & MethodAttributes.Final) == 0
                || method.Visibility != MethodAttributes.Public || (method.Attributes & MethodAttributes.PinvokeImpl) != 0
                || (concrete.BaseMethodContext.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask
                    | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) != 0
                || method.GenericParameters.Count != 0 || concrete.TypeGenericParameters.Count != 1
                || concrete.MethodGenericParameters.Count != 0
                || (referenceFree ? !ReferenceEquals(concrete.TypeGenericParameters[0], argument)
                    : concrete.TypeGenericParameters[0].IsValueType || !MetadataValueProof.IsClosedClassToken(concrete.TypeGenericParameters[0]))) continue;
            var target = address; var visited = new HashSet<ulong>();
            while (target != 0 && visited.Count < 6 && visited.Add(target))
            {
                var prefix = read(target, 5);
                if (prefix == null) break;
                if (prefix[0] == 0xe9)
                { target = unchecked((ulong)((long)target + 5 + BitConverter.ToInt32(prefix, 1))); continue; }
                if (referenceFree)
                {
                    if (read(target, 11) is not { } body || !Match(body, out var version, out var size)
                        || !ReferenceEquals(GenericInstanceFieldLayout.FindFieldAtOffset(list, version), fields[2])
                        || !ReferenceEquals(GenericInstanceFieldLayout.FindFieldAtOffset(list, size), fields[1])) break;
                    return new Clear(method, version, size);
                }
                if (arrayClear is not { UnderlyingPointer: not 0, IsAbstract: false }
                    || (arrayClear.Attributes & MethodAttributes.PinvokeImpl) != 0
                    || (arrayClear.ImplAttributes & MethodImplAttributes.Synchronized) != 0
                    || read(target, 34) is not { } referenceBody
                    || !MatchReference(referenceBody, target, out var refVersion, out var refSize, out var itemsOffset, out var arrayTarget)
                    || arrayTarget != arrayClear.UnderlyingPointer
                    || !ReferenceEquals(GenericInstanceFieldLayout.FindFieldAtOffset(list, refVersion), fields[2])
                    || !ReferenceEquals(GenericInstanceFieldLayout.FindFieldAtOffset(list, refSize), fields[1])
                    || !ReferenceEquals(GenericInstanceFieldLayout.FindFieldAtOffset(list, itemsOffset), fields[0])) break;
                return new Clear(new ConcreteGenericMethodAnalysisContext(clear!, type.GenericArguments, []), refVersion, refSize, itemsOffset, arrayClear);
            }
        }
        return null;
    }

    internal static bool Match(ReadOnlySpan<byte> body, out int version, out int size)
    {
        version = size = 0;
        if (body.Length != 11 || body[0] != 0xff || body[1] != 0x41 || body[3] != 0xc7 || body[4] != 0x41
            || body[6] != 0 || body[7] != 0 || body[8] != 0 || body[9] != 0 || body[10] != 0xc3) return false;
        version = (sbyte)body[2]; size = (sbyte)body[5];
        return version >= 16 && size >= 16 && version % 4 == 0 && size % 4 == 0 && version != size;
    }

    internal static bool MatchReference(ReadOnlySpan<byte> body, ulong address, out int version, out int size, out int items, out ulong arrayTarget)
    {
        version = size = items = 0; arrayTarget = 0;
        // mov r8d,[rcx+size]; inc [rcx+version]; mov [rcx+size],0;
        // test r8d,r8d; jle ret; mov rcx,[rcx+items]; xor r9d,r9d;
        // xor edx,edx; jmp Array.Clear; ret. Include BOTH complete arms.
        if (body.Length != 34 || !body.Slice(0, 3).SequenceEqual(new byte[] { 0x44, 0x8b, 0x41 })
            || !body.Slice(4, 2).SequenceEqual(new byte[] { 0xff, 0x41 })
            || !body.Slice(7, 2).SequenceEqual(new byte[] { 0xc7, 0x41 }) || body[3] != body[9]
            || !body.Slice(10, 12).SequenceEqual(new byte[] { 0, 0, 0, 0, 0x45, 0x85, 0xc0, 0x7e, 0x0e, 0x48, 0x8b, 0x49 })
            || !body.Slice(23, 6).SequenceEqual(new byte[] { 0x45, 0x33, 0xc9, 0x33, 0xd2, 0xe9 }) || body[33] != 0xc3) return false;
        version = (sbyte)body[6]; size = (sbyte)body[3]; items = (sbyte)body[22];
        arrayTarget = unchecked((ulong)((long)address + 33 + BitConverter.ToInt32(body.Slice(29, 4).ToArray(), 0)));
        return version >= 16 && size >= 16 && items >= 16 && version % 4 == 0 && size % 4 == 0
            && items % 8 == 0 && version != size && Math.Abs(version - items) >= 8 && Math.Abs(size - items) >= 8;
    }

    private static bool ReferenceFree(TypeAnalysisContext type, HashSet<TypeAnalysisContext> seen)
    {
        if (!type.IsValueType || !MetadataValueProof.IsClosedClassToken(type)) return false;
        if (NativeScalarValueLayout.Width(type) != null || type.FullName is "System.IntPtr" or "System.UIntPtr") return true;
        if (!seen.Add(type)) return false;
        var generic = type as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? type;
        var result = definition.Fields.Where(field => !field.IsStatic).All(field => ReferenceFree(generic == null ? field.FieldType
            : GenericInstantiation.Instantiate(field.FieldType, generic.GenericArguments, []), seen));
        seen.Remove(type); return result;
    }
}
