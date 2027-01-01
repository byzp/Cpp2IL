using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;

namespace Cpp2IL.Core.Analysis;

// A write barrier can split an inlined GetEnumerator initialization. Recover
// the complete operation along a unique path, at its original version read.
internal static class NativeCollectionEnumeratorInitialization
{
    internal sealed record Initialization(MethodAnalysisContext Method, GenericInstanceTypeAnalysisContext Collection,
        GenericInstanceTypeAnalysisContext Enumerator, FieldAnalysisContext Owner, FieldAnalysisContext Index,
        FieldAnalysisContext Version, FieldAnalysisContext Current, FieldAnalysisContext? ReturnKind,
        FieldAnalysisContext CollectionVersion, int CurrentSize);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<TypeAnalysisContext, Initialization?>> Cache = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<TypeAnalysisContext, bool>> NativeProof = new();

    internal static bool Run(MethodAnalysisContext method) => Run(method, type => Find(method.AppContext, type, method));

    internal static bool Run(MethodAnalysisContext method, Func<GenericInstanceTypeAnalysisContext, Initialization?> find)
    {
        var graph = method.ControlFlowGraph;
        if (graph == null || method.AppContext.Binary.is32Bit) return false;
        var definitions = MetadataValueProof.Definitions(graph.Instructions);
        var changed = false;
        foreach (var block in graph.Blocks)
        for (var start = 0; start < block.Instructions.Count; start++)
        {
            var first = block.Instructions[start];
            if (first is not { OpCode: OpCode.Move, Operands.Count: 2 } || Receiver(first.Operands[0]) is not { Type: GenericInstanceTypeAnalysisContext type } local
                || find(type) is not { } plan
                || !MetadataValueProof.IsClosedClassToken(type) && (!local.Register.IsStorage || local.ParameterIndex != null)) continue;
            var path = Path(block, start).ToArray();
            var stores = new List<Instruction>();
            var region = new HashSet<Instruction>();
            var zeroed = new bool[plan.CurrentSize];
            LocalVariable? collection = null;
            Instruction? versionRead = null;
            var indexZero = false;
            var returnKind = plan.ReturnKind == null;
            var valid = true;
            var complete = false;
            foreach (var instruction in path)
            {
                if (instruction.OpCode is OpCode.Nop or OpCode.Jump) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [var destination, var value] }
                    && ReferenceEquals(Receiver(destination), local))
                {
                    region.Add(instruction);
                    stores.Add(instruction);
                    if (ReferenceEquals(destination, local))
                    {
                        // A surviving vector zero may represent only one native
                        // chunk. Never let it prove otherwise missing fields.
                        if (stores.Count != 1 || !Zero(value, definitions)) { valid = false; break; }
                        continue;
                    }
                    if (destination is MemoryOperand { Base: LocalVariable buffer, Index: null, Scale: 0,
                            IsLocalStorage: false, WidthBits: 64, IsFloatingPoint: false, RequiredAlignment: 0 } word
                        && ReferenceEquals(buffer, local) && local.Register.IsStorage && Zero(value, definitions)
                        && word.Addend == System.Math.Min(plan.Index.Offset, plan.Version.Offset)
                        && System.Math.Abs(plan.Index.Offset - plan.Version.Offset) == 4)
                    {
                        // These stores initialize private state before its version
                        // read. Recover the entire GetEnumerator operation; generic
                        // managed fields need not occupy adjacent native offsets.
                        indexZero = true;
                        versionRead = null;
                    }
                    else if (destination is MemoryOperand { Base: LocalVariable buffer2, Index: null, Scale: 0,
                            IsLocalStorage: false, WidthBits: 64, IsFloatingPoint: false, RequiredAlignment: 0 } tail
                        && ReferenceEquals(buffer2, local) && local.Register.IsStorage && Zero(value, definitions)
                        && plan.ReturnKind is { } returnField && tail.Addend == returnField.Offset
                        && TypeSizes.UnboxedSizeInCaller(type, 8, method) == tail.Addend + 8)
                    {
                        // The last native word clears the return-kind field and
                        // its tail padding. The later exact kind store is required.
                        returnKind = false;
                    }
                    else if (Field(destination, local, plan.Owner))
                    {
                        if (value is not LocalVariable { Type: { } ownerType } owner
                            || !NativeMethodInfoDispatchRecovery.SameType(ownerType, plan.Collection)
                            || collection != null && !ReferenceEquals(collection, owner)) { valid = false; break; }
                        collection = owner;
                    }
                    else if (Field(destination, local, plan.Index))
                    {
                        if (!Zero(value, definitions)) { valid = false; break; }
                        indexZero = true;
                    }
                    else if (Field(destination, local, plan.Version))
                    {
                        if (Zero(value, definitions)) { versionRead = null; continue; }
                        if (collection == null || VersionRead(value, collection, plan.CollectionVersion, definitions) is not { } read
                            || !region.Contains(read)) { valid = false; break; }
                        versionRead = read;
                    }
                    else if (plan.ReturnKind is { } kind && Field(destination, local, kind))
                    {
                        if (MetadataValueProof.Origin(value, definitions) is not Immediate { Value: 2 }) { valid = false; break; }
                        returnKind = true;
                    }
                    else if (CurrentRange(destination, local, plan) is { } range && Zero(value, definitions))
                    {
                        for (var index = range.Start; index < range.Start + range.Size; index++) zeroed[index] = true;
                    }
                    else { valid = false; break; }
                    continue;
                }
                if (DeadCodeEliminator.UsedLocals(instruction).Contains(local))
                {
                    complete = collection != null && versionRead != null && indexZero && returnKind && zeroed.All(value => value);
                    break;
                }
                // Keep independent pure definitions, but do not move the
                // version read across a call, fence, other field read or store.
                if (instruction.Destination is not LocalVariable destinationLocal || ReferenceEquals(destinationLocal, collection)
                    || instruction.OpCode is not (OpCode.Move or OpCode.IntegerInsert or OpCode.IntegerExtract)
                    || instruction.Operands.Skip(1).Any(operand => operand is not (LocalVariable or Immediate or VectorZeroLiteral)
                        && !(collection != null && Field(operand, collection, plan.CollectionVersion))))
                { valid = false; break; }
                region.Add(instruction);
            }
            if (!valid || !complete || versionRead == null || collection == null) continue;
            // The read's scalar result is discarded with the original field
            // stores. An escaping value would still require that exact result.
            var produced = new HashSet<LocalVariable>(region.Select(instruction => instruction.Destination).OfType<LocalVariable>()
                .Where(value => !ReferenceEquals(value, local)));
            if (produced.Any(value => !definitions.TryGetValue(value, out var definition) || !region.Contains(definition))
                || graph.Instructions.Any(instruction => !region.Contains(instruction)
                    && DeadCodeEliminator.UsedLocals(instruction).Any(produced.Contains))) continue;
            foreach (var store in stores) { store.OpCode = OpCode.Nop; store.SetOperands(); }
            versionRead.OpCode = OpCode.Call;
            versionRead.SetOperands(plan.Method, local, collection);
            versionRead.ManagedCallTarget = plan.Method;
            changed = true;
        }
        if (changed) DeadCodeEliminator.Run(method);
        return changed;
    }

    private static IEnumerable<Instruction> Path(Block block, int start)
    {
        var visited = new HashSet<Block>();
        var count = 0;
        while (visited.Count < 8 && visited.Add(block))
        {
            for (var index = start; index < block.Instructions.Count && count++ < 64; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction.OpCode == OpCode.Jump)
                {
                    if (block.Successors.Count != 1) yield break;
                }
                else yield return instruction;
            }
            if (count >= 64 || block.Successors is not [{ } next] || next.Predecessors is not [{ } previous]
                || !ReferenceEquals(previous, block)) yield break;
            block = next; start = 0;
        }
    }

    private static LocalVariable? Receiver(IOperand operand) => operand switch
    {
        LocalVariable local => local,
        FieldReference field => field.Local,
        MemoryOperand { Base: LocalVariable local, Index: null, Scale: 0, IsLocalStorage: false } => local,
        _ => null,
    };

    private static bool Field(IOperand operand, LocalVariable local, FieldAnalysisContext expected) => operand switch
    {
        FieldReference field => ReferenceEquals(field.Local, local) && field.Offset == expected.Offset
            && field.Field is ConcreteGenericFieldAnalysisContext actual && expected is ConcreteGenericFieldAnalysisContext concrete
            && ReferenceEquals(actual.BaseFieldContext, concrete.BaseFieldContext)
            && NativeMethodInfoDispatchRecovery.SameType(actual.DeclaringType, concrete.DeclaringType),
        MemoryOperand { Base: LocalVariable receiver, Index: null, Scale: 0, IsLocalStorage: false, IsFloatingPoint: false } memory =>
            ReferenceEquals(receiver, local) && memory.Addend == expected.Offset
                && memory.WidthBits == (NativeScalarValueLayout.Width(expected.FieldType)
                    ?? (!expected.FieldType.IsValueType ? expected.AppContext.Binary.PointerSizeBytes : 0)) * 8,
        _ => false,
    };

    private static (int Start, int Size)? CurrentRange(IOperand operand, LocalVariable local, Initialization plan)
    {
        if (Field(operand, local, plan.Current)) return (0, plan.CurrentSize);
        if (operand is FieldReference { Local: var receiver, Field: NativeScalarFieldAccessAnalysisContext access } field
            && ReferenceEquals(receiver, local) && Field(new FieldReference(access.Storage, local, access.Storage.Offset), local, plan.Current))
        {
            var start = field.Offset - plan.Current.Offset;
            if (start >= 0 && start + access.WidthBytes <= plan.CurrentSize) return (start, access.WidthBytes);
        }
        if (operand is MemoryOperand { Base: LocalVariable receiver2, Index: null, Scale: 0, IsLocalStorage: false } memory
            && ReferenceEquals(receiver2, local) && memory.WidthBits is 8 or 16 or 32 or 64 or 128)
        {
            var start = memory.Addend - plan.Current.Offset;
            if (start >= 0 && start + memory.WidthBits / 8 <= plan.CurrentSize) return ((int)start, memory.WidthBits / 8);
        }
        return null;
    }

    private static bool Zero(IOperand operand, Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) operand = source;
            else if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var source2, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }, _] }) operand = source2;
            else if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var source3, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }) operand = source3;
            else return false;
        }
        return operand is Immediate { Value: 0 } or VectorZeroLiteral;
    }

    private static Instruction? VersionRead(IOperand operand, LocalVariable local, FieldAnalysisContext field,
        Dictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable value && seen.Add(value) && definitions.TryGetValue(value, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] })
            { if (Field(source, local, field)) return definition; operand = source; }
            else if (definition is { OpCode: OpCode.IntegerExtract, Operands: [_, var source2, Immediate { Value: 32 }, Immediate { Value: 0 }, _] }) operand = source2;
            else if (definition is { OpCode: OpCode.IntegerInsert, Operands: [_, _, var source3, Immediate { Value: 32 }, Immediate { Value: 0 }] })
            { if (Field(source3, local, field)) return definition; operand = source3; }
            else return null;
        }
        return null;
    }

    internal static Initialization? Layout(GenericInstanceTypeAnalysisContext type, MethodAnalysisContext? caller = null)
    {
        var app = type.AppContext;
        var core = app.AssembliesByName["mscorlib"];
        var list = ReferenceEquals(type.GenericType, core.GetTypeByFullName("System.Collections.Generic.List`1+Enumerator"));
        var dictionary = ReferenceEquals(type.GenericType, core.GetTypeByFullName("System.Collections.Generic.Dictionary`2+Enumerator"));
        if (!(list && type.GenericArguments.Count == 1 || dictionary && type.GenericArguments.Count == 2)
            || type.GenericArguments.Any(argument => !(MetadataValueProof.IsClosedClassToken(argument)
                    || caller is OpenGenericSharedMethodAnalysisContext && MetadataValueProof.IsValidClassTokenInMethod(argument, caller))
                || argument.IsValueType && (list || NativeScalarValueLayout.Width(argument) == null))) return null;
        var collection = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName(list
            ? "System.Collections.Generic.List`1" : "System.Collections.Generic.Dictionary`2")!, type.GenericArguments);
        var fields = type.GenericType.Fields.Where(field => !field.IsStatic).ToArray();
        if (fields.Length != (list ? 4 : 5)) return null;
        var layoutType = MetadataValueProof.IsClosedClassToken(type) ? type
            : caller is OpenGenericSharedMethodAnalysisContext && MetadataValueProof.IsValidClassTokenInMethod(type, caller)
                ? (GenericInstanceTypeAnalysisContext)TypeSizes.SubstituteOpenParamsWithObject(type, app.SystemTypes.SystemObjectType) : null;
        if (layoutType == null) return null;
        FieldAnalysisContext? At(int offset, string name)
        {
            if (GenericInstanceFieldLayout.FindFieldAtOffset(layoutType, offset) is not ConcreteGenericFieldAnalysisContext field
                || field.Name.TrimStart('_') != name.TrimStart('_')) return null;
            return ReferenceEquals(layoutType, type) ? field : new ConcreteGenericFieldAnalysisContext(field.BaseFieldContext, type, offset);
        }
        var currentSize = list ? 8 : 16;
        var owner = At(0, list ? "_list" : "_dictionary");
        var index = At(list ? 8 : 12, "_index"); var version = At(list ? 12 : 8, "_version");
        var current = At(16, "_current"); var kind = list ? null : At(32, "_getEnumeratorRetType");
        if (dictionary && (current?.FieldType is not GenericInstanceTypeAnalysisContext pair
            || !ReferenceEquals(pair.GenericType, core.GetTypeByFullName("System.Collections.Generic.KeyValuePair`2"))
            || pair.GenericArguments.Count != 2 || !pair.GenericArguments.Zip(type.GenericArguments, NativeMethodInfoDispatchRecovery.SameType).All(value => value))) return null;
        var collectionVersion = GenericInstanceFieldLayout.FindFieldAtOffset(collection, list ? 28 : 44);
        var getEnumerator = collection.GenericType.Methods.SingleOrDefault(method => method.Name == "GetEnumerator" && method.Parameters.Count == 0);
        if (owner == null || index?.FieldType.FullName != "System.Int32" || version?.FieldType.FullName != "System.Int32"
            || current == null || !list && kind?.FieldType.FullName != "System.Int32"
            || !NativeMethodInfoDispatchRecovery.SameType(owner.FieldType, collection)
            || collectionVersion is not { Name: "_version", FieldType.FullName: "System.Int32" }
            || getEnumerator is not { IsStatic: false, IsAbstract: false, IsVirtual: false, Visibility: MethodAttributes.Public }
            || (getEnumerator.Attributes & MethodAttributes.PinvokeImpl) != 0
            || (getEnumerator.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask
                | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) != 0) return null;
        var method = new ConcreteGenericMethodAnalysisContext(getEnumerator, type.GenericArguments, []);
        if (!NativeMethodInfoDispatchRecovery.SameType(method.ReturnType, type)
            || !list && (caller == null ? TypeSizes.UnboxedSize(current.FieldType, 8)
                : TypeSizes.UnboxedSizeInCaller(current.FieldType, 8, caller)) != currentSize
            || list && !NativeMethodInfoDispatchRecovery.SameType(current.FieldType, type.GenericArguments[0])) return null;
        return new(method, collection, type, owner, index, version, current, kind, collectionVersion, currentSize);
    }

    private static Initialization? Find(ApplicationAnalysisContext app, GenericInstanceTypeAnalysisContext type, MethodAnalysisContext caller)
    {
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet) return null;
        // Keep the proof caller-scoped even when a layout was cached by another
        // method. Foreign open parameters never acquire a reference ABI here.
        var layout = Layout(type, caller);
        if (layout == null) return null;
        return Cache.GetValue(app, _ => new()).GetOrAdd(type, _ =>
        {
            var plan = layout;
            if (plan == null || plan.Method is not ConcreteGenericMethodAnalysisContext { BaseMethodContext.Definition: { } definition }
                || !app.Binary.ConcreteGenericMethods.TryGetValue(definition, out var references)) return null;
            return NativeProof.GetValue(app, _ => new()).GetOrAdd(type.GenericType, _ => Prove()) ? plan : null;

            bool Prove()
            {
                var barrier = WriteBarrierRecovery.GetBarrierInfo(app);
                var seen = new HashSet<ulong>();
                foreach (var reference in references)
                {
                    if (app.ResolveContextForMethod(reference) is not ConcreteGenericMethodAnalysisContext candidate
                        || !ReferenceEquals(candidate.BaseMethodContext, ((ConcreteGenericMethodAnalysisContext)plan.Method).BaseMethodContext)
                        || candidate.TypeGenericParameters.Count != type.GenericArguments.Count || candidate.MethodGenericParameters.Count != 0
                        || candidate.TypeGenericParameters.Any(argument => argument.IsValueType)
                        || !seen.Add(candidate.UnderlyingPointer)) continue;
                    candidate.EnsureRawBytes();
                    var bytes = candidate.RawBytes.ToArray();
                    if (candidate.UnderlyingPointer == 0 || !pe.TryReadReadOnlyExecutableBytes(candidate.UnderlyingPointer, bytes.Length, out var original)
                        || !bytes.SequenceEqual(original)
                        || !Match(original, candidate.UnderlyingPointer, plan.ReturnKind != null, barrier, out var throwTarget)) continue;
                    var decoder = Decoder.Create(64, new ByteArrayCodeReader(original)); decoder.IP = candidate.UnderlyingPointer;
                    var exceptionFree = true;
                    while (decoder.IP < candidate.UnderlyingPointer + (ulong)original.Length)
                        exceptionFree &= pe.IsExceptionHandlerFree(decoder.Decode().IP);
                    if (exceptionFree && ThrowHelperRecovery.GetDefaultConstruction(app, throwTarget) is { Throws: true } construction
                        && construction.Constructor.DeclaringType!.FullName == "System.NullReferenceException") return true;
                }
                return false;
            }
        });
    }

    internal static bool Match(byte[] body, ulong address, bool dictionary, WriteBarrierRecovery.BarrierInfo barrier, out ulong throwTarget)
    {
        throwTarget = 0;
        var template = dictionary ? DictionaryBody : ListBody;
        if (body.Length != template.Length || barrier.FlagAddress == 0 || barrier.BitmapAddress == 0) return false;
        var expected = Decoder.Create(64, new ByteArrayCodeReader(template)); expected.IP = address;
        var actual = Decoder.Create(64, new ByteArrayCodeReader(body)); actual.IP = address;
        var ignored = new bool[body.Length];
        var globals = 0;
        while (actual.IP < address + (ulong)body.Length)
        {
            var instruction = actual.Decode(); var baseline = expected.Decode();
            if (instruction.IsInvalid || baseline.IsInvalid || instruction.Code != baseline.Code || instruction.Length != baseline.Length) return false;
            var offset = checked((int)(instruction.IP - address));
            var constants = actual.GetConstantOffsets(instruction);
            if (instruction.IsIPRelativeMemoryOperand)
            {
                var global = instruction.IPRelativeMemoryAddress;
                if (++globals == 1 ? global != barrier.FlagAddress : globals != 2 || global != barrier.BitmapAddress) return false;
                for (var index = 0; index < constants.DisplacementSize; index++) ignored[offset + constants.DisplacementOffset + index] = true;
            }
            if (instruction.Mnemonic == Mnemonic.Call)
            {
                if (throwTarget != 0 || instruction.Op0Kind != OpKind.NearBranch64) return false;
                throwTarget = instruction.NearBranchTarget;
                for (var index = 0; index < constants.ImmediateSize; index++) ignored[offset + constants.ImmediateOffset + index] = true;
            }
        }
        return globals == 2 && throwTarget != 0 && body.Where((value, index) => !ignored[index] && value != template[index]).Any() == false;
    }

    // Complete public reference-element implementations, including the native
    // GC guard, retry loop, null arm and all initialized return-buffer bytes.
    internal static readonly byte[] ListBody = [
        0x48, 0x83, 0xec, 0x28, 0x45, 0x33, 0xdb, 0x4c, 0x8b, 0xd2, 0x4c, 0x89, 0x59, 0x08, 0x4c, 0x8b,
        0xc1, 0x4c, 0x89, 0x59, 0x10, 0x44, 0x39, 0x1d, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x11, 0x74,
        0x40, 0x4c, 0x8b, 0xc9, 0x48, 0x8d, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x49, 0xc1, 0xe9, 0x0c, 0x41,
        0x81, 0xe1, 0xff, 0xff, 0x1f, 0x00, 0x41, 0x8b, 0xc1, 0x48, 0xc1, 0xe8, 0x06, 0x41, 0x83, 0xe1,
        0x3f, 0x48, 0x8d, 0x14, 0xc1, 0x0f, 0x0d, 0x0a, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x48, 0x8b, 0x02, 0x48, 0x8b, 0xc8, 0x4c, 0x0f, 0xab, 0xc9, 0xf0, 0x48, 0x0f, 0xb1, 0x0a, 0x75,
        0xef, 0x45, 0x89, 0x58, 0x08, 0x4d, 0x85, 0xd2, 0x74, 0x16, 0x41, 0x8b, 0x42, 0x1c, 0x41, 0x89,
        0x40, 0x0c, 0x33, 0xc0, 0x49, 0x89, 0x40, 0x10, 0x49, 0x8b, 0xc0, 0x48, 0x83, 0xc4, 0x28, 0xc3,
        0xe8, 0x00, 0x00, 0x00, 0x00,
    ];
    internal static readonly byte[] DictionaryBody = [
        0x48, 0x83, 0xec, 0x28, 0x45, 0x33, 0xdb, 0x4c, 0x8b, 0xd2, 0x4c, 0x89, 0x59, 0x08, 0x4c, 0x8b,
        0xc1, 0x4c, 0x89, 0x59, 0x10, 0x4c, 0x89, 0x59, 0x18, 0x4c, 0x89, 0x59, 0x20, 0x44, 0x39, 0x1d,
        0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x11, 0x74, 0x38, 0x4c, 0x8b, 0xc9, 0x48, 0x8d, 0x0d, 0x00,
        0x00, 0x00, 0x00, 0x49, 0xc1, 0xe9, 0x0c, 0x41, 0x81, 0xe1, 0xff, 0xff, 0x1f, 0x00, 0x41, 0x8b,
        0xc1, 0x48, 0xc1, 0xe8, 0x06, 0x41, 0x83, 0xe1, 0x3f, 0x48, 0x8d, 0x14, 0xc1, 0x0f, 0x0d, 0x0a,
        0x48, 0x8b, 0x02, 0x48, 0x8b, 0xc8, 0x4c, 0x0f, 0xab, 0xc9, 0xf0, 0x48, 0x0f, 0xb1, 0x0a, 0x75,
        0xef, 0x4d, 0x85, 0xd2, 0x74, 0x24, 0x41, 0x8b, 0x42, 0x2c, 0x0f, 0x57, 0xc0, 0x41, 0x89, 0x40,
        0x08, 0x49, 0x8b, 0xc0, 0x45, 0x89, 0x58, 0x0c, 0x41, 0xc7, 0x40, 0x20, 0x02, 0x00, 0x00, 0x00,
        0x41, 0x0f, 0x11, 0x40, 0x10, 0x48, 0x83, 0xc4, 0x28, 0xc3, 0xe8, 0x00, 0x00, 0x00, 0x00,
    ];
}
