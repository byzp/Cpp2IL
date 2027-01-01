using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;

namespace Cpp2IL.Core.Analysis;

internal static class NativeKeyEnumeratorContract
{
    internal sealed record Plan(GenericInstanceTypeAnalysisContext Enumerator, GenericInstanceTypeAnalysisContext Dictionary,
        FieldAnalysisContext Owner, FieldAnalysisContext Index, FieldAnalysisContext Version, FieldAnalysisContext Current,
        FieldAnalysisContext Count, FieldAnalysisContext DictionaryVersion, FieldAnalysisContext Entries,
        MethodAnalysisContext MoveNext, MethodAnalysisContext CurrentGetter, ulong VersionThrow);

    internal static Plan? Find(MethodAnalysisContext caller, GenericInstanceTypeAnalysisContext type)
    {
        var app = caller.AppContext;
        if (app.Binary is not PE { is32Bit: false } pe
            || caller.GetExtraData<MethodDefinition>("AsmResolverMethod") is not { } emitted
            || !ReferenceEquals(type.GenericType, app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.Dictionary`2+KeyCollection+Enumerator"))
            || type.GenericArguments.Count != 2 || type.GenericArguments.Any(argument => argument.IsValueType)
            || !MetadataValueProof.IsClosedClassToken(type) && !(caller is OpenGenericSharedMethodAnalysisContext
                && MetadataValueProof.IsValidClassTokenInMethod(type, caller))) return null;
        var canonical = (GenericInstanceTypeAnalysisContext)TypeSizes.SubstituteOpenParamsWithObject(type, app.SystemTypes.SystemObjectType);
        var fields = type.GenericType.Fields.Where(field => !field.IsStatic).ToArray();
        if (fields.Length != 4 || TypeSizes.UnboxedSize(canonical, 8) != 24) return null;
        FieldAnalysisContext? At(int offset, string name)
        {
            if (GenericInstanceFieldLayout.FindFieldAtOffset(canonical, offset) is not ConcreteGenericFieldAnalysisContext field
                || field.Name != name || !fields.Contains(field.BaseFieldContext)) return null;
            return new ConcreteGenericFieldAnalysisContext(field.BaseFieldContext, type, offset);
        }
        var owner = At(0, "_dictionary"); var index = At(8, "_index"); var version = At(12, "_version"); var current = At(16, "_currentKey");
        if (owner?.FieldType is not GenericInstanceTypeAnalysisContext dictionary
            || !ReferenceEquals(dictionary.GenericType, app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.Dictionary`2"))
            || !dictionary.GenericArguments.Zip(type.GenericArguments, NativeMethodInfoDispatchRecovery.SameType).All(equal => equal)
            || index?.FieldType.FullName != "System.Int32" || version?.FieldType.FullName != "System.Int32"
            || current == null || !NativeMethodInfoDispatchRecovery.SameType(current.FieldType, type.GenericArguments[0])) return null;
        var canonicalDictionary = (GenericInstanceTypeAnalysisContext)TypeSizes.SubstituteOpenParamsWithObject(dictionary, app.SystemTypes.SystemObjectType);
        FieldAnalysisContext? DictionaryAt(int offset, string name)
        {
            if (GenericInstanceFieldLayout.FindFieldAtOffset(canonicalDictionary, offset) is not ConcreteGenericFieldAnalysisContext field
                || field.Name != name || !dictionary.GenericType.Fields.Contains(field.BaseFieldContext)) return null;
            return new ConcreteGenericFieldAnalysisContext(field.BaseFieldContext, dictionary, offset);
        }
        var count = DictionaryAt(32, "_count"); var dictionaryVersion = DictionaryAt(44, "_version"); var entries = DictionaryAt(24, "_entries");
        if (count?.FieldType.FullName != "System.Int32" || dictionaryVersion?.FieldType.FullName != "System.Int32"
            || entries?.FieldType is not SzArrayTypeAnalysisContext { ElementType: GenericInstanceTypeAnalysisContext entry }
            || !ReferenceEquals(entry.GenericType, app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.Dictionary`2+Entry"))) return null;
        var canonicalEntry = (GenericInstanceTypeAnalysisContext)TypeSizes.SubstituteOpenParamsWithObject(entry, app.SystemTypes.SystemObjectType);
        if (TypeSizes.UnboxedSize(canonicalEntry, 8) != 24
            || GenericInstanceFieldLayout.FindFieldAtOffset(canonicalEntry, 0) is not { Name: "hashCode", FieldType.FullName: "System.Int32" }
            || GenericInstanceFieldLayout.FindFieldAtOffset(canonicalEntry, 8) is not { Name: "key" }) return null;
        var definition = type.GenericType.Methods.SingleOrDefault(method => method.Name == "MoveNext" && method.Parameters.Count == 0);
        if (definition is not { IsStatic: false, IsAbstract: false, ReturnType.FullName: "System.Boolean", Visibility: MethodAttributes.Public }
            || (definition.Attributes & MethodAttributes.PinvokeImpl) != 0
            || (definition.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask
                | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) != 0
            || RuntimeGenericMethodResolution.ResolveInCaller(definition, type.GenericArguments.ToArray(), [], caller, true) is not { UnderlyingPointer: not 0 } moveNext
            || NativePropertyFieldReads.FindGetterInCaller(current, emitted, caller) is not { } getter) return null;
        var pointer = moveNext.UnderlyingPointer;
        moveNext.EnsureRawBytes();
        if (moveNext.RawBytes.Length != Body.Length || !pe.TryReadReadOnlyExecutableBytes(pointer, Body.Length, out var bytes)
            || !moveNext.RawBytes.ToArray().SequenceEqual(bytes)
            || !Match(bytes, pointer, out var calls)) return null;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = pointer;
        while (decoder.IP < pointer + (ulong)bytes.Length)
            if (!pe.IsExceptionHandlerFree(decoder.Decode().IP)) return null;
        var barrier = WriteBarrierRecovery.GetBarrierInfo(app);
        if (barrier.FlagAddress == 0 || barrier.BitmapAddress == 0 || calls[0] != app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_write_barrier
            || ThrowHelperRecovery.GetDefaultConstruction(app, calls[1]) is not { Throws: true, Constructor.DeclaringType.FullName: "System.NullReferenceException" }
            || ThrowHelperRecovery.GetDefaultConstruction(app, calls[2]) is not { Throws: true, Constructor.DeclaringType.FullName: "System.IndexOutOfRangeException" }
            || app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ThrowHelper")?.Methods.SingleOrDefault(method =>
                method.Name == "ThrowInvalidOperationException_InvalidOperation_EnumFailedVersion" && method.Parameters.Count == 0) is not { } failedVersion
            || failedVersion.UnderlyingPointer != calls[3]) return null;
        return new(type, dictionary, owner, index!, version!, current, count!, dictionaryVersion!, entries!, moveNext, getter, calls[3]);
    }

    internal static bool Field(IOperand operand, LocalVariable receiver, FieldAnalysisContext expected) => operand switch
    {
        FieldReference { Local: var local, Field: ConcreteGenericFieldAnalysisContext field, Offset: var offset }
            => ReferenceEquals(local, receiver) && offset == expected.Offset && expected is ConcreteGenericFieldAnalysisContext wanted
                && ReferenceEquals(field.BaseFieldContext, wanted.BaseFieldContext)
                && NativeMethodInfoDispatchRecovery.SameType(field.DeclaringType, wanted.DeclaringType),
        MemoryOperand { Base: LocalVariable local, Index: null, Scale: 0, IsLocalStorage: false, IsFloatingPoint: false,
                RequiredAlignment: 0, SignExtend: false, ClearUpper32: false } memory
            => ReferenceEquals(local, receiver) && memory.Addend == expected.Offset
                && memory.WidthBits == (expected.FieldType.FullName == "System.Int32" ? 32 : 64),
        _ => false,
    };

    internal static bool Match(byte[] body, ulong address, out ulong[] calls)
    {
        calls = [];
        if (body.Length != Body.Length) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(body)); decoder.IP = address;
        var ignored = new bool[body.Length]; var targets = new System.Collections.Generic.List<ulong>();
        while (decoder.IP < address + (ulong)body.Length)
        {
            var instruction = decoder.Decode(); if (instruction.IsInvalid) return false;
            if (instruction.Mnemonic != Mnemonic.Call) continue;
            if (instruction.Op0Kind != OpKind.NearBranch64) return false;
            targets.Add(instruction.NearBranchTarget);
            var constants = decoder.GetConstantOffsets(instruction);
            var start = checked((int)(instruction.IP - address)) + constants.ImmediateOffset;
            for (var index = 0; index < constants.ImmediateSize; index++) ignored[start + index] = true;
        }
        if (targets.Count != 4 || body.Where((value, index) => !ignored[index] && value != Body[index]).Any()) return false;
        calls = targets.ToArray(); return calls.All(target => target != 0);
    }

    // Complete all-reference implementation, including every return and throw
    // arm. Only the four independently checked direct call relocations vary.
    internal static readonly byte[] Body = [
        0x48,0x83,0xec,0x28,0x4c,0x8b,0x09,0x48,0x8b,0xd1,0x4d,0x85,0xc9,0x74,0x6b,0x41,
        0x8b,0x41,0x2c,0x39,0x41,0x0c,0x75,0x6e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00,
        0x48,0x63,0x4a,0x08,0x41,0x3b,0x49,0x20,0x73,0x3c,0x4d,0x8b,0x41,0x18,0x8d,0x41,
        0x01,0x89,0x42,0x08,0x4d,0x85,0xc0,0x74,0x41,0x41,0x3b,0x48,0x18,0x73,0x41,0x48,
        0x8d,0x0c,0x49,0x41,0x83,0x7c,0xc8,0x20,0x00,0x49,0x8d,0x04,0xc8,0x7c,0xd1,0x48,
        0x8b,0x40,0x28,0x48,0x8d,0x4a,0x10,0x48,0x89,0x01,0xe8,0x00,0x00,0x00,0x00,0xb0,
        0x01,0x48,0x83,0xc4,0x28,0xc3,0x41,0x8b,0x41,0x20,0xff,0xc0,0x89,0x42,0x08,0x33,
        0xc0,0x48,0x89,0x42,0x10,0x48,0x83,0xc4,0x28,0xc3,0xe8,0x00,0x00,0x00,0x00,0xcc,
        0xe8,0x00,0x00,0x00,0x00,0xcc,0x33,0xc9,0xe8,0x00,0x00,0x00,0x00,
    ];
}
