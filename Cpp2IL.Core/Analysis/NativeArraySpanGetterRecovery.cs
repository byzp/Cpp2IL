using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A complete array-to-span getter returns a tracked array reference, a length
// and zero padding. Construct the value through its public API instead of
// reinterpreting the native pointer or inventing a second length field.
internal static class NativeArraySpanGetterRecovery
{
    internal sealed record Plan(FieldAnalysisContext Array, MethodAnalysisContext Constructor,
        FieldAnalysisContext FirstGuard, FieldAnalysisContext SecondGuard);
    internal sealed record Evidence(Func<ulong, int, byte[]?> Code, Func<ulong, FieldAnalysisContext?> Guard,
        Func<ulong, bool> Initializer, Func<ulong, bool> Slot, Func<ulong, IReadOnlyCollection<ulong>?> InitializedSlots);
    private sealed record Result(Plan? Value);
    private static readonly ConditionalWeakTable<MethodAnalysisContext, Result> Cache = new();
    private static readonly byte[] Pattern = Hex(
        "48895C2408574883EC30803D3F15BD0200488BDA488BF97518488D0DC04F7C02E81B1A03FBF0830C2400C6051F15BD020180" +
        "3DCB3ABB0200488B5B1048C7442428000000007518488D0D1AA58602E8ED1903FBF0830C2400C605A43ABB02014885DB7426" +
        "488D432048894424208B431889442428488BC70F104424200F1107488B5C24404883C4305FC3488B5C24400F57C00F110748" +
        "8BC74883C4305FC3");
    private static readonly List<Iced.Intel.Instruction> Template = NativeRegisteredExceptionRecovery.Decode(Pattern);
    internal static byte[] BodyTemplate() => (byte[])Pattern.Clone();

    internal static bool TryFill(MethodAnalysisContext context, MethodDefinition method)
    {
        var plan = Cache.GetValue(context, target => new Result(Find(target))).Value;
        return plan != null && Fill(context, method, plan);
    }

    internal static bool Fill(MethodAnalysisContext context, MethodDefinition method, Plan plan)
    {
        if (method.Signature is not { HasThis: true, ParameterTypes.Count: 0 } signature
            || !SignatureComparer.Default.Equals(signature.ReturnType, context.ReturnType.ToTypeSignature())
            || plan.Array.GetExtraData<FieldDefinition>("AsmResolverField") is not { } field
            || field.DeclaringType != method.DeclaringType || field.IsStatic || field.Signature == null) return false;
        Emit(method, false);
        if (NativeReturnBufferMethods.UsesBuffer(context) && context.GetExtraData<string>("NativeReturnBufferUnavailable") == null)
        {
            context.PutExtraData("AsmResolverMethod", method);
            Emit(NativeReturnBufferMethods.GetDefinition(context), true);
        }
        context.PutExtraData("IlGenerationIssues", Array.Empty<string>());
        return true;

        void Emit(MethodDefinition target, bool buffer)
        {
            var body = target.CilMethodBody = new CilMethodBody { InitializeLocals = true };
            var array = new CilLocalVariable(field.Signature.FieldType);
            var value = new CilLocalVariable(signature.ReturnType);
            var secondFlag = new CilLocalVariable(target.DeclaringModule!.CorLibTypeFactory.Byte);
            body.LocalVariables.Add(array); body.LocalVariables.Add(value); body.LocalVariables.Add(secondFlag);
            var il = body.Instructions;
            var barrier = target.DeclaringModule!.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Thread")
                .CreateMemberReference("MemoryBarrier", MethodSignature.CreateStatic(target.DeclaringModule.CorLibTypeFactory.Void));
            Guard(plan.FirstGuard);
            // The second comparison precedes the potentially faulting field
            // read. Its branch uses that captured byte, even if another
            // invocation publishes the shared flag in the meantime.
            il.Add(CilOpCodes.Ldsfld, plan.SecondGuard.ToFieldDescriptor()); il.Add(CilOpCodes.Stloc, secondFlag);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, field); il.Add(CilOpCodes.Stloc, array);
            Guard(plan.SecondGuard, secondFlag);
            il.Add(CilOpCodes.Ldloca, value); il.Add(CilOpCodes.Initobj, signature.ReturnType.ToTypeDefOrRef());
            il.Add(CilOpCodes.Ldloca, value); il.Add(CilOpCodes.Ldloc, array); il.Add(CilOpCodes.Call, plan.Constructor.ToMethodDescriptor());
            if (buffer)
            {
                il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Stobj, signature.ReturnType.ToTypeDefOrRef());
                il.Add(CilOpCodes.Ldarg_1);
            }
            else il.Add(CilOpCodes.Ldloc, value);
            il.Add(CilOpCodes.Ret);

            void Guard(FieldAnalysisContext flag, CilLocalVariable? captured = null)
            {
                var done = new CilInstruction(CilOpCodes.Nop);
                if (captured == null) il.Add(CilOpCodes.Ldsfld, flag.ToFieldDescriptor());
                else il.Add(CilOpCodes.Ldloc, captured);
                il.Add(CilOpCodes.Brtrue, done.CreateLabel());
                il.Add(CilOpCodes.Call, barrier); il.Add(CilOpCodes.Call, barrier);
                il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, flag.ToFieldDescriptor()); il.Add(done);
            }
        }
    }

    private static Plan? Find(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || X86RuntimeMetadataProtocol.Get(app) is not { } protocol) return null;
        return Find(method, new Evidence(Read,
            address => MetadataInitializationFlagRecovery.GetField(app, address),
            address => address != 0 && (address == protocol.Initializer || address == protocol.InlineThunk),
            Slot, address => MetadataInitializationFlagRecovery.GetField(app, address) is { } flag
                ? MetadataInitializationFlagRecovery.GetProvenSlotsForFlag(app, flag) : null));

        byte[]? Read(ulong address, int count)
        {
            if (!pe.TryReadReadOnlyExecutableBytes(address, count, out var bytes)) return null;
            foreach (var instruction in NativeRegisteredExceptionRecovery.Decode(bytes, address))
                if (instruction.IsInvalid || !pe.IsExceptionHandlerFree(instruction.IP)) return null;
            return bytes;
        }
        bool Slot(ulong address)
        {
            if (address % 8 != 0 || !pe.TryReadUnrelocatedWritableImageBytes(address, 8, out var bytes)) return false;
            var encoded = BitConverter.ToUInt64(bytes, 0);
            return encoded <= uint.MaxValue && (encoded & 1) != 0
                && MetadataUsage.DecodeMetadataUsage(encoded, address, app.LibCpp2IlContext) is { IsValid: true } usage
                && protocol.ProvenKinds.Contains(usage.Type);
        }
    }

    internal static Plan? Find(MethodAnalysisContext method, Evidence evidence)
    {
        if (method.IsStatic || method.IsVirtual || method.IsAbstract || method.Parameters.Count != 0 || method.GenericParameters.Count != 0
            || method.DeclaringType is not { IsValueType: false, GenericParameters.Count: 0 } owner
            || owner.Methods.Any(candidate => candidate.Name == ".cctor")
            || (method.Attributes & MethodAttributes.PinvokeImpl) != 0
            || (method.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.ManagedMask
                | MethodImplAttributes.InternalCall | MethodImplAttributes.Synchronized)) != 0
            || method.UnderlyingPointer == 0 || method.ReturnType is not GenericInstanceTypeAnalysisContext { GenericArguments.Count: 1 } span
            || span.GenericType.FullName is not ("System.Span`1" or "System.ReadOnlySpan`1")
            || span.GenericType.DeclaringAssembly.Name != "mscorlib" || !span.GenericType.IsValueType || !span.GenericType.IsSealed
            || span.GenericType.Methods.Any(candidate => candidate.Name == ".cctor")
            || !span.GenericArguments[0].IsValueType || span.GenericArguments[0].IsEnumType || NativeScalarValueLayout.Width(span.GenericArguments[0]) == null
            || !GenericInstanceFieldLayout.TryCollectFieldsInRange(span, 0, 16, out var layout) || layout.Count != 2
            || layout[0].Offset != 0 || layout[0].Size != 8 || layout[1].Offset != 8 || layout[1].Size != 4
            || layout[0].Field.Name != "_pointer" || layout[1].Field.Name != "_length"
            || layout[1].Field.FieldType.FullName != "System.Int32"
            || evidence.Code(method.UnderlyingPointer, Pattern.Length) is not { } bytes || bytes.Length != Pattern.Length) return null;
        var body = NativeRegisteredExceptionRecovery.Decode(bytes, method.UnderlyingPointer);
        if (!NativeRegisteredExceptionRecovery.Match(body, Template, instruction => instruction.IP == body[12].IP)
            || !evidence.Initializer(body[8].NearBranchTarget) || !evidence.Initializer(body[16].NearBranchTarget)
            || !evidence.Slot(body[7].IPRelativeMemoryAddress) || !evidence.Slot(body[15].IPRelativeMemoryAddress)
            || Guard(body[3].IPRelativeMemoryAddress) is not { } first || Guard(body[11].IPRelativeMemoryAddress) is not { } second
            || body[10].IPRelativeMemoryAddress != body[3].IPRelativeMemoryAddress
            || body[18].IPRelativeMemoryAddress != body[11].IPRelativeMemoryAddress
            || evidence.InitializedSlots(body[3].IPRelativeMemoryAddress)?.Contains(body[7].IPRelativeMemoryAddress) != true
            || evidence.InitializedSlots(body[11].IPRelativeMemoryAddress)?.Contains(body[15].IPRelativeMemoryAddress) != true) return null;
        var fields = owner.Fields.Where(field => !field.IsStatic && (field.Attributes & FieldAttributes.Literal) == 0
            && field.Offset >= 0 && (ulong)field.Offset == body[12].MemoryDisplacement64
            && field.FieldType is SzArrayTypeAnalysisContext array && NativeMethodInfoDispatchRecovery.SameType(array.ElementType, span.GenericArguments[0])).ToArray();
        var constructors = span.GenericType.Methods.Where(candidate => candidate.Name == ".ctor" && !candidate.IsStatic && candidate.IsVoid
            && candidate.Visibility == MethodAttributes.Public && candidate.GenericParameters.Count == 0
            && (candidate.Attributes & MethodAttributes.PinvokeImpl) == 0 && (candidate.ImplAttributes & MethodImplAttributes.Synchronized) == 0
            && candidate.Parameters is [{ ParameterType: SzArrayTypeAnalysisContext array }]
            && array.ElementType == span.GenericType.GenericParameters[0]).ToArray();
        return fields.Length == 1 && constructors.Length == 1
            ? new Plan(fields[0], new ConcreteGenericMethodAnalysisContext(constructors[0], span.GenericArguments, []), first, second) : null;

        FieldAnalysisContext? Guard(ulong address) => evidence.Guard(address) is { IsStatic: true, FieldType.FullName: "System.Byte" } flag
            && flag.DeclaringType.DeclaringAssembly.Name == MetadataInitializationFlagRecovery.AssemblyName ? flag : null;
    }

    private static byte[] Hex(string value) => Enumerable.Range(0, value.Length / 2)
        .Select(index => Convert.ToByte(value.Substring(index * 2, 2), 16)).ToArray();
}

