using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using NativeInstruction = Iced.Intel.Instruction;
using NativeRegister = Iced.Intel.Register;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Analysis;

// A public managed entry can be a complete native MethodInfo dispatcher to an
// inaccessible implementation. Prove both the entire native dispatcher and its
// resolved managed arguments; a matching name or signature alone is insufficient.
internal static class NativePublicMethodForwarders
{
    private sealed record Proof(MethodAnalysisContext? Target);
    private static readonly ConditionalWeakTable<MethodAnalysisContext, Proof> Proven = new();

    internal static MethodAnalysisContext? Find(MethodAnalysisContext target)
    {
        var declaration = target is ConcreteGenericMethodAnalysisContext closed ? closed.BaseMethodContext : target;
        if (target.UnderlyingPointer == 0 || target.DeclaringType is not { IsValueType: false } owner
            || target.Name is ".ctor" or ".cctor" || target.IsAbstract
            || declaration.GenericParameters.Count != 0
            || target.IsVirtual && !target.IsFinal && !owner.IsSealed) return null;
        foreach (var method in declaration.DeclaringType!.Methods)
        {
            if (ReferenceEquals(method, declaration) || method.Visibility != MethodAttributes.Public || method.IsAbstract
                || method.Name.StartsWith(".", StringComparison.Ordinal) || method.IsStatic != target.IsStatic
                || method.IsVirtual && !method.IsFinal && !owner.IsSealed
                || method.Parameters.Count != target.Parameters.Count || method.GenericParameters.Count != declaration.GenericParameters.Count) continue;
            var candidate = target is ConcreteGenericMethodAnalysisContext concrete
                ? RuntimeGenericMethodResolution.Resolve(method, concrete.TypeGenericParameters.ToArray(), concrete.MethodGenericParameters.ToArray()) : method;
            if (candidate == null || candidate.UnderlyingPointer == 0 || !SameSignature(candidate, target)) continue;
            Proof proof;
            lock (candidate) proof = Proven.GetValue(candidate, Prove);
            if (proof.Target != null && SameMethod(proof.Target, target)) return candidate;
        }
        return null;
    }

    private static Proof Prove(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (app.MetadataVersion is < 29 or > 31.1f || app.Binary is not PE { is32Bit: false } pe
            || !pe.IsExceptionHandlerFree(method.UnderlyingPointer)
            || app.InstructionSet.CallingConventionResolver is not { } convention) return new Proof(null);
        var operands = convention.ResolveForManaged(method);
        if (operands.Length == 0 || operands.Any(operand => operand is not ISIL.Register)) return new Proof(null);
        var registers = operands.Cast<ISIL.Register>().Select(operand => Native(operand.Name)).ToArray();
        if (registers.Any(register => register == NativeRegister.None)) return new Proof(null);
        var created = method.ConvertedIsil == null;
        try
        {
            method.EnsureRawBytes();
            var bytes = method.RawBytes.ToArray();
            if (bytes.Length is 0 or > 128 || !pe.TryReadReadOnlyExecutableBytes(method.UnderlyingPointer, bytes.Length, out var immutable)
                || !bytes.SequenceEqual(immutable) || !pe.TryReadReadOnlyUnrelocatedBytes(method.UnderlyingPointer, bytes.Length, out _)) return new Proof(null);
            var instructions = X86Utils.Disassemble(bytes, method.UnderlyingPointer, false).ToArray();
            // No native instruction, including an unused read, may precede or
            // follow this straight-line terminal dispatcher.
            if (!IsMethodInfoDispatcher(instructions, registers.Take(registers.Length - 1).ToArray(), registers[^1])) return new Proof(null);
            method.Analyze(allowLargeMethods: true);
            if (method.AnalysisWarnings.Count != 0 || method.ControlFlowGraph == null) return new Proof(null);
            var body = method.ControlFlowGraph.Instructions.Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
            var calls = body.Where(instruction => instruction.OpCode is OpCode.Call or OpCode.CallVoid).ToArray();
            if (calls is not [var call] || call.Operands.Count == 0 || call.Operands[0] is not MethodAnalysisContext target
                || !IsForwardingGraph(method, target)) return new Proof(null);
            return new Proof(target);
        }
        catch (DecompilerException) { return new Proof(null); }
        finally { if (created) method.ReleaseAnalysisData(); }
    }

    internal static bool IsMethodInfoDispatcher(IReadOnlyList<NativeInstruction> body,
        IReadOnlyList<NativeRegister> arguments, NativeRegister methodInfo)
    {
        if (body.Count != 5 || methodInfo == NativeRegister.None || arguments.Contains(methodInfo)) return false;
        if (!Load(body[0], methodInfo, 0x20, out var klass)
            || !Load(body[1], klass, 0xc0, out var rgctx)
            || body[2].MemoryDisplacement64 > 0x10000 || body[2].MemoryDisplacement64 % 8 != 0
            || !Load(body[2], rgctx, body[2].MemoryDisplacement64, out var calleeInfo)
            || body[3].MemoryDisplacement64 is not (0 or 8)
            || !Load(body[3], calleeInfo, body[3].MemoryDisplacement64, out var entry)
            || body[4].Mnemonic != Mnemonic.Jmp || body[4].Op0Kind != OpKind.Register || body[4].Op0Register != entry
            || body[4].HasLockPrefix || body[4].SegmentPrefix != NativeRegister.None
            || new[] { klass, rgctx, calleeInfo, entry }.Any(arguments.Contains)
            || new[] { klass, rgctx, calleeInfo, entry }.Any(register => register is not
                (NativeRegister.RAX or NativeRegister.RCX or NativeRegister.RDX or NativeRegister.R8 or NativeRegister.R9 or NativeRegister.R10 or NativeRegister.R11))) return false;
        return true;

        static bool Load(NativeInstruction instruction, NativeRegister source, ulong offset, out NativeRegister destination)
        {
            destination = instruction.Op0Register;
            return instruction.Code == Code.Mov_r64_rm64 && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Memory
                && destination.GetSize() == 8 && destination is not (NativeRegister.RSP or NativeRegister.RBP)
                && instruction.MemoryBase == source && instruction.MemoryIndex == NativeRegister.None && instruction.MemoryDisplacement64 == offset
                && !instruction.HasLockPrefix && instruction.SegmentPrefix == NativeRegister.None;
        }
    }

    internal static bool IsForwardingGraph(MethodAnalysisContext method, MethodAnalysisContext target)
    {
        if (method.ControlFlowGraph == null || !SameSignature(method, target)) return false;
        var body = method.ControlFlowGraph.Instructions.Where(instruction => instruction.OpCode != OpCode.Nop).ToArray();
        if (body.Length < 2 || body[^1].OpCode != OpCode.Return || body.Count(instruction => instruction.OpCode == OpCode.Return) != 1) return false;
        var origins = new Dictionary<LocalVariable, int>();
        foreach (var local in method.ParameterLocals)
        {
            if (local.IsThis && !method.IsStatic) origins[local] = -1;
            else if (local.ParameterIndex is { } index && index >= 0 && index < method.Parameters.Count) origins[local] = index;
        }
        Instruction? forwarded = null;
        var results = new HashSet<LocalVariable>();
        foreach (var instruction in body.Take(body.Length - 1))
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] })
            {
                if (origins.TryGetValue(source, out var origin)) { origins[destination] = origin; results.Remove(destination); }
                else if (results.Contains(source)) { results.Add(destination); origins.Remove(destination); }
                else return false;
                continue;
            }
            if (forwarded == null && instruction is { OpCode: OpCode.IntegerExtract,
                    Operands: [LocalVariable extracted, LocalVariable input, Immediate width, Immediate { Value: 0 }, Immediate { Value: 0 or 1 }] }
                && origins.TryGetValue(input, out var parameter) && parameter >= 0
                && Integral(method.Parameters[parameter].ParameterType)
                && NativeScalarValueLayout.Width(method.Parameters[parameter].ParameterType) is { } size && width.Value == size * 8)
            { origins[extracted] = parameter; continue; }
            if (forwarded != null || instruction.OpCode is not (OpCode.Call or OpCode.CallVoid)
                || instruction.HasNativeReturnBuffer || instruction.IsVirtualCall || instruction.IsNonReturning
                || instruction.Operands[0] is not MethodAnalysisContext callee || !SameMethod(callee, target)) return false;
            var index = instruction.OpCode == OpCode.Call ? 2 : 1;
            var count = target.Parameters.Count + (target.IsStatic ? 0 : 1);
            if (instruction.Operands.Count != index + count) return false;
            if (!target.IsStatic && (instruction.Operands[index++] is not LocalVariable receiver || !origins.TryGetValue(receiver, out var receiverOrigin) || receiverOrigin != -1)) return false;
            for (var p = 0; p < target.Parameters.Count; p++)
                if (instruction.Operands[index + p] is not LocalVariable value || !origins.TryGetValue(value, out var origin) || origin != p) return false;
            if (target.IsVoid)
            {
                if (instruction.OpCode != OpCode.CallVoid) return false;
            }
            else
            {
                if (instruction.OpCode != OpCode.Call || instruction.Operands[1] is not LocalVariable result) return false;
                results.Add(result); origins.Remove(result);
            }
            forwarded = instruction;
        }
        return forwarded != null && (target.IsVoid ? body[^1].Operands.Count == 0
            : body[^1].Operands is [LocalVariable returned] && results.Contains(returned));
    }

    private static bool SameSignature(MethodAnalysisContext a, MethodAnalysisContext b) => a.IsStatic == b.IsStatic
        && NativeMethodInfoDispatchRecovery.SameType(a.DeclaringType!, b.DeclaringType!)
        && NativeMethodInfoDispatchRecovery.SameType(a.ReturnType, b.ReturnType) && a.Parameters.Count == b.Parameters.Count
        && a.Parameters.Zip(b.Parameters, (left, right) => NativeMethodInfoDispatchRecovery.SameType(left.ParameterType, right.ParameterType)
            && (left.Attributes & (ParameterAttributes.In | ParameterAttributes.Out)) == (right.Attributes & (ParameterAttributes.In | ParameterAttributes.Out))).All(same => same);

    private static bool SameMethod(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        var da = a is ConcreteGenericMethodAnalysisContext ca ? ca.BaseMethodContext : a;
        var db = b is ConcreteGenericMethodAnalysisContext cb ? cb.BaseMethodContext : b;
        return ReferenceEquals(da, db) && a.UnderlyingPointer != 0 && a.UnderlyingPointer == b.UnderlyingPointer && SameSignature(a, b)
            && (a is not ConcreteGenericMethodAnalysisContext x || b is ConcreteGenericMethodAnalysisContext y
                && x.MethodGenericParameters.Count == y.MethodGenericParameters.Count
                && x.MethodGenericParameters.Zip(y.MethodGenericParameters, NativeMethodInfoDispatchRecovery.SameType).All(same => same));
    }

    private static NativeRegister Native(string name) => name switch
    {
        "rcx" => NativeRegister.RCX, "rdx" => NativeRegister.RDX, "r8" => NativeRegister.R8, "r9" => NativeRegister.R9,
        _ => NativeRegister.None,
    };

    private static bool Integral(TypeAnalysisContext type) => type.IsEnumType || type.FullName is "System.Boolean"
        or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
}
