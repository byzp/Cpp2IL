using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

public class Instruction : IOperand
{
    public int Index;

    public OpCode OpCode
    {
        get;
        set
        {
            if (field == value)
                return;

            field = value;
            ResetSources();
        }
    }

    private List<IOperand> _operands;

    public OperandList Operands => new(_operands);

    // Exists to clear the return register after a CallVoid, basically.
    public Register? ImplicitDefinition;

    // An unavailable native value belongs to this exact producing call.
    public Instruction? NativeValueProducer;

    // A completely recognized runtime allocator initializes its exact class
    // before returning the object, without invoking an instance constructor.
    public bool NativeAllocatorInitializesClass;

    // Register identities for the guessed native arguments, retained across
    // SSA copies and constant propagation until a real signature is resolved.
    public List<string>? NativeArgumentRegisters;
    // Call-relative Windows x64 stack slots, appended after the raw register
    // operands. Only initialized, unescaped native slots may be captured.
    public List<int>? NativeStackArgumentOffsets;
    // Proven bit-widths (8/16/32/64) matching NativeStackArgumentOffsets 1-to-1
    // (null defaults to 64-bit per slot for backwards compatibility).
    public List<int>? NativeStackArgumentWidths;

    // The last operand is the native hidden return address, after managed
    // arguments and MethodInfo. Keeping it in Operands lets SSA track its value.
    public bool HasNativeReturnBuffer;
    public IOperand? NativeReturnBuffer => HasNativeReturnBuffer ? _operands[^1] : null;

    // A complete inlined operation was proven equivalent to this managed API.
    // Its synthesized call has no native return-address operand. Keep the
    // exact target so later operand rewrites cannot inherit that proof.
    internal MethodAnalysisContext? ManagedCallTarget;

    // A recovered vtable dispatch must remain virtual even when its declaration is known.
    public bool IsVirtualCall;

    // A proven virtual delegate constructor binding whose method pointer was resolved from
    // the target receiver's vtable and must be emitted with dup + ldvirtftn.
    public bool IsVirtualDelegateMethod;

    // The original call is retained; only its impossible normal fall-through is removed.
    public bool IsNonReturning;

    // A proven vtable entry read, whose value can disappear after dispatch resolution.
    public bool IsRuntimeDispatchLookup;

    public bool IsFallThrough => !IsNonReturning &&
        (OpCode switch
        {
            OpCode.Return or OpCode.Jump or OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Throw => false,
            _ => true
        });

    public bool IsCall => OpCode is OpCode.Call or OpCode.CallVoid;

    public bool IsAssignment => Destination != null;

    public OperandList Sources => new(_sources ??= GetSources());
    private List<IOperand>? _sources;

    public OperandList SourcesAndConstants => new(_sourcesAndConstants ??= GetSources(false));
    private List<IOperand>? _sourcesAndConstants;

    public Instruction(int index, OpCode opcode, params List<IOperand> operands)
    {
        Index = index;
        OpCode = opcode;
        _operands = operands;
    }

    [MemberNotNull(nameof(_operands))]
    public void SetOperands(params List<IOperand> operands)
    {
        _operands = operands;
        ResetSources();
    }

    public void SetOperand(int index, IOperand value)
    {
        _operands[index] = value;
        ResetSources();
    }

    public void AddOperands(IEnumerable<IOperand> operands)
    {
        _operands.AddRange(operands);
        ResetSources();
    }

    public void RemoveOperandAt(int index)
    {
        _operands.RemoveAt(index);
        ResetSources();
    }

    public int DestinationOperandIndex =>
        OpCode switch
        {
            OpCode.Move or OpCode.UnknownValue or OpCode.Phi
                or OpCode.IntegerInsert or OpCode.IntegerExtract
                or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.FloatConvert or OpCode.FloatArithmetic
                or OpCode.FloatSqrt or OpCode.Int32ToFloatSingle or OpCode.PackFloat32Pair or OpCode.FloatExtract
                or OpCode.VectorCompose or OpCode.FloatBitwise
                or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.MultiplyLow
                or OpCode.MultiplyHighSigned or OpCode.MultiplyHighUnsigned
                or OpCode.Divide or OpCode.DivideWideUnsigned or OpCode.DivideWideSigned or OpCode.Modulo
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                or OpCode.And or OpCode.Or or OpCode.Xor
                or OpCode.Not or OpCode.BitwiseNot or OpCode.Negate
                or OpCode.CheckEqual or OpCode.CheckGreater or OpCode.CheckLess
                or OpCode.CheckNotEqual or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual
                or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag or OpCode.FloatCompareFlag
                or OpCode.Newobj or OpCode.NewException or OpCode.NewArr or OpCode.Box
                or OpCode.GetType or OpCode.IsInst or OpCode.CastClass or OpCode.UnboxAny
                or OpCode.GetElementType or OpCode.DynamicIsInst or OpCode.CompareExchange or OpCode.AtomicOr
                when _operands.Count > 0 && !IsConstantValue(_operands[0]) => 0,

            OpCode.Call or OpCode.IndirectCall
                when _operands.Count >= 2 && !IsConstantValue(_operands[1]) => 1,

            _ => -1
        };

    public IOperand? Destination
    {
        get => GetOrSetDestination();
        set => GetOrSetDestination(value);
    }

    private IOperand? GetOrSetDestination(IOperand? newDestination = null)
    {
        switch (OpCode)
        {
            case OpCode.Move:
            case OpCode.UnknownValue:
            case OpCode.IntegerInsert:
            case OpCode.IntegerExtract:
            case OpCode.FloatToInteger:
            case OpCode.IntegerToFloat:
            case OpCode.FloatConvert:
            case OpCode.FloatArithmetic:
            case OpCode.FloatSqrt:
            case OpCode.Int32ToFloatSingle:
            case OpCode.PackFloat32Pair:
            case OpCode.FloatExtract:
            case OpCode.VectorCompose:
            case OpCode.FloatBitwise:
            case OpCode.Phi:
            case OpCode.Add:
            case OpCode.Subtract:
            case OpCode.Multiply:
            case OpCode.MultiplyLow:
            case OpCode.MultiplyHighSigned:
            case OpCode.MultiplyHighUnsigned:
            case OpCode.Divide:
            case OpCode.DivideWideUnsigned:
            case OpCode.DivideWideSigned:
            case OpCode.Modulo:
            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:
            case OpCode.And:
            case OpCode.Or:
            case OpCode.Xor:
            case OpCode.Not:
            case OpCode.BitwiseNot:
            case OpCode.Negate:
            case OpCode.CheckEqual:
            case OpCode.CheckGreater:
            case OpCode.CheckLess:
            case OpCode.CheckNotEqual:
            case OpCode.CheckGreaterOrEqual:
            case OpCode.CheckLessOrEqual:
            case OpCode.IntegerCompareFlag:
            case OpCode.IntegerTestFlag:
            case OpCode.FloatCompareFlag:
            case OpCode.Newobj:
            case OpCode.NewException:
            case OpCode.NewArr:
            case OpCode.Box:
            case OpCode.GetType:
            case OpCode.IsInst:
            case OpCode.CastClass:
            case OpCode.UnboxAny:
            case OpCode.GetElementType:
            case OpCode.DynamicIsInst:
            case OpCode.CompareExchange:
            case OpCode.AtomicOr:
                if (newDestination != null)
                    SetOperand(0, newDestination);
                return IsConstantValue(_operands[0]) ? null : _operands[0];

            // A call's operand 0 is the target; its return value is operand 1 (per OpCode.Call).
            // CallVoid has no return value and so has no destination, and a Call may also be emitted
            // without a return-value operand, in which case it likewise has no destination.
            case OpCode.Call:
            case OpCode.IndirectCall:
                if (_operands.Count < 2)
                    return null;
                if (newDestination != null)
                    SetOperand(1, newDestination);
                return IsConstantValue(_operands[1]) ? null : _operands[1];

            default:
                return null;
        }
    }

    private void ResetSources()
    {
        _sources = null;
        _sourcesAndConstants = null;
    }

    private List<IOperand> GetSources(bool constantsOnly = true)
    {
        var sources = OpCode switch
        {
            OpCode.IntegerInsert when _operands is [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] => [_operands[2]],
            OpCode.Move or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.FloatConvert or OpCode.FloatSqrt or OpCode.Int32ToFloatSingle or OpCode.IntegerExtract or OpCode.ConditionalJump
                or OpCode.FloatExtract
                or OpCode.Not or OpCode.BitwiseNot or OpCode.Negate
                or OpCode.Newobj or OpCode.GetType or OpCode.GetElementType
                => [_operands[1]],

            OpCode.ShiftStack when _operands.Count > 0 => [_operands[0]],
            OpCode.NewException => _operands.Skip(1).ToList(),

            OpCode.Box or OpCode.IsInst or OpCode.CastClass or OpCode.UnboxAny => [_operands[2]],
            OpCode.DynamicIsInst => [_operands[1], _operands[2]],
            OpCode.NewArr => [_operands[2]],
            OpCode.NullCheck or OpCode.Throw or OpCode.IndirectJump => [_operands[0]],
            OpCode.RunClassConstructor => [_operands[0]],
            OpCode.CompareExchange => [_operands[1], _operands[2], _operands[3]],
            OpCode.AtomicOr => [_operands[1], _operands[2]],
            OpCode.DivideWideUnsigned or OpCode.DivideWideSigned => [_operands[1], _operands[2], _operands[3]],

            OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.MultiplyLow or OpCode.MultiplyHighSigned or OpCode.MultiplyHighUnsigned
                or OpCode.PackFloat32Pair
                or OpCode.FloatBitwise
                or OpCode.FloatArithmetic
                or OpCode.IntegerInsert or OpCode.IntegerCompareFlag or OpCode.IntegerTestFlag or OpCode.FloatCompareFlag
                or OpCode.Divide or OpCode.Modulo or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                or OpCode.And or OpCode.Or or OpCode.Xor
                => [_operands[2], _operands[1]],

            OpCode.Call => _operands.Skip(2).ToList(),

            // Unlike a direct call, operand 0 is the address being called and so is itself a source.
            OpCode.IndirectCall => _operands.Count > 2
                ? _operands.Skip(2).Prepend(_operands[0]).ToList()
                : _operands.Take(1).ToList(),

            OpCode.CallVoid or OpCode.Phi or OpCode.VectorCompose => _operands.Skip(1).ToList(),
            OpCode.CheckEqual or OpCode.CheckGreater or OpCode.CheckLess
                or OpCode.CheckNotEqual or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual
                => [_operands[1], _operands[2]],

            _ => []
        };

        if (OpCode == OpCode.Return && _operands.Count == 1)
            sources.Add(_operands[0]);

        if (constantsOnly)
            sources = sources.Where(o => !IsConstantValue(o)).ToList();

        return sources;
    }

    public override string ToString()
    {
        if (OpCode == OpCode.Jump && _operands[0] is Immediate jumpTarget)
            return $"{Index} {OpCode} {jumpTarget.Value:X4}";
        if (OpCode == OpCode.ConditionalJump && _operands[0] is Immediate jumpTarget2)
            return $"{Index} {OpCode} {jumpTarget2.Value:X4}, {FormatOperand(_operands[1])}";

        if ((OpCode is OpCode.CallVoid or OpCode.Call) && _operands[0] is Immediate callTarget)
        {
            var remainingOperands = string.Join(", ", _operands.Skip(1).Select(FormatOperand));
            return string.IsNullOrEmpty(remainingOperands)
                ? $"{Index} {OpCode} {callTarget.Value:X4}"
                : $"{Index} {OpCode} {callTarget.Value:X4}, {remainingOperands}";
        }

        var formattedOperands = string.Join(", ", _operands.Select(FormatOperand));
        return string.IsNullOrEmpty(formattedOperands)
            ? $"{Index} {OpCode}"
            : $"{Index} {OpCode} {formattedOperands}";
    }

    private static string FormatOperand(IOperand operand)
    {
        return operand switch
        {
            MethodAnalysisContext method => $"{method.DeclaringType!.Name}.{method.Name}",
            RuntimeMethodInfoAnalysisContext methodInfo => $"methodof({methodInfo.RepresentedMethod.FullName})",
            RuntimeFieldInfoAnalysisContext fieldInfo => $"fieldof({fieldInfo.RepresentedField.DeclaringType.FullName}.{fieldInfo.RepresentedField.Name})",
            TypeAnalysisContext type => $"typeof({type.FullName})",
            Instruction instruction => $"@{instruction.Index}",
            Block block => $"@b{block.ID}",
            _ => operand.ToString()!
        };
    }

    public void ForEachReadLocal<TState>(TState state, Action<LocalVariable, TState> action, bool includeStaticFieldLocals = true)
    {
        var destIndex = Destination is LocalVariable ? DestinationOperandIndex : -1;
        var count = _operands.Count;

        for (var i = 0; i < count; i++)
        {
            if (i == destIndex)
                continue;
            if (i == 1 && OpCode == OpCode.IntegerInsert && _operands is [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }])
                continue;

            ForEachOperandLocal(_operands[i], state, action, includeStaticFieldLocals);
        }
    }

    public void ForEachAllLocal<TState>(TState state, Action<LocalVariable, TState> action, bool includeStaticFieldLocals = true)
    {
        var count = _operands.Count;
        for (var i = 0; i < count; i++)
            ForEachOperandLocal(_operands[i], state, action, includeStaticFieldLocals);
    }

    public static void ForEachOperandLocal<TState>(IOperand operand, TState state, Action<LocalVariable, TState> action, bool includeStaticFieldLocals = true)
    {
        switch (operand)
        {
            case LocalVariable local:
                action(local, state);
                break;
            case MemoryOperand memory:
                if (memory.Base is LocalVariable baseLocal)
                    action(baseLocal, state);
                if (memory.Index is LocalVariable indexLocal)
                    action(indexLocal, state);
                break;
            case FieldReference field when includeStaticFieldLocals || !field.Field.IsStatic:
                if (field.Local != null)
                    action(field.Local, state);
                break;
            case ArrayAccess access:
                action(access.Array, state);
                if (access.Index is LocalVariable arrayIndexLocal)
                    action(arrayIndexLocal, state);
                break;
            case ArrayLength length:
                action(length.Array, state);
                break;
            case AddressOf { Target: { } target }:
                ForEachOperandLocal(target, state, action, includeStaticFieldLocals);
                break;
        }
    }

    public IEnumerable<LocalVariable> EnumerateReadLocals(bool includeStaticFieldLocals = true)
    {
        var destIndex = Destination is LocalVariable ? DestinationOperandIndex : -1;

        for (var i = 0; i < _operands.Count; i++)
        {
            if (i == destIndex)
                continue;

            foreach (var local in EnumerateOperandLocals(_operands[i], includeStaticFieldLocals))
                yield return local;
        }
    }

    public IEnumerable<LocalVariable> EnumerateAllLocals(bool includeStaticFieldLocals = true)
    {
        foreach (var operand in _operands)
        {
            foreach (var local in EnumerateOperandLocals(operand, includeStaticFieldLocals))
                yield return local;
        }
    }

    public static IEnumerable<LocalVariable> EnumerateOperandLocals(IOperand operand, bool includeStaticFieldLocals = true)
    {
        switch (operand)
        {
            case LocalVariable local:
                yield return local;
                break;
            case MemoryOperand memory:
                if (memory.Base is LocalVariable baseLocal)
                    yield return baseLocal;
                if (memory.Index is LocalVariable indexLocal)
                    yield return indexLocal;
                break;
            case FieldReference field when includeStaticFieldLocals || !field.Field.IsStatic:
                if (field.Local != null)
                    yield return field.Local;
                break;
            case ArrayAccess access:
                yield return access.Array;
                if (access.Index is LocalVariable arrayIndexLocal)
                    yield return arrayIndexLocal;
                break;
            case ArrayLength length:
                yield return length.Array;
                break;
            case AddressOf { Target: { } target }:
                foreach (var nested in EnumerateOperandLocals(target, includeStaticFieldLocals))
                    yield return nested;
                break;
        }
    }

    public static bool IsConstantValue(IOperand operand) =>
        operand switch
        {
            Register or StackOffset or LocalVariable => false,
            AddressOf or ArrayAccess or ArrayLength => false,
            MemoryOperand memory => memory.IsConstant,
            _ => true
        };

    // Deliberately not Equals/GetHashCode. Instructions are identity objects: the graph, stack analyzer and
    // IL generator all key sets and dictionaries on the specific instruction instance, and generated
    // instructions (phi copies, for one) are routinely structurally identical to each other.
    public bool IsStructurallyEqualTo(Instruction? other)
    {
        if (ReferenceEquals(this, other))
            return true;

        if (other is null)
            return false;

        if (OpCode != other.OpCode || IsVirtualCall != other.IsVirtualCall || IsVirtualDelegateMethod != other.IsVirtualDelegateMethod || HasNativeReturnBuffer != other.HasNativeReturnBuffer
            || !ReferenceEquals(ManagedCallTarget, other.ManagedCallTarget))
            return false;

        if (Index != other.Index)
            return false;

        if (_operands.Count != other._operands.Count)
            return false;

        for (var i = 0; i < _operands.Count; i++)
        {
            var thisOperand = _operands[i];
            var otherOperand = other._operands[i];

            // Branch targets are compared by index, so a back edge doesn't send us round in circles.
            if (thisOperand is Instruction thisTarget)
            {
                if (otherOperand is not Instruction otherTarget || thisTarget.Index != otherTarget.Index)
                    return false;

                continue;
            }

            if (!thisOperand.Equals(otherOperand))
                return false;
        }

        return true;
    }
}
