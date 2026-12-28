using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

public abstract class BaseCallingConventionResolver
{
    public static bool IsFloatingPoint(TypeAnalysisContext type)
        => type == type.AppContext.SystemTypes.SystemSingleType || type == type.AppContext.SystemTypes.SystemDoubleType;

    protected static bool IsFloatingPoint(ParameterAnalysisContext par) => IsFloatingPoint(par.ParameterType);

    public abstract Register ReturnRegister(MethodAnalysisContext ctx);

    public abstract bool ReturnsViaHiddenBuffer(MethodAnalysisContext ctx);

    public virtual bool ReturnsViaHiddenBufferInCaller(MethodAnalysisContext ctx, MethodAnalysisContext caller)
        => ReturnsViaHiddenBuffer(ctx);

    public abstract Register? HiddenReturnBufferRegister(MethodAnalysisContext ctx);

    public virtual Register? HiddenReturnBufferRegisterInCaller(MethodAnalysisContext ctx, MethodAnalysisContext caller)
        => HiddenReturnBufferRegister(ctx);

    public abstract IOperand[] ResolveForManaged(MethodAnalysisContext ctx);

    public virtual IOperand[] ResolveForManagedInCaller(MethodAnalysisContext ctx, MethodAnalysisContext caller)
        => ResolveForManaged(ctx);

    // Most architectures keep the same SP at a call and at callee entry.
    // ABIs with a pushed return address override the incoming stack layout.
    public virtual IOperand[] ResolveForManagedAtEntry(MethodAnalysisContext ctx) => ResolveForManaged(ctx);

    protected abstract (string[] Integer, string[] Float) RawRegisters(ApplicationAnalysisContext app);

    /// <summary>
    /// How many argument slots a parameter occupies and which register file each one takes.
    /// One slot per parameter for most ABIs, but a homogeneous float aggregate spans one SIMD
    /// register per element (see <see cref="HomogeneousFloatAggregate"/>). <paramref name="emit"/>
    /// marks the slot that carries the value itself; the extra slots of an aggregate are consumed
    /// without contributing an operand, because a call still has one argument there.
    /// </summary>
    protected virtual void AddParameterSlots(List<(bool IsFloat, bool Emit)> slots, TypeAnalysisContext? type, bool emit)
        => slots.Add((type != null && IsFloatingPoint(type), emit));

    // MSVC style: argument slot n is integer register n or float register n, not both
    protected virtual bool UsesShadowedArgumentSlots(ApplicationAnalysisContext app) => false;

    // false when the return buffer pointer lives outside the argument registers (e.g. arm64 uses x8)
    protected virtual bool HiddenBufferConsumesArgumentSlot => true;

    internal bool HasHiddenBufferArgumentSlot => HiddenBufferConsumesArgumentSlot;

    public IOperand[] ResolveForUnmanaged(ApplicationAnalysisContext app, ulong target)
    {
        // We don't know the callee's signature, so preserve every argument register.

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        return integerRegisters.Concat(floatRegisters).Select(name => (IOperand)new Register(null, name)).ToArray();
    }

    public void AddUnmanagedArguments(Instruction call, ApplicationAnalysisContext app, ulong target)
    {
        var arguments = ResolveForUnmanaged(app, target);
        call.NativeArgumentRegisters = arguments.Cast<Register>().Select(register => register.Name).ToList();
        call.AddOperands(arguments);
    }

    public bool HasRawArgumentLayout(Instruction call, ApplicationAnalysisContext app)
    {
        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);

        var stack = call.NativeStackArgumentOffsets;
        var widths = call.NativeStackArgumentWidths;
        if (stack != null && (!UsesShadowedArgumentSlots(app) || stack.Count == 0
            || stack.Any(offset => offset < 0x20 || offset % 8 != 0)
            || !stack.SequenceEqual(stack.Distinct().OrderBy(offset => offset))
            || widths != null && widths.Count != stack.Count)) return false;
        if (call.Operands.Count != argBase + integerRegisters.Length + floatRegisters.Length + (stack?.Count ?? 0))
            return false;

        // SSA propagation replaces argument registers with copied locals or
        // constants. The lifter's complete ordered identities still describe
        // those values' original ABI slots; their current names do not.
        if (call.NativeArgumentRegisters is { } identities)
            return identities.SequenceEqual(integerRegisters.Concat(floatRegisters));

        for (var i = 0; i < integerRegisters.Length; i++)
            if (RegisterName(call.Operands[argBase + i]) != integerRegisters[i])
                return false;

        for (var i = 0; i < floatRegisters.Length; i++)
            if (RegisterName(call.Operands[argBase + integerRegisters.Length + i]) != floatRegisters[i])
                return false;

        return true;
    }

    internal bool HasManagedArgumentLayout(Instruction call, MethodAnalysisContext resolved)
    {
        if (call.NativeStackArgumentOffsets != null || call.NativeArgumentRegisters is not { } identities || call.Operands.Count != ArgBase(call) + identities.Count)
            return false;
        var count = resolved.Parameters.Count + (resolved.IsStatic ? 0 : 1);
        var expected = ResolveForManaged(resolved);
        if (identities.Count < count || expected.Length < count)
            return false;
        // A native non-use proof may already have removed other slots. The
        // remaining application arguments must match the actual signature in
        // order before its unused trailing operands can be dropped.
        for (var index = 0; index < count; index++)
            if (expected[index] is not Register register || identities[index] != register.Name)
                return false;
        return true;
    }

    internal bool HasCompleteRawArguments(Instruction call, MethodAnalysisContext resolved)
        => HasCompleteRawArgumentsInCaller(call, resolved, null);

    internal bool HasCompleteRawArgumentsInCaller(Instruction call, MethodAnalysisContext resolved, MethodAnalysisContext? caller)
    {
        if (!HasRawArgumentLayout(call, resolved.AppContext)) return false;
        var expected = caller != null ? ResolveForManagedInCaller(resolved, caller) : ResolveForManaged(resolved);
        var defaultBits = resolved.AppContext.Binary.PointerSizeBytes * 8;
        var widths = call.NativeStackArgumentWidths;
        foreach (var argument in expected)
        {
            if (argument is Register) continue;
            if (argument is not StackOffset slot) return false;
            var idx = call.NativeStackArgumentOffsets?.IndexOf(slot.Offset) ?? -1;
            if (idx < 0) return false;
            var capturedBits = widths != null && idx < widths.Count ? widths[idx] : defaultBits;
            var requiredBits = slot.WidthBits > 0 ? slot.WidthBits : defaultBits;
            if (capturedBits < requiredBits) return false;
        }
        return true;
    }

    public void RemapRawArguments(Instruction call, MethodAnalysisContext resolved)
        => RemapRawArgumentsInCaller(call, resolved, null);

    internal void RemapRawArgumentsInCaller(Instruction call, MethodAnalysisContext resolved, MethodAnalysisContext? caller)
    {
        var app = resolved.AppContext;

        if (!HasRawArgumentLayout(call, app))
            return;

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);
        var returnsViaBuf = caller != null ? ReturnsViaHiddenBufferInCaller(resolved, caller) : ReturnsViaHiddenBuffer(resolved);

        var slots = new List<(bool IsFloat, bool Emit)>();
        if (returnsViaBuf && HiddenBufferConsumesArgumentSlot)
            slots.Add((false, false));
        if (!resolved.IsStatic)
            slots.Add((false, true));
        foreach (var parameter in resolved.Parameters)
            AddParameterSlots(slots, parameter.ParameterType, true);
        slots.Add((false, true)); // the MethodInfo argument

        var operands = new List<IOperand>(argBase + slots.Count);
        for (var i = 0; i < argBase; i++)
            operands.Add(call.Operands[i]);

        if (UsesShadowedArgumentSlots(app))
        {
            // A captured stack layout is all-or-nothing for the signature.
            // Missing inputs must remain native rather than truncate the call.
            if (call.NativeStackArgumentOffsets != null && !HasCompleteRawArgumentsInCaller(call, resolved, caller)) return;
            for (var slot = 0; slot < slots.Count; slot++)
                if (slots[slot].Emit)
                {
                    if (slot < integerRegisters.Length)
                        operands.Add(call.Operands[argBase + (slots[slot].IsFloat ? integerRegisters.Length + slot : slot)]);
                    else if (call.NativeStackArgumentOffsets?.IndexOf(0x20 + (slot - integerRegisters.Length) * 8) is >= 0 and var stackIndex)
                        operands.Add(call.Operands[argBase + integerRegisters.Length + floatRegisters.Length + stackIndex]);
                    else break;
                }
        }
        else
        {
            // independent integer/float counters
            var (integer, floating) = (0, 0);

            foreach (var (isFloat, emit) in slots)
            {
                if (isFloat ? floating >= floatRegisters.Length : integer >= integerRegisters.Length)
                    break;

                var operand = call.Operands[argBase + (isFloat ? integerRegisters.Length + floating++ : integer++)];
                if (emit)
                    operands.Add(operand);
            }
        }

        if (app.Binary.PointerSizeBytes == 8 && HiddenBufferConsumesArgumentSlot && returnsViaBuf)
        {
            operands.Add(call.Operands[argBase]);
            call.HasNativeReturnBuffer = true;
        }
        call.SetOperands(operands);
        call.NativeArgumentRegisters = null;
        call.NativeStackArgumentOffsets = null;
        call.NativeStackArgumentWidths = null;
    }

    public void AddNativeReturnBuffer(Instruction call, MethodAnalysisContext target)
    {
        if (target.AppContext.Binary.PointerSizeBytes != 8 || HiddenReturnBufferRegister(target) is not { } register)
            return;
        call.AddOperands([register]);
        call.HasNativeReturnBuffer = true;
    }

    protected static int ArgBase(Instruction call) => call.OpCode is OpCode.CallVoid ? 1 : 2;

    private static string? RegisterName(IOperand operand) => operand switch
    {
        Register register => register.Name,
        LocalVariable { Register.Name: var name } => name,
        _ => null
    };
}
