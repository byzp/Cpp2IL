using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Folds operations whose operands have become constant, and applies algebraic identities.
public static class ConstantFolder
{
    public static bool Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!);

    public static bool Run(ISILControlFlowGraph cfg)
    {
        var changed = false;

        foreach (var block in cfg.Blocks)
        foreach (var instruction in block.Instructions)
            changed |= TryFold(instruction);

        return changed;
    }

    private static bool TryFold(Instruction instruction)
    {
        // Full GPR writes ignore the previous value. A dword write also
        // clears the high dword, including when that old value is unavailable.
        if (instruction is { OpCode: OpCode.IntegerInsert,
                Operands: [_, _, Immediate inserted, Immediate { Value: 32 or 64 } width, Immediate { Value: 0 }] })
            return ToConstant(instruction, width.Value == 32 ? unchecked((uint)inserted.Value) : inserted.Value);

        // Integer algebraic identities cannot discard a faulting load, and do
        // not apply to IEEE floating-point arithmetic (e.g. -0.0 + 0.0).
        if (instruction.Operands.Any(DeadCodeEliminator.MayFault))
            return false;

        // A captured native value compared with itself has defined flags,
        // including when its address bits cannot be represented in CLR IL.
        if (instruction is { OpCode: OpCode.IntegerCompareFlag,
                Operands: [_, LocalVariable or Immediate, _, Immediate { Value: 8 or 16 or 32 or 64 }, Immediate selfFlag] }
            && instruction.Operands[1].Equals(instruction.Operands[2])
            && selfFlag.Value is >= (long)IntegerFlag.Zero and <= (long)IntegerFlag.Parity)
            return ToConstant(instruction, selfFlag.Value is (long)IntegerFlag.Zero or (long)IntegerFlag.Parity ? 1 : 0);

        // Fold IntegerTestFlag on two constant immediates (e.g. `test rcx, rcx` where rcx == 0 on all normal paths).
        if (instruction is { OpCode: OpCode.IntegerTestFlag,
                Operands: [_, Immediate testA, Immediate testB, Immediate { Value: 8 or 16 or 32 or 64 } testWidth, Immediate testFlag] }
            && testFlag.Value is >= (long)IntegerFlag.Zero and <= (long)IntegerFlag.Parity)
        {
            var mask = testWidth.Value == 64 ? ulong.MaxValue : (1UL << (int)testWidth.Value) - 1UL;
            var masked = (testA.UnsignedValue & testB.UnsignedValue) & mask;
            var bit = (IntegerFlag)testFlag.Value switch
            {
                IntegerFlag.Zero => masked == 0 ? 1L : 0L,
                IntegerFlag.Sign => ((masked >> ((int)testWidth.Value - 1)) & 1UL) != 0 ? 1L : 0L,
                IntegerFlag.Carry or IntegerFlag.Overflow => 0L,
                IntegerFlag.Parity => (PopCount8((byte)(masked & 0xFF)) & 1) == 0 ? 1L : 0L,
                _ => -1L,
            };
            if (bit >= 0) return ToConstant(instruction, bit);
        }

        if (instruction.Operands.Any(IsFloatingPoint))
            return false;

        if (instruction is { OpCode: OpCode.IntegerExtract,
                Operands: [_, Immediate bits, Immediate { Value: 8 or 16 or 32 or 64 } extractedWidth, Immediate offset, Immediate { Value: 0 or 1 } sign] }
            && offset.Value >= 0 && offset.Value + extractedWidth.Value <= 64)
        {
            var value = bits.UnsignedValue >> (int)offset.Value;
            var result = extractedWidth.Value == 64 ? unchecked((long)value) : sign.Value != 0
                ? unchecked((long)(value << (64 - (int)extractedWidth.Value))) >> (64 - (int)extractedWidth.Value)
                : unchecked((long)(value & ((1UL << (int)extractedWidth.Value) - 1)));
            return ToConstant(instruction, result);
        }

        if (instruction is { OpCode: OpCode.IntegerInsert,
                Operands: [_, Immediate previous, Immediate partial, Immediate { Value: 8 or 16 } partialWidth, Immediate partialOffset] }
            && partialOffset.Value >= 0 && partialOffset.Value + partialWidth.Value <= 64)
        {
            var mask = ((1UL << (int)partialWidth.Value) - 1) << (int)partialOffset.Value;
            return ToConstant(instruction, unchecked((long)((previous.UnsignedValue & ~mask)
                | ((partial.UnsignedValue << (int)partialOffset.Value) & mask))));
        }

        // x - 0 cannot borrow or overflow, independently of x's bits. The
        // lifter captures faulting native loads before producing these flags.
        if (instruction is { OpCode: OpCode.IntegerCompareFlag,
                Operands: [_, _, Immediate { Value: 0 }, Immediate { Value: 8 or 16 or 32 or 64 }, Immediate flag] }
            && flag.Value is (long)IntegerFlag.Carry or (long)IntegerFlag.Overflow)
            return ToConstant(instruction, 0);

        // Unary constant folds.
        if (instruction is { OpCode: OpCode.Not, Operands: [_, Immediate n] })
            return ToConstant(instruction, n.Value == 0 ? 1 : 0);
        if (instruction is { OpCode: OpCode.BitwiseNot, Operands: [_, Immediate bn] })
            return ToConstant(instruction, ~bn.Value);
        if (instruction is { OpCode: OpCode.Negate, Operands: [_, Immediate m] })
            return ToConstant(instruction, -m.Value);

        // metadata handles are by definition never null
        if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual }
            && ((instruction.Operands[1] is TypeAnalysisContext && Constant(instruction.Operands[2]) == 0)
                || (instruction.Operands[2] is TypeAnalysisContext && Constant(instruction.Operands[1]) == 0)))
            return ToConstant(instruction, instruction.OpCode == OpCode.CheckEqual ? 0 : 1);

        // Binary constant folds.
        if (BinaryConstants(instruction, out var a, out var b))
        {
            switch (instruction.OpCode)
            {
                case OpCode.CheckEqual: return ToConstant(instruction, a == b ? 1 : 0);
                case OpCode.CheckNotEqual: return ToConstant(instruction, a != b ? 1 : 0);
                case OpCode.CheckLess: return ToConstant(instruction, a < b ? 1 : 0);
                case OpCode.CheckGreater: return ToConstant(instruction, a > b ? 1 : 0);
                case OpCode.CheckLessOrEqual: return ToConstant(instruction, a <= b ? 1 : 0);
                case OpCode.CheckGreaterOrEqual: return ToConstant(instruction, a >= b ? 1 : 0);
                case OpCode.Add: return ToConstant(instruction, unchecked(a + b));
                case OpCode.Subtract: return ToConstant(instruction, unchecked(a - b));
                case OpCode.Multiply: return ToConstant(instruction, unchecked(a * b));
                case OpCode.Divide when b != 0 && !(a == long.MinValue && b == -1): return ToConstant(instruction, a / b);
                case OpCode.Modulo when b != 0 && !(a == long.MinValue && b == -1): return ToConstant(instruction, a % b);
                case OpCode.And: return ToConstant(instruction, a & b);
                case OpCode.Or: return ToConstant(instruction, a | b);
                case OpCode.Xor: return ToConstant(instruction, a ^ b);
                case OpCode.ShiftLeft: return ToConstant(instruction, a << (int)(b & 0x3F));
                case OpCode.ShiftRight: return ToConstant(instruction, a >> (int)(b & 0x3F));
                case OpCode.ShiftRightUnsigned: return ToConstant(instruction, (long)((ulong)a >> (int)(b & 0x3F)));
            }
        }

        // Same-local algebraic identities.
        if (instruction.Operands is [_, LocalVariable leftLocal, LocalVariable rightLocal] && ReferenceEquals(leftLocal, rightLocal))
        {
            switch (instruction.OpCode)
            {
                case OpCode.Xor:
                case OpCode.Subtract:
                    return ToConstant(instruction, 0);
                case OpCode.And:
                case OpCode.Or:
                    return ToMove(instruction, leftLocal);
            }
        }

        // One-constant algebraic identities.
        switch (instruction.OpCode)
        {
            case OpCode.And:
                if (Constant(instruction.Operands[1]) == 0 || Constant(instruction.Operands[2]) == 0)
                    return ToConstant(instruction, 0);
                return BooleanIdentity(instruction, 1) is { } andBool && ToMove(instruction, andBool);
            case OpCode.Or:
            case OpCode.Xor:
            case OpCode.Add:
                return Identity(instruction, 0);
            case OpCode.Multiply:
                if (Constant(instruction.Operands[1]) == 0 || Constant(instruction.Operands[2]) == 0)
                    return ToConstant(instruction, 0);
                return Identity(instruction, 1);
            case OpCode.Subtract:
            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:
                // right identity only: x - 0 / x << 0 / x >> 0 == x, but 0 - x etc. are not
                return Constant(instruction.Operands[2]) == 0 && ToMove(instruction, instruction.Operands[1]);
        }

        return false;
    }

    private static bool IsFloatingPoint(IOperand operand) => operand is FloatLiteral or DoubleLiteral
        or LocalVariable { Type.FullName: "System.Single" or "System.Double" };

    private static int PopCount8(byte b)
    {
        var count = 0;
        for (var x = b; x != 0; x &= (byte)(x - 1)) count++;
        return count;
    }

    // For a commutative op, if one operand is the identity constant, the result is the other operand.
    private static bool Identity(Instruction instruction, long identity)
    {
        if (Constant(instruction.Operands[1]) == identity)
            return ToMove(instruction, instruction.Operands[2]);
        if (Constant(instruction.Operands[2]) == identity)
            return ToMove(instruction, instruction.Operands[1]);
        return false;
    }

    // The boolean operand of `bool & const`, or null if that isn't the shape.
    private static IOperand? BooleanIdentity(Instruction instruction, long constant)
    {
        if (Constant(instruction.Operands[2]) == constant && IsBoolean(instruction.Operands[1]))
            return instruction.Operands[1];
        if (Constant(instruction.Operands[1]) == constant && IsBoolean(instruction.Operands[2]))
            return instruction.Operands[2];
        return null;
    }

    private static bool IsBoolean(IOperand operand) => operand is LocalVariable { Type.FullName: "System.Boolean" };

    private static bool BinaryConstants(Instruction instruction, out long left, out long right)
    {
        (left, right) = (0, 0);

        if (instruction.Operands is [_, Immediate a, Immediate b])
        {
            (left, right) = (a.Value, b.Value);
            return true;
        }

        return false;
    }

    private static long? Constant(IOperand operand) => operand is Immediate immediate ? immediate.Value : null;

    private static bool ToConstant(Instruction instruction, long value)
    {
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(instruction.Operands[0], new Immediate(value));
        return true;
    }

    private static bool ToMove(Instruction instruction, IOperand source)
    {
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(instruction.Operands[0], source);
        return true;
    }
}
