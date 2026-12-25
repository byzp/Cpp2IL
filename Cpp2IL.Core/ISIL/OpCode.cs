using Cpp2IL.Core.Analysis;

namespace Cpp2IL.Core.ISIL;

/// <summary>
/// If changing this, also update <see cref="Instruction"/>
/// </summary>
public enum OpCode
{
    /// <summary>Invalid instruction, op 1 is the debug string</summary>
    Invalid,

    /// <summary>Not implemented instruction, op 1 is the debug string</summary>
    NotImplemented,

    /// <summary>
    /// Interrupt, kept for stack analysis
    /// </summary>
    Interrupt,

    /// <summary>
    /// No operation
    /// </summary>
    Nop,

    /// <summary>Moves op 2 into op 1</summary>
    Move,

    /// <summary>A native value whose definition is unavailable: destination, reason. Dead values can be removed; live values require recovery.</summary>
    UnknownValue,

    /// <summary>Writes the low op 4 bits of op 3 into op 2 at bit offset op 5, into op 1. A 32-bit write clears the upper half.</summary>
    IntegerInsert,

    /// <summary>Truncates the scalar float in op 2 (width op 3) to a signed integer (width op 4), preserving the full register bits and x86 integer-indefinite result.</summary>
    FloatToInteger,

    /// <summary>Converts the signed low op 3 bits of op 2 to a floating value of precision op 4 in op 1.</summary>
    IntegerToFloat,

    /// <summary>Converts the scalar floating bits of op 2 from precision op 3 to precision op 4 in op 1.</summary>
    FloatConvert,

    /// <summary>Scalar floating arithmetic: destination, inputs, operation (0 ADD, 1 SUB, 2 MUL, 3 DIV), precision.</summary>
    FloatArithmetic,

    /// <summary>Converts the signed low dword in op 2 to a single-precision value in op 1.</summary>
    Int32ToFloatSingle,

    /// <summary>The low 32 bits of op 2 and op 3 packed, in that order, into a double bit view in op 1.</summary>
    PackFloat32Pair,
    FloatExtract,
    VectorCompose,

    /// <summary>Bitwise floating result: destination, inputs, operation (0 AND, 1 OR, 2 XOR), precision (32 or 64).</summary>
    FloatBitwise,

    /// <summary>Moves the result of phi function into op 1, other operands are inputs</summary>
    Phi,

    /// <summary>Calls a method @ op 1, moves the result into op 2, and the rest are params</summary>
    Call,

    /// <summary>Calls a method @ op 1, the rest are params</summary>
    CallVoid,

    /// <summary>Calls a method @ op 1, the rest are params</summary>
    IndirectCall,

    /// <summary>Returns from the method, op 1 is the value to return (optional)</summary>
    Return,

    /// <summary>Jumps to op 1</summary>
    Jump,

    /// <summary>Jumps to op 1</summary>
    IndirectJump,

    /// <summary><c>If op 2 is true, jumps to op 1</summary>
    ConditionalJump,

    /// <summary>Adds op 1 to stack pointer</summary>
    ShiftStack,

    /// <summary>Adds op 2 and op 3, and moves the result into op 1</summary>
    Add,

    /// <summary>Subtracts op 3 from op 2, and moves the result into op 1</summary>
    Subtract,

    /// <summary>Multiplies op 2 by op 3, and moves the result into op 1</summary>
    Multiply,

    /// <summary>Low bits of an integer product; op 4 is the input width in bits.</summary>
    MultiplyLow,

    /// <summary>High half of the signed product of op 2 and op 3; op 4 is the input width in bits.</summary>
    MultiplyHighSigned,

    /// <summary>High half of the unsigned product of op 2 and op 3; op 4 is the input width in bits.</summary>
    MultiplyHighUnsigned,

    /// <summary>Divides op 2 by op 3, and moves the result into op 1</summary>
    Divide,

    /// <summary>Unsigned quotient of the op 3:op 2 double-width dividend by op 4; op 5 is the word width.</summary>
    DivideWideUnsigned,

    /// <summary>Signed quotient of the op 3:op 2 double-width dividend by op 4; op 5 is the word width.</summary>
    DivideWideSigned,

    /// <summary>Divides op 2 by op 3, and moves the remainder into op 1</summary>
    Modulo,

    /// <summary>Shifts the bits of op 2 left by op 3, and moves the result into op 1</summary>
    ShiftLeft,

    /// <summary>Shifts the bits of op 2 right by op 3, and moves the result into op 1</summary>
    ShiftRight,

    /// <summary>Shifts the bits of op 2 right by op 3, filling with zero, into op 1.</summary>
    ShiftRightUnsigned,

    /// <summary>Bitwise AND on op 2 and op 3, moves the result into op 1</summary>
    And,

    /// <summary>Bitwise OR on op 2 and op 3, moves the result into op 1</summary>
    Or,

    /// <summary>Bitwise XOR on op 2 and op 3, moves the result into op 1</summary>
    Xor,

    /// <summary>Logical not on op 2, moves the result into op 1</summary>
    Not,

    /// <summary>Bitwise not on op 2, moves the result into op 1</summary>
    BitwiseNot,

    /// <summary>Negates op 2, moves the result into op 1</summary>
    Negate,

    /// <summary>Moves 1 into op 1, if op 2 and op 3 are equal</summary>
    CheckEqual,

    /// <summary>Moves 1 into op 1, if op 2 is greater than op 3</summary>
    CheckGreater,

    /// <summary>Moves 1 into op 1, if op 2 is less than op 3</summary>
    CheckLess,

    /// <summary>Moves 1 into op 1, if op 2 and op 3 are not equal</summary>
    CheckNotEqual,

    /// <summary>Moves 1 into op 1, if op 2 is greater than or equal to op 3</summary>
    CheckGreaterOrEqual,

    /// <summary>Moves 1 into op 1, if op 2 is less than or equal to op 3</summary>
    CheckLessOrEqual,

    /// <summary>Flag (op 5) from an integer subtraction of op 2 and op 3; op 4 is the width in bits.</summary>
    IntegerCompareFlag,

    /// <summary>Flag (op 5) from an integer bitwise test of op 2 and op 3; op 4 is the width in bits.</summary>
    IntegerTestFlag,

    /// <summary>Flag (op 5) from an IEEE scalar comparison of op 2 and op 3; op 4 is 32 or 64.</summary>
    FloatCompareFlag,

    /// <summary>
    /// Allocates a new, uninitialized instance of the type described by op 2 and moves it into op 1.
    /// </summary>
    Newobj,

    /// <summary>
    /// Allocates a new array of the type described by op 2, with the length in op 3, into op 1.
    /// </summary>
    NewArr,

    /// <summary>Gets System.Type for the object or type token in op 2, into op 1.</summary>
    GetType,

    /// <summary>Returns the original object in op 3 if it is an instance of the type in op 2; otherwise null.</summary>
    IsInst,

    /// <summary>Preserves a faulting object-header read after a native runtime lookup was resolved.</summary>
    NullCheck,

    /// <summary>Atomically compares and exchanges storage: result, storage, value, comparand, width.</summary>
    CompareExchange,

    /// <summary>Atomic integer OR: result after the update, storage, value, width.</summary>
    AtomicOr,

    /// <summary>A full memory barrier, with no change to the condition flags.</summary>
    MemoryBarrier,

    /// <summary>Runs the static constructor for the known type token at op 1.</summary>
    RunClassConstructor,

    /// <summary>
    /// Boxes the value at op 3 as the type described by op 2, and moves the result into op 1.
    /// </summary>
    Box,

    /// <summary>
    /// Throws a new instance of the exception type described by op 1.
    /// </summary>
    Throw,

    /// <summary>Extracts op 3 bits from op 2 at bit offset op 4 into op 1; op 5 selects sign extension to 64 bits.</summary>
    IntegerExtract,

    /// <summary>Gets the element System.Type of the array type in op 2, into op 1.</summary>
    GetElementType,

    /// <summary>Returns the original object in op 3 when the System.Type in op 2 accepts it; otherwise null.</summary>
    DynamicIsInst,

    /// <summary>Constructs an exception with the proven parameterless constructor in op 2, into op 1.</summary>
    NewException,

    /// <summary>Casts the reference at op 3 to the managed type at op 2 into op 1, throwing InvalidCastException on mismatch.</summary>
    CastClass,

    /// <summary>Unboxes the boxed value type at op 3 to the managed value type at op 2 into op 1 (CIL unbox.any).</summary>
    UnboxAny,

    /// <summary>Scalar floating-point square root: result, source, precision (32 or 64).</summary>
    FloatSqrt,
}
