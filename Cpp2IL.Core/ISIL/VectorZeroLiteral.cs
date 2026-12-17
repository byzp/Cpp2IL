namespace Cpp2IL.Core.ISIL;

// All 128 bits are known zero, unlike a zero in one scalar lane.
public readonly record struct VectorZeroLiteral : IOperand
{
    public override string ToString() => "zero128";
}
