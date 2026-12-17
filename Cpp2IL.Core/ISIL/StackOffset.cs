namespace Cpp2IL.Core.ISIL;

public struct StackOffset(int offset) : IOperand
{
    public int Offset = offset;
    public int WidthBits;
    public int RequiredAlignment;
    public bool IsFloatingPoint;
    public bool SignExtend;
    public bool ClearUpper32;

    public override string ToString() => $"stack[{(Offset < 0 ? ("-" + (-Offset).ToString("X")) : Offset.ToString("X"))}]";
}
