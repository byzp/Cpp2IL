using System;
using System.Text;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

/// <summary>
/// Memory operand in the format of [base+addend+index*scale]
/// </summary>
public struct MemoryOperand(IOperand? baseRegister = null, IOperand? indexRegister = null, long addend = 0, int scale = 0) : IOperand
{
    public IOperand? Base = baseRegister;
    public IOperand? Index = indexRegister;
    public long Addend = addend;
    public int Scale = scale;

    // Actual native access width and interpretation. Zero means the operand
    // was synthesized and its managed referent supplies the storage type.
    public int WidthBits;
    public int RequiredAlignment;
    public bool IsFloatingPoint;
    public bool SignExtend;
    public bool ClearUpper32;

    // A bounded byte access inside an addressable, reference-free local.
    // Base denotes the storage itself rather than a pointer held in that local.
    public bool IsLocalStorage;

    // Native copy recovery proved a complete managed value at this address.
    // Offset zero denotes that value, rather than its first instance field.
    public bool IsWholeValue;

    // A proved reference-free value view of the same local storage. Its
    // managed address preserves identity with other views of that storage.
    internal TypeAnalysisContext? ValueViewType;

    public bool IsConstant => Base == null && Index == null && Scale == 0;

    public override string ToString()
    {
        var sb = new StringBuilder("[");
        var needsPlus = false;

        if (Base != null)
        {
            sb.Append(Base);
            needsPlus = true;
        }

        if (Addend != 0)
        {
            if (needsPlus || Addend < 0)
                sb.Append(Addend > 0 ? '+' : '-');
            sb.Append($"{Math.Abs(Addend):X}");
            needsPlus = true;
        }

        if (Index != null)
        {
            if (needsPlus)
                sb.Append('+');
            sb.Append(Index);

            if (Scale > 1)
            {
                sb.Append('*');
                sb.Append(Scale);
            }
        }

        sb.Append(']');
        return sb.ToString();
    }
}
