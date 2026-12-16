using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

internal static class IntegerSignature
{
    internal static int? WidthOf(TypeAnalysisContext type)
    {
        if (type.IsEnumType)
        {
            if (type.EnumUnderlyingType is not { } underlying)
                return null;
            type = underlying;
        }
        return type.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 8,
            "System.Int16" or "System.UInt16" or "System.Char" => 16,
            "System.Int32" or "System.UInt32" => 32,
            _ => null,
        };
    }
}
