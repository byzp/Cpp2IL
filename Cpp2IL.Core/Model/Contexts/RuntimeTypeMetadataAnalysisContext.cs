using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Model.Contexts;

/// <summary>
/// A native Il2CppType* from a Type metadata usage. It describes a type but
/// is not the Il2CppClass* from a TypeInfo usage, nor a System.Type object.
/// </summary>
public class RuntimeTypeMetadataAnalysisContext(TypeAnalysisContext representedType, AssemblyAnalysisContext referencedFrom)
    : ReferencedTypeAnalysisContext(referencedFrom)
{
    public TypeAnalysisContext RepresentedType { get; } = representedType;
    public override Il2CppTypeEnum Type => Il2CppTypeEnum.IL2CPP_TYPE_I;
    public override string DefaultName => $"Il2CppType<{RepresentedType.FullName}>";
    public override string DefaultNamespace => "";
    public override bool IsValueType => false;
}
