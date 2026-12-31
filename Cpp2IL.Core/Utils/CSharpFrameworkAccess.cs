using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Utils;

// Compiler visibility does not change access to the original runtime image.
// Keep the pre-exposure flags while this reference graph is being restored.
internal static class CSharpFrameworkAccess
{
    private sealed class Visibility(bool isPublic)
    {
        internal readonly bool IsPublic = isPublic;
    }

    private static readonly ConditionalWeakTable<TypeDefinition, Visibility> Types = new();
    private static readonly ConditionalWeakTable<MethodDefinition, Visibility> Methods = new();

    internal static void Record(TypeDefinition type)
        => Types.GetValue(type, declaration => new Visibility(declaration.IsPublic || declaration.IsNestedPublic));

    internal static void Record(MethodDefinition method)
        => Methods.GetValue(method, declaration => new Visibility(declaration.IsPublic));

    internal static bool CanInvoke(ModuleDefinition caller, MethodDefinition constructor)
    {
        var visible = Methods.TryGetValue(constructor, out var method) ? method.IsPublic : constructor.IsPublic;
        for (var type = constructor.DeclaringType; type != null && visible; type = type.DeclaringType)
            visible = Types.TryGetValue(type, out var declaration) ? declaration.IsPublic : type.IsPublic || type.IsNestedPublic;
        return visible || HasPermission(caller, constructor.DeclaringModule!.Assembly!.Name!);
    }

    internal static void PreservePermission(ModuleDefinition caller, ModuleDefinition storage, MethodDefinition constructor)
    {
        var assembly = constructor.DeclaringModule!.Assembly!.Name!.ToString();
        if (HasPermission(caller, assembly)) FrameworkMethodAccessors.AllowAccess(storage, assembly);
    }

    private static bool HasPermission(ModuleDefinition caller, string assembly)
    {
        foreach (var attribute in caller.Assembly!.CustomAttributes)
            if (attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute"
                && attribute.Constructor.Signature is { HasThis: true, GenericParameterCount: 0, ParameterTypes: [var parameter] }
                && parameter.ElementType == ElementType.String && attribute.Signature?.FixedArguments is [var value]
                && value.Element?.ToString() == assembly) return true;
        return false;
    }
}
