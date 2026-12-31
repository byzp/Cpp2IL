using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;

namespace Cpp2IL.Core.Utils;

// Source callers can see internal reference types through friend attributes.
// Use the shared public access marker so an internal copy in another reference
// image cannot make the same C# attribute name ambiguous.
internal static class CSharpAccessAttributeIdentity
{
    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, List<string> report)
    {
        const string name = "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute";
        var storage = modules.SingleOrDefault(module => module.Assembly!.Name == "Cpp2IL.NativeReferences");
        var shared = modules.SingleOrDefault(module => module.Assembly!.Name == "System.Cpp2IL.FrameworkMethods")?
            .GetAllTypes().SingleOrDefault(type => type.FullName == name);
        var local = storage?.GetAllTypes().SingleOrDefault(type => type.FullName == name);
        if (local == null || shared is not { IsPublic: true }) return;
        var constructor = shared.Methods.Single(method => method.Name == ".ctor" && method.Signature!.ParameterTypes.Count == 1
            && method.Signature.ParameterTypes[0].FullName == "System.String");
        var changed = 0;
        foreach (var module in modules)
        foreach (var attribute in module.Assembly!.CustomAttributes.Concat(module.CustomAttributes))
        {
            if (attribute.Constructor?.DeclaringType is not { FullName: name } owner || Scope(owner) != storage!.Assembly!.Name) continue;
            attribute.Constructor = (ICustomAttributeType)module.DefaultImporter.ImportMethod(constructor);
            changed++;
        }
        storage!.TopLevelTypes.Remove(local);
        report.Add($"{storage.Name}: unified {changed} injected access attributes with the shared reference identity");
    }

    private static string? Scope(ITypeDefOrRef type) => type switch
    {
        TypeDefinition definition => definition.DeclaringModule?.Assembly?.Name,
        TypeReference { Scope: AssemblyReference assembly } => assembly.Name,
        TypeReference { Scope: ITypeDefOrRef parent } => Scope(parent),
        _ => null,
    };
}
