using System;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Cloning;

namespace Cpp2IL.Core.Utils.AsmResolver;

internal static class NativeSingleRoundingEmitter
{
    private static readonly ConditionalWeakTable<ModuleDefinition, TypeDefinition> Installed = new();
    private static readonly Lazy<byte[]> Template = new(() =>
    {
        using var stream = typeof(NativeSingleRoundingEmitter).Assembly.GetManifestResourceStream("Cpp2IL.Core.RuntimeHelpers.dll")
            ?? throw new InvalidOperationException("Missing native single rounding helper template");
        using var output = new MemoryStream(); stream.CopyTo(output); return output.ToArray();
    });

    internal static void Prepare(ModuleDefinition module)
    {
        lock (module)
        {
            if (Installed.TryGetValue(module, out _)) return;
            if (module.TopLevelTypes.Any(type => type.FullName == "Cpp2ILInjected.NativeSingleRounding"))
                throw new DecompilerException("The native single rounding helper type already exists");
            var template = ModuleDefinition.FromBytes(Template.Value);
            var original = template.TopLevelTypes.Single(type => type.FullName == "Cpp2ILInjected.NativeSingleRounding");
            var cloner = new MemberCloner(module, context => new CorlibImporter(context)); cloner.Include(original);
            var type = cloner.Clone().GetClonedMember(original); module.TopLevelTypes.Add(type);
            Installed.Add(module, type);
        }
    }

    internal static MethodDefinition GetPrepared(ModuleDefinition module) => GetPrepared(module, "Round");
    internal static MethodDefinition GetPreparedDouble(ModuleDefinition module) => GetPrepared(module, "RoundDouble");
    internal static MethodDefinition GetPreparedInteger(ModuleDefinition module) => GetPrepared(module, "RoundToInt");

    private static MethodDefinition GetPrepared(ModuleDefinition module, string name) => Installed.TryGetValue(module, out var type)
        ? type.Methods.Single(method => method.Name == name)
        : throw new DecompilerException("Native single rounding helper was not prepared before metadata collection");

    private sealed class CorlibImporter(MemberCloneContext context) : CloneContextAwareReferenceImporter(context)
    {
        protected override ITypeDefOrRef ImportType(TypeReference type) => type.Namespace == "System"
            || type.FullName == "System.Runtime.CompilerServices.RuntimeHelpers"
            ? TargetModule.CorLibTypeFactory.CorLibScope.CreateTypeReference(type.Namespace,
                type.Name ?? throw new DecompilerException("Missing native single rounding type name"))
            : base.ImportType(type);
    }
}
