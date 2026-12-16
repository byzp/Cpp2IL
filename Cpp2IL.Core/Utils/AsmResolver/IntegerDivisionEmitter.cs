using System;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Cloning;

namespace Cpp2IL.Core.Utils.AsmResolver;

internal static class IntegerDivisionEmitter
{
    private const string Namespace = "Cpp2ILInjected", Name = "IntegerDivision";
    private static readonly ConditionalWeakTable<ModuleDefinition, TypeDefinition> Installed = new();
    private static readonly Lazy<byte[]> Template = new(() =>
    {
        using var stream = typeof(IntegerDivisionEmitter).Assembly.GetManifestResourceStream("Cpp2IL.Core.RuntimeHelpers.dll")
            ?? throw new InvalidOperationException("Missing integer division helper template");
        using var output = new MemoryStream();
        stream.CopyTo(output);
        return output.ToArray();
    });

    internal static MethodDefinition GetMethod(ModuleDefinition module, bool signed)
    {
        lock (module)
        {
            if (!Installed.TryGetValue(module, out var helper))
            {
                if (module.TopLevelTypes.Any(type => type.Namespace == Namespace && type.Name == Name))
                    throw new DecompilerException("The integer division helper type already exists");
                var template = ModuleDefinition.FromBytes(Template.Value);
                var original = template.TopLevelTypes.Single(type => type.Namespace == Namespace && type.Name == Name);
                var cloner = new MemberCloner(module, context => new CorlibImporter(context));
                cloner.Include(original);
                helper = cloner.Clone().GetClonedMember(original);
                module.TopLevelTypes.Add(helper);
                Installed.Add(module, helper);
            }
            return helper.Methods.Single(method => method.Name == (signed ? "DivideSigned" : "DivideUnsigned"));
        }
    }

    private sealed class CorlibImporter(MemberCloneContext context) : CloneContextAwareReferenceImporter(context)
    {
        protected override ITypeDefOrRef ImportType(TypeReference type)
            => type.Namespace == "System"
                ? TargetModule.CorLibTypeFactory.CorLibScope.CreateTypeReference(type.Namespace,
                    type.Name ?? throw new DecompilerException("Missing runtime helper type name"))
                : base.ImportType(type);
    }
}
