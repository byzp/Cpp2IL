using System;
using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Metadata.Tables;
using AssetRipper.CIL;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils.AsmResolver;

internal static class NativeScalarStackTypes
{
    private const string Namespace = "Cpp2ILInjected";
    private static readonly ConditionalWeakTable<ModuleDefinition, object> Prepared = new();

    internal static void Prepare(ApplicationAnalysisContext app, Func<MethodDefinition, bool> shouldRecover)
    {
        foreach (var assembly in app.Assemblies)
        {
            if (assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")?.ManifestModule is not { } module) continue;
            foreach (var method in assembly.Types.SelectMany(type => type.Methods))
            {
                if (method.GetExtraData<MethodDefinition>("AsmResolverMethod") is not { } definition
                    || !shouldRecover(definition) || !definition.IsManagedMethodWithBody()) continue;
                var analysisMethod = method;
                OpenGenericSharedMethodAnalysisContext? sharedAdapter = null;
                if (method.UnderlyingPointer == 0)
                {
                    sharedAdapter = OpenGenericBodyResolution.TryCreateAnalysisContext(method);
                    if (sharedAdapter == null) continue;
                    sharedAdapter.EnsureRawBytes();
                    analysisMethod = sharedAdapter;
                }
                try
                {
                    foreach (var size in NativeScalarStackStorage.CollectSizes(analysisMethod)) _ = Get(module, size);
                }
                catch (Exception)
                {
                    // Ordinary body recovery still runs and records the actual
                    // analysis failure. An unexpected size cannot be added to
                    // the already collected metadata tree during serialization.
                    continue;
                }
                finally
                {
                    sharedAdapter?.ReleaseAnalysisData();
                }
            }
            Prepared.GetValue(module, _ => new object());
        }
    }

    internal static TypeDefinition Get(ModuleDefinition module, int size)
    {
        if (size is <= 8 or > 4096) throw new DecompilerException("Invalid scalar stack byte storage size");
        var name = "NativeScalarStackBytes_" + size.ToString("X");
        var existing = module.TopLevelTypes.FirstOrDefault(type => type.Namespace == Namespace && type.Name == name);
        if (existing != null)
        {
            if (existing.ClassLayout?.ClassSize != size || !existing.IsExplicitLayout || existing.Fields.Count != 0
                || existing.BaseType?.FullName != "System.ValueType")
                throw new DecompilerException("Native scalar stack storage type name collision");
            return existing;
        }
        if (Prepared.TryGetValue(module, out _))
            throw new DecompilerException("Native scalar stack storage type was not prepared before metadata serialization");
        var storage = new TypeDefinition(Namespace, name, TypeAttributes.NotPublic | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")) { ClassLayout = new ClassLayout(1, (uint)size) };
        module.TopLevelTypes.Add(storage);
        return storage;
    }
}
