// #define VERBOSE_LOGGING

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.DotNet.Code;
using AsmResolver;
using AsmResolver.PE.Builder;
using AsmResolver.PE.DotNet.Metadata.Tables;
using AsmResolver.PE.DotNet.Metadata;
using AssetRipper.CIL;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.Metadata;

namespace Cpp2IL.Core.OutputFormats;

public abstract class AsmResolverDllOutputFormat : Cpp2IlOutputFormat
{
    private AssemblyDefinition? MostRecentCorLib { get; set; }
    protected int TotalMethodCount;
    protected int SuccessfulMethodCount;

    private readonly ConcurrentDictionary<ModuleDefinition, object> _stubLocks = new();
    protected virtual bool StreamAssemblyOutput => false;

    //TODO revert this once AsmResolver.CIL stops calling AsmResolver's Importer
    protected void FillMethodBodyWithStub(MethodDefinition methodDefinition)
    {
        if (methodDefinition.DeclaringModule is not { } module)
        {
            methodDefinition.ReplaceMethodBodyWithMinimalImplementation();
            return;
        }

        lock (_stubLocks.GetOrAdd(module, _ => new object()))
            methodDefinition.ReplaceMethodBodyWithMinimalImplementation();
    }

    public sealed override void DoOutput(ApplicationAnalysisContext context, string outputRoot)
    {
        var ret = StreamAssemblyOutput ? PrepareAssemblies(context) : BuildAssemblies(context);

        var start = DateTime.Now;
        Logger.Verbose("Generating PE images...", "DllOutput");

        if (!Directory.Exists(outputRoot))
            Directory.CreateDirectory(outputRoot);

        var streamedMethods = StreamAssemblyOutput ? EnumerateMethodWork(context).ToDictionary(
            pair => pair.Method.GetExtraData<MethodDefinition>("AsmResolverMethod")
                ?? throw new InvalidOperationException($"AsmResolver method not found for {pair.Method.FullName}"), pair => pair) : null;
        WriteAssemblyImages(ret, outputRoot, StreamAssemblyOutput ? assembly =>
        {
            var nativeAssembly = context.Assemblies.Single(a => ReferenceEquals(a.GetExtraData<AssemblyDefinition>("AsmResolverAssembly"), assembly));
            Logger.InfoNewline($"Recovering and writing {nativeAssembly.Name}...", "DllOutput");
        } : null, StreamAssemblyOutput, streamedMethods == null ? null : method =>
        {
            if (streamedMethods.TryGetValue(method, out var pair))
                FillOneMethod(pair.Type, pair.Method);
        });

        using (var diagnostics = new StreamWriter(Path.Combine(outputRoot, "il-generation.tsv")))
        {
            diagnostics.WriteLine("Assembly\tToken\tAddress\tMethod\tUnresolvedInstruction");
            foreach (var assembly in context.Assemblies)
            foreach (var method in assembly.Types.SelectMany(t => t.Methods))
                if (method.GetExtraData<string[]>("IlGenerationIssues") is { } issues)
                    foreach (var issue in issues)
                        diagnostics.WriteLine($"{assembly.Name}\t0x{method.Token:X8}\t0x{method.UnderlyingPointer:X}\t{method.FullNameWithSignature}\t{issue.Replace("\t", " ").Replace("\r", " ").Replace("\n", " ")}");
        }

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        if (TotalMethodCount != 0)
        {
            var percent = Math.Round((SuccessfulMethodCount / (float)TotalMethodCount) * 100);
            Logger.InfoNewline($"Generated IL for {percent}% of analyzed methods ({SuccessfulMethodCount} / {TotalMethodCount}); this includes partial recovery.", "DllOutput");
        }
    }

    internal static void WriteAssemblyImages(IEnumerable<AssemblyDefinition> assemblies, string outputRoot,
        Action<AssemblyDefinition>? fillMethodBodies = null, bool releaseMethodBodies = false,
        Action<MethodDefinition>? fillOneMethod = null)
    {
        Directory.CreateDirectory(outputRoot);
        var builder = new ManagedPEFileBuilder();
        foreach (var assembly in assemblies)
        {
            fillMethodBodies?.Invoke(assembly);
            var module = assembly.ManifestModule!;
            WriteAssemblyImage(module, outputRoot, builder, fillOneMethod, releaseMethodBodies);
            if (releaseMethodBodies && Cpp2IlApi.LowMemoryMode)
                GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: false);
        }
    }

    private static void WriteAssemblyImage(ModuleDefinition module, string outputRoot, ManagedPEFileBuilder builder,
        Action<MethodDefinition>? fillOneMethod, bool releaseMethodBodies)
    {
        var directoryFactory = new DotNetDirectoryFactory();
        if (fillOneMethod != null || releaseMethodBodies)
            directoryFactory.MethodBodySerializer = new StreamingMethodBodySerializer(directoryFactory.MethodBodySerializer,
                fillOneMethod, releaseMethodBodies);
        var image = module.ToPEImage(new ManagedPEImageBuilder(directoryFactory));
        if (image.DotNetDirectory?.Metadata is { } metadata
            && metadata.TryGetStream<UserStringsStream>(out var strings)
            && strings.GetPhysicalSize() > 0x1000000)
            throw new InvalidOperationException($"Cannot write {module.Name}: its #US heap exceeds the 24-bit CIL string token range. Original strings must be preserved without truncation.");
        builder.CreateFile(image).Write(Path.Combine(outputRoot, module.Name!));
    }

    public virtual List<AssemblyDefinition> BuildAssemblies(ApplicationAnalysisContext context)
    {
        var assemblies = PrepareAssemblies(context);
        FillAllMethodBodies(context);
        return assemblies;
    }

    protected virtual List<AssemblyDefinition> PrepareAssemblies(ApplicationAnalysisContext context)
    {
#if VERBOSE_LOGGING
        var asmCount = context.Assemblies.Count;
        var typeCount = context.AllTypes.Count();
        var methodCount = context.AllTypes.SelectMany(t => t.Methods).Count();
        var fieldCount = context.AllTypes.SelectMany(t => t.Fields).Count();
        var propertyCount = context.AllTypes.SelectMany(t => t.Properties).Count();
        var eventCount = context.AllTypes.SelectMany(t => t.Events).Count();
#endif

        //Build the stub assemblies
        var start = DateTime.Now;
#if VERBOSE_LOGGING
        Logger.Verbose($"Building stub assemblies ({asmCount} assemblies, {typeCount} types)...", "DllOutput");
#else
        Logger.Verbose($"Building stub assemblies...", "DllOutput");
#endif
        List<AssemblyDefinition> ret = BuildStubAssemblies(context);
        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        start = DateTime.Now;
        Logger.Verbose("Configuring inheritance and generics...", "DllOutput");

        Parallel.ForEach(context.Assemblies, AsmResolverAssemblyPopulator.ConfigureHierarchy);

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        //Populate them
        start = DateTime.Now;

#if VERBOSE_LOGGING
        Logger.Verbose($"Adding {fieldCount} fields, {methodCount} methods, {propertyCount} properties, and {eventCount} events (in parallel)...", "DllOutput");
#else
        Logger.Verbose($"Adding fields, methods, properties, and events (in parallel)...", "DllOutput");
#endif

        MiscUtils.ExecuteParallel(context.Assemblies, AsmResolverAssemblyPopulator.CopyDataFromIl2CppToManaged);
        MiscUtils.ExecuteParallel(context.Assemblies, AsmResolverAssemblyPopulator.AddExplicitInterfaceImplementations);

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        //Populate custom attributes
        start = DateTime.Now;
        Logger.Verbose("Adding custom attributes to all of the above...", "DllOutput");
        MiscUtils.ExecuteParallel(context.Assemblies, AsmResolverAssemblyPopulator.PopulateCustomAttributes);

        Logger.VerboseNewline($"{(DateTime.Now - start).TotalMilliseconds:F1}ms", "DllOutput");

        return ret;
    }

    protected abstract void FillMethodBody(MethodDefinition methodDefinition, MethodAnalysisContext methodContext);
    
    private static IEnumerable<(TypeAnalysisContext Type, MethodAnalysisContext Method)> EnumerateMethodWork(ApplicationAnalysisContext context)
    {
        foreach (var assembly in context.Assemblies)
            foreach (var type in assembly.Types)
            {
                if (AsmResolverAssemblyPopulator.IsTypeContextModule(type))
                    continue;
                foreach (var method in type.Methods)
                    yield return (type, method);
            }
    }

    private void FillOneMethod(TypeAnalysisContext typeContext, MethodAnalysisContext methodContext)
    {
#if !DEBUG
        try
#endif
        {
            var managedMethod = methodContext.GetExtraData<MethodDefinition>("AsmResolverMethod")
                ?? throw new InvalidOperationException($"AsmResolver method not found for {typeContext.FullName}.{methodContext.Name}");
            FillMethodBody(managedMethod, methodContext);
        }
#if !DEBUG
        catch (Exception error)
        {
            var managedType = typeContext.GetExtraData<TypeDefinition>("AsmResolverType")
                ?? throw new InvalidOperationException($"AsmResolver type not found for {typeContext.FullName}");
            throw new InvalidOperationException($"Failed to process method {methodContext.Name} of type {managedType.FullName} "
                + $"(module {managedType.DeclaringModule?.Name}, declaring type {managedType.DeclaringType?.FullName}) in {typeContext.DeclaringAssembly.Name}", error);
        }
#endif
    }

    private void FillAllMethodBodies(ApplicationAnalysisContext context)
    {
        var work = EnumerateMethodWork(context).ToList();
#if DEBUG
        if (System.Diagnostics.Debugger.IsAttached)
        {
            foreach (var pair in work) FillOneMethod(pair.Type, pair.Method);
            return;
        }
#endif
        Parallel.ForEach(Partitioner.Create(work, true), pair => FillOneMethod(pair.Type, pair.Method));
    }

    // The builder assigns tokens through its live metadata context and retains
    // the serialized segment. No other method needs this CIL object graph.
    private sealed class StreamingMethodBodySerializer(IMethodBodySerializer serializer,
        Action<MethodDefinition>? fillOneMethod, bool releaseMethodBodies) : IMethodBodySerializer
    {
        private int serializedMethods;
        public ISegmentReference SerializeMethodBody(MethodBodySerializationContext context, MethodDefinition method)
        {
            try
            {
                fillOneMethod?.Invoke(method);
                if (method.CilMethodBody is { } body)
                    foreach (var instruction in body.Instructions)
                    {
                        var target = instruction.Operand as MethodDefinition
                            ?? (instruction.Operand as MethodSpecification)?.Method as MethodDefinition;
                        if (target != null && context.TokenProvider.GetOrImportMethodDefinitionToken(target, method).Rid == 0)
                            throw new InvalidOperationException($"Cannot serialize {method.FullName}: method {target.FullName} was not prepared before collecting metadata.");
                    }
                return serializer.SerializeMethodBody(context, method);
            }
            finally
            {
                if (releaseMethodBodies)
                {
                    method.CilMethodBody = null;
                    // Server GC otherwise sizes its temporary heap against the
                    // machine's memory while other processes are using it. Bound
                    // garbage across methods in the explicitly requested mode.
                    if (Cpp2IlApi.LowMemoryMode && ++serializedMethods % 512 == 0)
                        GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: false);
                }
            }
        }
    }

    private List<AssemblyDefinition> BuildStubAssemblies(ApplicationAnalysisContext context)
    {
        var corlib = context.Assemblies.First(a => a.Name == "mscorlib");
        MostRecentCorLib = BuildStubAssembly(corlib, null, null);

        // The runtime info is irrelevant because we're creating our own corlib, but AsmResolver still requires that we specify one.
        var runtimeContext = new RuntimeContext(DotNetRuntimeInfo.NetCoreApp(9, 0), (bool?)null, MostRecentCorLib);
        runtimeContext.AddAssembly(MostRecentCorLib);

        context.PutExtraData("AsmResolverRuntimeContext", runtimeContext);

        var ret = context.Assemblies
            // .AsParallel()
            .Where(a => a.Name != "mscorlib")
            .Select(a => BuildStubAssembly(a, MostRecentCorLib, runtimeContext))
            .ToList();

        ret.Add(MostRecentCorLib);
        return ret;
    }

    private static AssemblyDefinition BuildStubAssembly(AssemblyAnalysisContext assemblyContext, AssemblyDefinition? corLib, RuntimeContext? runtimeContext)
    {
        //Get the name of the assembly (= the name of the DLL without the file extension)
        //Build an AsmResolver assembly from this definition
        var ourAssembly = new AssemblyDefinition(assemblyContext.Name, assemblyContext.Version)
        {
            HashAlgorithm = (AssemblyHashAlgorithm)assemblyContext.HashAlgorithm,
            Attributes = (AssemblyAttributes)assemblyContext.Flags,
            Culture = assemblyContext.Culture,
            PublicKey = assemblyContext.PublicKey,
        };

        //Setting the corlib module allows element types in references to that assembly to be set correctly without us having to manually set them.
        var moduleName = assemblyContext.CleanAssemblyName + ".dll";

        //Use either ourself as corlib, if we are corlib, otherwise the provided one
        var managedModule = new ModuleDefinition(moduleName, corLib is not null ? new(corLib) : null);
        ourAssembly.Modules.Add(managedModule);

        runtimeContext?.AddAssembly(ourAssembly);

        foreach (var il2CppTypeDefinition in assemblyContext.TopLevelTypes)
        {
            if (il2CppTypeDefinition.Name != "<Module>")
                //We skip module because I've never come across an il2cpp assembly with any top-level functions, and it's simpler to skip it as AsmResolver adds one by default.
                managedModule.TopLevelTypes.Add(BuildStubType(il2CppTypeDefinition));
        }

        //We can get issues with consumers of the API if the base type is not set correctly for value types or enums, so we set it here (as early as possible) if we can
        var valueType = assemblyContext.AppContext.SystemTypes.SystemValueTypeType.GetExtraData<TypeDefinition>("AsmResolverType");
        var enumType = assemblyContext.AppContext.SystemTypes.EnumType.GetExtraData<TypeDefinition>("AsmResolverType");
        foreach (var assemblyContextType in assemblyContext.Types)
        {
            if (assemblyContextType.Definition is not { } def || assemblyContextType.GetExtraData<TypeDefinition>("AsmResolverType") is not { } asmResolverType)
                continue;

            if (def.IsValueType)
                asmResolverType.BaseType = valueType;
            else if (def.IsEnumType)
                asmResolverType.BaseType = enumType;
        }

        //Store the managed assembly in the context so we can use it later.
        assemblyContext.PutExtraData("AsmResolverAssembly", ourAssembly);

        return ourAssembly;
    }

    private static TypeDefinition BuildStubType(TypeAnalysisContext typeContext)
    {
        var typeDef = typeContext.Definition;

        //Initialize an empty type definition
        var ret = new TypeDefinition(typeContext.Namespace, typeContext.Name, (TypeAttributes)typeContext.Attributes);

        //Set up its layout
        if (typeDef != null)
            ConfigureTypeSize(typeDef, ret);

        //Create nested types
        foreach (var cppNestedType in typeContext.NestedTypes)
            ret.NestedTypes.Add(BuildStubType(cppNestedType));

        //Associate this asm resolve td with the type context
        typeContext.PutExtraData("AsmResolverType", ret);

        return ret;
    }

    private static void ConfigureTypeSize(Il2CppTypeDefinition il2CppDefinition, TypeDefinition asmResolverDefinition)
    {
        if (!il2CppDefinition.IsValueType || il2CppDefinition.IsEnumType)
            return; // Only structs can have their layout changed

        ushort packingSize = 0;
        var classSize = 0U;
        if (!il2CppDefinition.PackingSizeIsDefault)
            packingSize = (ushort)il2CppDefinition.PackingSize;

        if (!il2CppDefinition.ClassSizeIsDefault)
        {
            if (il2CppDefinition.Size > 1 << 30)
                throw new Exception($"Got invalid size for type {il2CppDefinition}: {il2CppDefinition.RawSizes}");

            if (il2CppDefinition.Size != -1)
                classSize = (uint)il2CppDefinition.Size;
            else
                classSize = 0; //Not sure what this value actually implies but it seems to work
        }

        if (packingSize != 0 || classSize != 0)
            asmResolverDefinition.ClassLayout = new(packingSize, classSize);
    }
}
