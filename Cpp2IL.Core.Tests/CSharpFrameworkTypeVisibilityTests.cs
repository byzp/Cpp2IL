using System;
using System.IO;
using System.Linq;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpFrameworkTypeVisibilityTests
{
    [Test]
    public void ReferenceVisibilityPreservesPrivateRuntimeIdentityAndInitializationTiming()
    {
        var frameworkName = "System.VisibilityFixture" + Guid.NewGuid().ToString("N");
        var frameworkImage = Compile(frameworkName, """
            namespace Tests {
                public static class Trace { public static int Count; }
                internal static class Hidden {
                    static Hidden() { Trace.Count++; }
                    public static int Compute(int value) { return unchecked(value + Trace.Count); }
                }
                internal class Outer { internal class Marker { } }
                public static class Factory { public static System.Type Type<T>() => typeof(T); }
            }
            """);
        var framework = ModuleDefinition.FromBytes(frameworkImage);
        var hidden = framework.GetAllTypes().Single(type => type.FullName == "Tests.Hidden");
        var decoy = ModuleDefinition.FromBytes(Compile("System.VisibilityDecoy" + Guid.NewGuid().ToString("N"),
            "namespace Tests { internal static class Hidden { } }"));
        var callerName = "VisibilityCaller" + Guid.NewGuid().ToString("N");
        var caller = ModuleDefinition.FromBytes(Compile(callerName, "public static class Calls { public static int Run(int value) { return 0; } public static System.Type Type() { return null; } public static System.Type TypeGeneric() { return null; } }"));
        var sharedAssembly = new AssemblyDefinition(FrameworkMethodAccessors.AssemblyName, new Version(1, 0, 0, 0));
        var shared = new ModuleDefinition(FrameworkMethodAccessors.AssemblyName + ".dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        sharedAssembly.Modules.Add(shared);
        FrameworkMethodAccessors.AllowAccess(shared, frameworkName);
        FrameworkMethodAccessors.AllowCallerAccess(caller, shared, [frameworkName]);
        var calls = caller.GetAllTypes().Single(type => type.Name == "Calls");
        var run = calls.Methods.Single(method => method.Name == "Run");
        run.CilMethodBody = new CilMethodBody();
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Call, caller.DefaultImporter.ImportMethod(hidden.Methods.Single(method => method.Name == "Compute")));
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var type = calls.Methods.Single(method => method.Name == "Type");
        type.CilMethodBody = new CilMethodBody();
        type.CilMethodBody.Instructions.Add(CilOpCodes.Ldtoken, caller.DefaultImporter.ImportType(hidden));
        type.CilMethodBody.Instructions.Add(CilOpCodes.Call, caller.DefaultImporter.ImportMethod(typeof(Type).GetMethod("GetTypeFromHandle")!));
        type.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var marker = framework.GetAllTypes().Single(type => type.FullName == "Tests.Outer+Marker");
        var factory = framework.GetAllTypes().Single(type => type.FullName == "Tests.Factory").Methods.Single(method => method.Name == "Type");
        var generic = calls.Methods.Single(method => method.Name == "TypeGeneric");
        generic.CilMethodBody = new CilMethodBody();
        generic.CilMethodBody.Instructions.Add(CilOpCodes.Call, new MethodSpecification(caller.DefaultImporter.ImportMethod(factory),
            new GenericInstanceMethodSignature([caller.DefaultImporter.ImportType(marker).ToTypeSignature(false).MakeSzArrayType()])));
        generic.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var original = Image(caller);
        CSharpFrameworkTypeVisibility.Restore([caller, framework, shared, decoy], []);
        Assert.That(hidden.IsPublic, Is.True);
        Assert.That(marker.IsNestedPublic, Is.True);
        Assert.That(decoy.GetAllTypes().Single(type => type.FullName == hidden.FullName).IsNotPublic, Is.True);
        Assert.That(Image(caller), Is.EqualTo(original));
        var directory = Path.Combine(Path.GetTempPath(), "FrameworkVisibility" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, framework.Name!), Image(framework));
            File.WriteAllBytes(Path.Combine(directory, shared.Name!), Image(shared));
            var resolver = new UniversalAssemblyResolver(caller.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(caller.Name!, new MemoryStream(original));
            var settings = CsRecoveryOutputFormat.CreateDecompilerSettings(); settings.FileScopedNamespaces = false;
            var tree = new CSharpDecompiler(pe, resolver, settings).DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().Where(attribute => attribute.AttributeTarget == "module").ToArray()) attribute.Remove();
            var source = tree.ToString();
            Assert.That(source, Does.Contain("Tests.Hidden.Compute"));
            Assert.That(source, Does.Contain("typeof(global::Tests.Hidden)"));
            var rebuilt = Compile(callerName, source, [Image(framework), Image(shared)]);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext("FrameworkVisibility" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedShared = loader.LoadFromStream(new MemoryStream(Image(shared)));
                    var loadedFramework = loader.LoadFromStream(new MemoryStream(frameworkImage));
                    var loadedCaller = loader.LoadFromStream(new MemoryStream(image));
                    loader.Resolving += (_, assembly) => assembly.Name == frameworkName ? loadedFramework : assembly.Name == sharedAssembly.Name ? loadedShared : null;
                    var hiddenType = loadedFramework.GetType("Tests.Hidden")!;
                    var markerType = loadedFramework.GetType("Tests.Outer+Marker")!;
                    Assert.That(hiddenType.IsNotPublic, Is.True);
                    Assert.That(markerType.IsNestedAssembly, Is.True);
                    var trace = loadedFramework.GetType("Tests.Trace")!.GetField("Count")!;
                    var api = loadedCaller.GetType("Calls")!;
                    Assert.That(api.GetMethod("Type")!.Invoke(null, null), Is.SameAs(hiddenType));
                    Assert.That(api.GetMethod("TypeGeneric")!.Invoke(null, null), Is.SameAs(markerType.MakeArrayType()));
                    Assert.That(trace.GetValue(null), Is.EqualTo(0));
                    foreach (var value in new[] { int.MinValue, -1, 0, 91, int.MaxValue })
                        Assert.That(api.GetMethod("Run")!.Invoke(null, [value]), Is.EqualTo(unchecked(value + 1)));
                    Assert.That(trace.GetValue(null), Is.EqualTo(1));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    private static byte[] Image(ModuleDefinition module) { using var image = new MemoryStream(); module.Write(image); return image.ToArray(); }
    private static byte[] Compile(string name, string source, byte[][]? references = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)))
                .Concat((references ?? []).Select(image => MetadataReference.CreateFromImage(image))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var image = new MemoryStream(); var result = compilation.Emit(image);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return image.ToArray();
    }
}
