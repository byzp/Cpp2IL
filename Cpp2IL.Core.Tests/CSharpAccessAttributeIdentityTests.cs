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

public class CSharpAccessAttributeIdentityTests
{
    [Test]
    public void SharedAttributeAvoidsFriendReferenceAmbiguityAndRetainsPrivateFieldAccess()
    {
        var name = "AccessIdentity" + Guid.NewGuid().ToString("N");
        var original = Compile(name, "public class Item { public int Value { get; set; } } public static class Calls { public static int Run(Item item) { return item.Value; } }");
        var caller = ModuleDefinition.FromBytes(original);
        var storage = Reference("Cpp2IL.NativeReferences", caller);
        var shared = Reference(FrameworkMethodAccessors.AssemblyName, caller);
        FrameworkMethodAccessors.AllowAccess(shared, name);
        FrameworkMethodAccessors.AllowCallerAccess(caller, shared, [name]);
        CSharpAutomaticPropertyStorage.Restore([caller, storage, shared], storage, []);
        var friend = storage.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "InternalsVisibleToAttribute");
        storage.Assembly!.CustomAttributes.Add(new CustomAttribute(friend.CreateMemberReference(".ctor",
            MethodSignature.CreateInstance(storage.CorLibTypeFactory.Void, [storage.CorLibTypeFactory.String])),
            new CustomAttributeSignature(new CustomAttributeArgument(storage.CorLibTypeFactory.String, name))));
        var address = storage.GetAllTypes().Single(type => type.FullName == CSharpAutomaticPropertyStorage.HelperType).Methods.Single(method => method.Name!.ToString().StartsWith("Address_", StringComparison.Ordinal));
        var run = caller.GetAllTypes().Single(type => type.Name == "Calls").Methods.Single();
        run.CilMethodBody = new CilMethodBody();
        var il = run.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, caller.DefaultImporter.ImportMethod(address));
        il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, caller.DefaultImporter.ImportMethod(address)); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ret);
        var directory = Path.Combine(Path.GetTempPath(), "AccessIdentity" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, storage.Name!), Image(storage));
            File.WriteAllBytes(Path.Combine(directory, shared.Name!), Image(shared));
            var resolver = new UniversalAssemblyResolver(caller.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(caller.Name!, new MemoryStream(Image(caller)));
            var settings = CsRecoveryOutputFormat.CreateDecompilerSettings(); settings.FileScopedNamespaces = false;
            var tree = new CSharpDecompiler(pe, resolver, settings).DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().Where(attribute => attribute.AttributeTarget == "module").ToArray()) attribute.Remove();
            var source = tree.ToString();
            var before = Compilation(name, source, [Image(storage), Image(shared)]).GetDiagnostics();
            Assert.That(before.Any(diagnostic => diagnostic.Id == "CS0433"), Is.True, string.Join(Environment.NewLine, before));
            CSharpAccessAttributeIdentity.Restore([caller, storage, shared], []);
            Assert.That(storage.GetAllTypes().Any(type => type.FullName == "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute"), Is.False);
            Assert.That(storage.Assembly.CustomAttributes.Any(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute"), Is.True);
            var storageImage = Image(storage); var sharedImage = Image(shared);
            var rebuilt = Compile(name, source, [storageImage, sharedImage]);
            foreach (var image in new[] { Image(caller), rebuilt })
            {
                var loader = new AssemblyLoadContext("AccessIdentity" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedShared = loader.LoadFromStream(new MemoryStream(sharedImage));
                    var loadedStorage = loader.LoadFromStream(new MemoryStream(storageImage));
                    var loadedCaller = loader.LoadFromStream(new MemoryStream(image));
                    loader.Resolving += (_, assembly) => assembly.Name == name ? loadedCaller : assembly.Name == storage.Assembly.Name ? loadedStorage : assembly.Name == shared.Assembly!.Name ? loadedShared : null;
                    var item = Activator.CreateInstance(loadedCaller.GetType("Item")!)!;
                    item.GetType().GetProperty("Value")!.SetValue(item, 91);
                    Assert.That(loadedCaller.GetType("Calls")!.GetMethod("Run")!.Invoke(null, [item]), Is.EqualTo(92));
                    GC.Collect();
                    Assert.That(item.GetType().GetProperty("Value")!.GetValue(item), Is.EqualTo(92));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    private static ModuleDefinition Reference(string name, ModuleDefinition caller)
    {
        var assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
        var module = new ModuleDefinition(name + ".dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        assembly.Modules.Add(module); return module;
    }
    private static byte[] Image(ModuleDefinition module) { using var image = new MemoryStream(); module.Write(image); return image.ToArray(); }
    private static CSharpCompilation Compilation(string name, string source, byte[][]? references = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        return CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)))
                .Concat((references ?? []).Select(image => MetadataReference.CreateFromImage(image))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
    }
    private static byte[] Compile(string name, string source, byte[][]? references = null)
    {
        using var image = new MemoryStream(); var result = Compilation(name, source, references).Emit(image);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return image.ToArray();
    }
}
