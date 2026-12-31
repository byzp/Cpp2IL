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
    [TestCase(false)]
    [TestCase(true)]
    public void ExactClosedValueConstructorRetainsReferenceIdentityAndSideEffects(bool newobj)
    {
        var frameworkName = "System.ValueVisibility" + Guid.NewGuid().ToString("N");
        var frameworkImage = Compile(frameworkName, """
            namespace Tests {
                public static class Trace { public static int Count; public static int TypeCount; }
                internal struct State<T> {
                    public T Value;
                    static State() { Trace.TypeCount++; }
                    internal State(T value) { Value = value; Trace.Count++; }
                    private State(T value, int unused) { Value = value; Trace.Count += 100; }
                }
            }
            """);
        var framework = ModuleDefinition.FromBytes(frameworkImage);
        var state = framework.GetAllTypes().Single(type => type.FullName == "Tests.State`1");
        var constructor = state.Methods.Single(method => method.Name == ".ctor" && method.Signature!.ParameterTypes.Count == 1);
        var callerName = "ValueVisibilityCaller" + Guid.NewGuid().ToString("N");
        var caller = ModuleDefinition.FromBytes(Compile(callerName, "public static class Calls { public static object Run(string value) { return null; } }"));
        var shared = new ModuleDefinition("Access.dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        new AssemblyDefinition("Access", new Version(1, 0, 0, 0)).Modules.Add(shared);
        FrameworkMethodAccessors.AllowAccess(shared, frameworkName);
        FrameworkMethodAccessors.AllowCallerAccess(caller, shared, [frameworkName]);
        var run = caller.GetAllTypes().Single(type => type.Name == "Calls").Methods.Single(method => method.Name == "Run");
        var closed = new GenericInstanceTypeSignature(caller.DefaultImporter.ImportType(state), true, [caller.CorLibTypeFactory.String]);
        var target = new MemberReference(closed.ToTypeDefOrRef(), constructor.Name, caller.DefaultImporter.ImportMethodSignature(constructor.Signature!));
        run.CilMethodBody = new CilMethodBody();
        if (!newobj)
        {
            run.CilMethodBody.LocalVariables.Add(new CilLocalVariable(closed));
            run.CilMethodBody.Instructions.Add(CilOpCodes.Ldloca, run.CilMethodBody.LocalVariables[0]);
        }
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        run.CilMethodBody.Instructions.Add(newobj ? CilOpCodes.Newobj : CilOpCodes.Call, target);
        if (!newobj) run.CilMethodBody.Instructions.Add(CilOpCodes.Ldloc_0);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Box, closed.ToTypeDefOrRef());
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var original = Image(caller);
        CSharpFrameworkTypeVisibility.Restore([caller, framework], []);
        Assert.That(constructor.IsPublic, Is.True);
        Assert.That(state.Methods.Single(method => method.Name == ".ctor" && method != constructor).IsPrivate, Is.True);
        Assert.That(Image(caller), Is.EqualTo(original));
        var directory = Path.Combine(Path.GetTempPath(), "ValueVisibility" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, framework.Name!), Image(framework));
            File.WriteAllBytes(Path.Combine(directory, shared.Name!), Image(shared));
            var resolver = new UniversalAssemblyResolver(caller.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(caller.Name!, new MemoryStream(original));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredAssemblyTypeAliases());
            var tree = decompiler.DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().Where(attribute => attribute.AttributeTarget == "module").ToArray()) attribute.Remove();
            var rebuilt = Compile(callerName, tree.ToString(), [Image(framework), Image(shared)]);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext("ValueVisibility" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedShared = loader.LoadFromStream(new MemoryStream(Image(shared)));
                    var loadedFramework = loader.LoadFromStream(new MemoryStream(frameworkImage));
                    loader.Resolving += (_, assembly) => assembly.Name == frameworkName ? loadedFramework : assembly.Name == shared.Assembly!.Name ? loadedShared : null;
                    var loadedCaller = loader.LoadFromStream(new MemoryStream(image));
                    var record = loadedFramework.GetType("Tests.State`1")!.MakeGenericType(typeof(string));
                    Assert.That(record.GetConstructors(System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Instance).Length, Is.EqualTo(2));
                    var trace = loadedFramework.GetType("Tests.Trace")!;
                    Assert.That(trace.GetField("TypeCount")!.GetValue(null), Is.EqualTo(0));
                    foreach (var value in new[] { null, new string('x', 7), string.Empty })
                    {
                        var observed = loadedCaller.GetType("Calls")!.GetMethod("Run")!.Invoke(null, [value])!;
                        Assert.That(observed.GetType(), Is.SameAs(record));
                        Assert.That(record.GetField("Value")!.GetValue(observed), Is.SameAs(value));
                    }
                    Assert.That(trace.GetField("Count")!.GetValue(null), Is.EqualTo(3));
                    Assert.That(trace.GetField("TypeCount")!.GetValue(null), Is.EqualTo(1));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    [Test]
    public void ReferenceVisibilityPreservesPrivateRuntimeIdentityAndInitializationTiming()
    {
        var frameworkName = "System.VisibilityFixture" + Guid.NewGuid().ToString("N");
        var frameworkImage = Compile(frameworkName, """
            namespace Tests {
                public static class Trace { public static int Count; public static int BoxCount; public static int BoxTypeCount; }
                internal static class Hidden {
                    static Hidden() { Trace.Count++; }
                    public static int Compute(int value) { return unchecked(value + Trace.Count); }
                }
                internal class Outer { internal class Marker { } }
                public static class Factory { public static System.Type Type<T>() => typeof(T); }
                internal class Unused { }
                internal sealed class State<T> {
                    public T Value; public int Tag; public bool Reverse;
                    static State() { Trace.BoxTypeCount++; }
                    internal State(T value, int tag, System.Collections.Generic.IComparer<T> comparer, bool reverse) {
                        Value = value; Tag = tag; Reverse = reverse; Trace.BoxCount++;
                    }
                }
            }
            """);
        var framework = ModuleDefinition.FromBytes(frameworkImage);
        var hidden = framework.GetAllTypes().Single(type => type.FullName == "Tests.Hidden");
        var decoyName = "System.VisibilityDecoy" + Guid.NewGuid().ToString("N");
        var decoyImage = Compile(decoyName, "namespace Tests { internal static class Hidden { } internal class Unused { } }");
        var decoy = ModuleDefinition.FromBytes(decoyImage);
        var callerName = "VisibilityCaller" + Guid.NewGuid().ToString("N");
        var caller = ModuleDefinition.FromBytes(Compile(callerName, "public static class Calls { public static int Run(int value) { return 0; } public static void VoidRun() { } public static System.Type Type() { return null; } public static System.Type TypeGeneric() { return null; } public static System.Type TypeDecoy() { return null; } public static object NewBox(string value, int tag) { return null; } }"));
        var sharedAssembly = new AssemblyDefinition(FrameworkMethodAccessors.AssemblyName, new Version(1, 0, 0, 0));
        var shared = new ModuleDefinition(FrameworkMethodAccessors.AssemblyName + ".dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        sharedAssembly.Modules.Add(shared);
        FrameworkMethodAccessors.AllowAccess(shared, frameworkName);
        FrameworkMethodAccessors.AllowCallerAccess(caller, shared, [frameworkName, decoyName]);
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
        var decoyType = calls.Methods.Single(method => method.Name == "TypeDecoy");
        decoyType.CilMethodBody = new CilMethodBody();
        decoyType.CilMethodBody.Instructions.Add(CilOpCodes.Ldtoken, caller.DefaultImporter.ImportType(decoy.GetAllTypes().Single(type => type.FullName == hidden.FullName)));
        decoyType.CilMethodBody.Instructions.Add(CilOpCodes.Call, caller.DefaultImporter.ImportMethod(typeof(Type).GetMethod("GetTypeFromHandle")!));
        decoyType.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var state = framework.GetAllTypes().Single(type => type.FullName == "Tests.State`1");
        var constructor = state.Methods.Single(method => method.Name == ".ctor");
        Assert.That(constructor.IsAssembly, Is.True);
        var newBox = calls.Methods.Single(method => method.Name == "NewBox");
        newBox.CilMethodBody = new CilMethodBody();
        newBox.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        newBox.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        newBox.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull);
        newBox.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_1);
        newBox.CilMethodBody.Instructions.Add(CilOpCodes.Newobj, new MemberReference(
            new GenericInstanceTypeSignature(caller.DefaultImporter.ImportType(state), false, [caller.CorLibTypeFactory.String]).ToTypeDefOrRef(),
            constructor.Name, caller.DefaultImporter.ImportMethodSignature(constructor.Signature!)));
        newBox.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var original = Image(caller);
        CSharpFrameworkTypeVisibility.Restore([caller, framework, shared, decoy], []);
        Assert.That(hidden.IsPublic, Is.True);
        Assert.That(marker.IsNestedPublic, Is.True);
        Assert.That(constructor.IsPublic, Is.True);
        Assert.That(decoy.GetAllTypes().Single(type => type.FullName == "Tests.Unused").IsNotPublic, Is.True);
        Assert.That(Image(caller), Is.EqualTo(original));
        var directory = Path.Combine(Path.GetTempPath(), "FrameworkVisibility" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, framework.Name!), Image(framework));
            File.WriteAllBytes(Path.Combine(directory, shared.Name!), Image(shared));
            File.WriteAllBytes(Path.Combine(directory, decoy.Name!), Image(decoy));
            var resolver = new UniversalAssemblyResolver(caller.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(caller.Name!, new MemoryStream(original));
            var settings = CsRecoveryOutputFormat.CreateDecompilerSettings(); settings.FileScopedNamespaces = false;
            var decompiler = new CSharpDecompiler(pe, resolver, settings);
            decompiler.AstTransforms.Add(new RecoveredAssemblyTypeAliases());
            var tree = decompiler.DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().Where(attribute => attribute.AttributeTarget == "module").ToArray()) attribute.Remove();
            var source = tree.ToString();
            Assert.That(source, Does.Contain("Tests.Hidden.Compute"));
            Assert.That(source, Does.Contain("extern alias " + CSharpAssemblyAliases.Name(frameworkName)));
            Assert.That(source, Does.Contain("extern alias " + CSharpAssemblyAliases.Name(decoyName)));
            var rebuilt = Compile(callerName, source, [Image(framework), Image(shared), Image(decoy)]);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext("FrameworkVisibility" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedShared = loader.LoadFromStream(new MemoryStream(Image(shared)));
                    var loadedFramework = loader.LoadFromStream(new MemoryStream(frameworkImage));
                    var loadedDecoy = loader.LoadFromStream(new MemoryStream(decoyImage));
                    var loadedCaller = loader.LoadFromStream(new MemoryStream(image));
                    loader.Resolving += (_, assembly) => assembly.Name == frameworkName ? loadedFramework : assembly.Name == sharedAssembly.Name ? loadedShared : assembly.Name == decoyName ? loadedDecoy : null;
                    var hiddenType = loadedFramework.GetType("Tests.Hidden")!;
                    var markerType = loadedFramework.GetType("Tests.Outer+Marker")!;
                    Assert.That(hiddenType.IsNotPublic, Is.True);
                    Assert.That(markerType.IsNestedAssembly, Is.True);
                    var trace = loadedFramework.GetType("Tests.Trace")!.GetField("Count")!;
                    var api = loadedCaller.GetType("Calls")!;
                    Assert.That(api.GetMethod("VoidRun")!.Invoke(null, null), Is.Null);
                    Assert.That(api.GetMethod("Type")!.Invoke(null, null), Is.SameAs(hiddenType));
                    Assert.That(api.GetMethod("TypeGeneric")!.Invoke(null, null), Is.SameAs(markerType.MakeArrayType()));
                    Assert.That(api.GetMethod("TypeDecoy")!.Invoke(null, null), Is.SameAs(loadedDecoy.GetType(hiddenType.FullName!)!));
                    Assert.That(trace.GetValue(null), Is.EqualTo(0));
                    foreach (var value in new[] { int.MinValue, -1, 0, 91, int.MaxValue })
                        Assert.That(api.GetMethod("Run")!.Invoke(null, [value]), Is.EqualTo(unchecked(value + 1)));
                    Assert.That(trace.GetValue(null), Is.EqualTo(1));
                    var boxedType = loadedFramework.GetType("Tests.State`1")!.MakeGenericType(typeof(string));
                    Assert.That(boxedType.GetConstructors(System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic).Single().IsAssembly, Is.True);
                    var traceType = loadedFramework.GetType("Tests.Trace")!;
                    Assert.That(traceType.GetField("BoxTypeCount")!.GetValue(null), Is.EqualTo(0));
                    foreach (var tag in new[] { int.MinValue, 0, int.MaxValue })
                    {
                        var value = new string('x', 3);
                        var box = api.GetMethod("NewBox")!.Invoke(null, [value, tag])!;
                        Assert.That(box.GetType(), Is.SameAs(boxedType));
                        Assert.That(boxedType.GetField("Value")!.GetValue(box), Is.SameAs(value));
                        Assert.That(boxedType.GetField("Tag")!.GetValue(box), Is.EqualTo(tag));
                        Assert.That(boxedType.GetField("Reverse")!.GetValue(box), Is.True);
                    }
                    Assert.That(traceType.GetField("BoxTypeCount")!.GetValue(null), Is.EqualTo(1));
                    Assert.That(traceType.GetField("BoxCount")!.GetValue(null), Is.EqualTo(3));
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
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => CSharpAssemblyAliases.Reference(Path.Combine(runtime, file)))
                .Concat((references ?? []).Select(image => MetadataReference.CreateFromImage(image,
                    MetadataReferenceProperties.Assembly.WithAliases(new[] { "global", CSharpAssemblyAliases.Name(ModuleDefinition.FromBytes(image).Assembly!.Name!) })))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var image = new MemoryStream(); var result = compilation.Emit(image);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return image.ToArray();
    }
}
