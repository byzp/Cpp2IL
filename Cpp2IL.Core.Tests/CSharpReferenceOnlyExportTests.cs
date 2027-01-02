using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using System.Xml.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class CSharpReferenceOnlyExportTests
{
    [Test]
    public void InjectedConstructorBridgeStaysExecutableWhileOriginalProjectRecompiles()
    {
        using var fixture = new Fixture();
        var core = fixture.Core;
        var exception = core.GetAllTypes().Single(type => type.FullName == "System.Exception");
        var constructor = exception.Methods.Single(method => method.Name == ".ctor" && method.Signature!.ParameterTypes.Count == 0);
        var bridge = fixture.Module("Cpp2IL.NativeReferences");
        var helper = fixture.Type(bridge, "ExistingStorage");
        var initialize = new MethodDefinition("Initialize", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(bridge.CorLibTypeFactory.Void, [bridge.DefaultImporter.ImportTypeSignature(exception.ToTypeSignature(false))]));
        helper.Methods.Add(initialize);
        initialize.CilMethodBody = new CilMethodBody();
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Call, bridge.DefaultImporter.ImportMethod(constructor));
        initialize.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        fixture.Save(bridge);
        var original = fixture.Module("ExportCalls");
        var calls = fixture.Type(original, "Calls");
        var seen = new FieldDefinition("Seen", A.FieldAttributes.Public | A.FieldAttributes.Static,
            original.DefaultImporter.ImportTypeSignature(exception.ToTypeSignature(false)));
        calls.Fields.Add(seen);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(original.CorLibTypeFactory.Void, [seen.Signature!.FieldType]));
        calls.Methods.Add(run);
        run.CilMethodBody = new CilMethodBody();
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, seen);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Call, original.DefaultImporter.ImportMethod(initialize));
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        fixture.Save(original);
        var rawBridge = File.ReadAllBytes(Path.Combine(fixture.Input, bridge.Name!));
        CsRecoveryOutputFormat.ExportAssemblies(fixture.Input, fixture.Sources);
        Assert.That(File.ReadAllBytes(Path.Combine(fixture.Input, bridge.Name!)), Is.EqualTo(rawBridge));
        Assert.That(Directory.Exists(Path.Combine(fixture.Sources, "Cpp2IL.NativeReferences")), Is.False);
        Assert.That(XDocument.Load(Path.Combine(fixture.Sources, "Recovered.slnx")).Root!.Elements("Project")
            .Select(element => element.Attribute("Path")!.Value), Is.EqualTo(new[] { "ExportCalls/ExportCalls.csproj" }));
        Assert.That(File.ReadAllText(Path.Combine(fixture.Sources, "source-recovery.tsv")), Does.Contain("Cpp2IL.NativeReferences\tReferenceOnly"));
        var reference = ModuleDefinition.FromFile(Path.Combine(fixture.References, bridge.Name!));
        var retained = reference.GetAllTypes().Single(type => type.Name == "ExistingStorage").Methods.Single();
        Assert.That(retained.CilMethodBody!.Instructions.Select(instruction => instruction.OpCode),
            Is.EqualTo(new[] { CilOpCodes.Ldarg_0, CilOpCodes.Call, CilOpCodes.Ret }));
        Assert.That(retained.CilMethodBody.Instructions[1].Operand, Is.InstanceOf<IMethodDescriptor>().With.Property("Name").EqualTo(".ctor"));
        var rebuilt = fixture.Compile("ExportCalls");
        var bridgeImage = File.ReadAllBytes(Path.Combine(fixture.References, bridge.Name!));
        foreach (var state in new[] { "uninitialized", "initialized", "null" })
        {
            var results = new System.Collections.Generic.List<(Type? Failure, string? Message, int HResult)>();
            foreach (var image in new[] { File.ReadAllBytes(Path.Combine(fixture.Input, original.Name!)), rebuilt })
            {
                var loader = new AssemblyLoadContext("ReferenceExport" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedBridge = loader.LoadFromStream(new MemoryStream(bridgeImage));
                    loader.Resolving += (_, name) => name.Name == "Cpp2IL.NativeReferences" ? loadedBridge : null;
                    var api = loader.LoadFromStream(new MemoryStream(image)).GetType("Tests.Calls")!;
                    Exception? receiver = state == "null" ? null : state == "initialized" ? new Exception("old")
                        : (Exception)RuntimeHelpers.GetUninitializedObject(typeof(Exception));
                    Exception? failure = null;
                    try { api.GetMethod("Run")!.Invoke(null, [receiver]); }
                    catch (TargetInvocationException error) { failure = error.InnerException; }
                    Assert.That(api.GetField("Seen")!.GetValue(null), Is.SameAs(receiver));
                    results.Add((failure?.GetType(), receiver?.Message, receiver?.HResult ?? 0));
                }
                finally { loader.Unload(); }
            }
            Assert.That(results[1], Is.EqualTo(results[0]), state);
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void LargeTypesKeepUnnamedParametersBoundInGeneratedSource(bool large)
    {
        using var fixture = new Fixture();
        var module = fixture.Module("UnnamedCalls");
        var owner = fixture.Type(module, "Calls");
        var count = large ? 502 : 1;
        for (var index = 0; index < count; index++)
        {
            var method = new MethodDefinition("Add" + index, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
            owner.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Add);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        fixture.Save(module);
        CsRecoveryOutputFormat.ExportAssemblies(fixture.Input, fixture.Sources);
        var rebuilt = fixture.Compile("UnnamedCalls");
        var loaded = Assembly.Load(rebuilt);
        Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Add0")!.Invoke(null, [11, 23]), Is.EqualTo(34));
        Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Add" + (count - 1))!.Invoke(null, [-13, 7]), Is.EqualTo(-6));
    }

    private sealed class Fixture : IDisposable
    {
        private readonly string root = Path.Combine(Path.GetTempPath(), "cpp2il-reference-export-" + Guid.NewGuid().ToString("N"));
        internal string Input => Path.Combine(root, "Assemblies");
        internal string Sources => Path.Combine(root, "CSharp");
        internal string References => Path.Combine(root, "References");
        internal readonly ModuleDefinition Core;

        internal Fixture()
        {
            Directory.CreateDirectory(Input);
            using var stream = typeof(CSharpMetadataRestorer).Assembly.GetManifestResourceStream("Cpp2IL.Core.Framework.mscorlib.dll")!;
            Core = ModuleDefinition.FromStream(stream);
            Core.Name = "mscorlib.dll";
            foreach (var method in Core.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.CilMethodBody != null))
            {
                method.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = false, MaxStack = 1 };
                method.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull);
                method.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
            }
            Core.Write(Path.Combine(Input, "mscorlib.dll"));
        }

        internal ModuleDefinition Module(string name)
        {
            var module = new ModuleDefinition(name + ".dll", new AssemblyReference(Core.Assembly!));
            new AssemblyDefinition(name, new Version(1, 0, 0, 0)).Modules.Add(module);
            return module;
        }

        internal TypeDefinition Type(ModuleDefinition module, string name)
        {
            var type = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
                module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(type);
            return type;
        }

        internal void Save(ModuleDefinition module) => module.Write(Path.Combine(Input, module.Name!));

        internal byte[] Compile(string name)
        {
            var trees = Directory.GetFiles(Path.Combine(Sources, name), "*.cs", SearchOption.AllDirectories)
                .Select(path => CSharpSyntaxTree.ParseText(File.ReadAllText(path), path: path));
            var references = Directory.GetFiles(References, "*.dll").Where(path => Path.GetFileNameWithoutExtension(path) != name)
                .Select(CSharpAssemblyAliases.Reference);
            var compilation = CSharpCompilation.Create(name, trees, references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true,
                    assemblyIdentityComparer: DesktopAssemblyIdentityComparer.Default));
            using var output = new MemoryStream();
            var result = compilation.Emit(output);
            Assert.That(result.Success, Is.True, string.Join('\n', result.Diagnostics));
            return output.ToArray();
        }

        public void Dispose() => Directory.Delete(root, true);
    }
}
