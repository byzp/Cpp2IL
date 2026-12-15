using System;
using System.IO;
using System.Linq;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests;

public class StreamedAssemblyOutputTests
{
    [Test]
    public void StreamingReleasesBodiesAndKeepsCrossAssemblyCallsAndOriginalStrings()
    {
        var first = Assembly("StreamFirst" + Guid.NewGuid().ToString("N"));
        var second = Assembly("StreamSecond" + Guid.NewGuid().ToString("N"));
        var firstModule = first.ManifestModule!;
        var secondModule = second.ManifestModule!;
        var firstType = new TypeDefinition("Tests", "First", TypeAttributes.Public, firstModule.CorLibTypeFactory.Object.Type);
        var secondType = new TypeDefinition("Tests", "Second", TypeAttributes.Public, secondModule.CorLibTypeFactory.Object.Type);
        firstModule.TopLevelTypes.Add(firstType); secondModule.TopLevelTypes.Add(secondType);
        var getter = new MethodDefinition("Get", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(firstModule.CorLibTypeFactory.String));
        var identity = new MethodDefinition("Identity", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(secondModule.CorLibTypeFactory.String, [secondModule.CorLibTypeFactory.String]));
        firstType.Methods.Add(getter); secondType.Methods.Add(identity);
        const string original = "真实文本 🧩\noriginal second line";
        var outputRoot = Path.Combine(Path.GetTempPath(), "Cpp2IL-Stream-" + Guid.NewGuid().ToString("N"));
        var fills = 0;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([first, second], outputRoot, assembly =>
            {
                fills++;
                if (ReferenceEquals(assembly, first))
                {
                    Assert.That(identity.CilMethodBody, Is.Null, "later method bodies are not allocated before this image is written");
                    getter.CilMethodBody = new CilMethodBody();
                    getter.CilMethodBody.Instructions.Add(CilOpCodes.Ldstr, original);
                    getter.CilMethodBody.Instructions.Add(CilOpCodes.Call, identity);
                    getter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                }
                else
                {
                    Assert.That(getter.CilMethodBody, Is.Null, "earlier IL has been released while signatures stay available");
                    Assert.That(File.Exists(Path.Combine(outputRoot, firstModule.Name!)), Is.True);
                    identity.CilMethodBody = new CilMethodBody();
                    identity.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                    identity.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                }
            }, releaseMethodBodies: true);
            Assert.That(fills, Is.EqualTo(2));
            Assert.That(getter.CilMethodBody, Is.Null);
            Assert.That(identity.CilMethodBody, Is.Null);
            var loadContext = new AssemblyLoadContext("stream-test", isCollectible: true);
            try
            {
                loadContext.LoadFromAssemblyPath(Path.Combine(outputRoot, secondModule.Name!));
                var loaded = loadContext.LoadFromAssemblyPath(Path.Combine(outputRoot, firstModule.Name!));
                Assert.That(loaded.GetType("Tests.First")!.GetMethod("Get")!.Invoke(null, null), Is.EqualTo(original));
            }
            finally { loadContext.Unload(); }
        }
        finally
        {
            if (Directory.Exists(outputRoot)) Directory.Delete(outputRoot, true);
        }
    }

    [Test]
    public void StreamedRecoveryOutputStillWritesEveryAssemblyAndFullReports()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var outputRoot = Path.Combine(Path.GetTempPath(), "Cpp2IL-Recovery-Stream-" + Guid.NewGuid().ToString("N"));
        try
        {
            new AsmResolverDllOutputFormatIlRecovery().DoOutput(app, outputRoot);
            Assert.That(Directory.GetFiles(outputRoot, "*.dll"), Has.Length.EqualTo(app.Assemblies.Count));
            Assert.That(File.Exists(Path.Combine(outputRoot, "il-generation.tsv")), Is.True);
            Assert.That(app.Assemblies.SelectMany(a => a.Types).SelectMany(t => t.Methods)
                .Select(m => m.GetExtraData<MethodDefinition>("AsmResolverMethod"))
                .Where(m => m != null).All(m => m!.CilMethodBody == null), Is.True);
        }
        finally
        {
            if (Directory.Exists(outputRoot)) Directory.Delete(outputRoot, true);
        }
    }

    private static AssemblyDefinition Assembly(string name)
    {
        var assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
        assembly.Modules.Add(new ModuleDefinition(name + ".dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))));
        return assembly;
    }
}
