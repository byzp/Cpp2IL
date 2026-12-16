using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Tests.Analysis;

public class StreamedIntegerDivisionTests
{
    [Test]
    public void StreamingWritesExecutableHelperReferencesPreparedBeforeTheMetadataMemberTree()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.AssembliesByName["Assembly-CSharp"];
        var owner = assembly.InjectType("Tests", "StreamDivision", app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        owner.InjectMethodContext("Run", app.SystemTypes.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static);
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2ILStreamDivision" + Guid.NewGuid().ToString("N"));
        var loader = new AssemblyLoadContext("StreamDivision" + Guid.NewGuid().ToString("N"), true);
        try
        {
            new Output().DoOutput(app, directory);
            var path = Path.Combine(directory, "Assembly-CSharp.dll");
            var module = ModuleDefinition.FromFile(path);
            var helper = module.TopLevelTypes.Single(type => type.FullName == "Cpp2ILInjected.IntegerDivision");
            Assert.That(helper.Methods.Where(method => method.Name == "DivideUnsigned" || method.Name == "DivideSigned")
                .All(method => method.CilMethodBody is { Instructions.Count: > 0 }), Is.True);
            var recovered = loader.LoadFromStream(new MemoryStream(File.ReadAllBytes(path)));
            var run = recovered.GetType("Tests.StreamDivision")!.GetMethod("Run")!;
            Assert.That(run.Invoke(null, null), Is.EqualTo(1UL << 63),
                "The serialized body must call the actual 128/64 division helper");
        }
        finally
        {
            loader.Unload();
            if (Directory.Exists(directory)) Directory.Delete(directory, true);
        }
    }

    private sealed class Output : AsmResolverDllOutputFormatIlRecovery
    {
        protected override void FillMethodBody(MethodDefinition definition, MethodAnalysisContext context)
        {
            if (context.DeclaringType?.FullName != "Tests.StreamDivision")
            {
                FillMethodBodyWithStub(definition);
                return;
            }
            var module = definition.DeclaringModule!;
            var count = module.TopLevelTypes.Count;
            var helper = IntegerDivisionEmitter.GetMethod(module, false);
            Assert.That(module.TopLevelTypes.Count, Is.EqualTo(count), "The streamed callback must not add helper types");
            definition.CilMethodBody = new CilMethodBody();
            var il = definition.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldc_I8, 0L);
            il.Add(CilOpCodes.Ldc_I8, 1L);
            il.Add(CilOpCodes.Ldc_I8, 2L);
            il.Add(CilOpCodes.Ldc_I4, 64);
            il.Add(CilOpCodes.Call, helper);
            il.Add(CilOpCodes.Ret);
        }
    }
}
