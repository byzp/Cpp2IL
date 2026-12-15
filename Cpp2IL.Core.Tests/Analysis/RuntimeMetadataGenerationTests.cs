using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class RuntimeMetadataGenerationTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("class")]
    [TestCase("type")]
    [TestCase("method")]
    [TestCase("field")]
    [TestCase("storage")]
    [TestCase("rgctx")]
    [TestCase("method rgctx")]
    [TestCase("class token")]
    public void UnrecoveredPointersCannotBecomeSuccessfulZeroOrTypeObjectReturns(string kind)
    {
        var type = app.SystemTypes.SystemObjectType;
        var target = new InjectedMethodAnalysisContext(type, "Target", type, System.Reflection.MethodAttributes.Static, []);
        var field = new InjectedFieldAnalysisContext("Field", type, System.Reflection.FieldAttributes.Static, type);
        IOperand pointer = kind switch
        {
            "class" => new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly),
            "type" => new RuntimeTypeMetadataAnalysisContext(type, type.DeclaringAssembly),
            "method" => new RuntimeMethodInfoAnalysisContext(target, type.DeclaringAssembly),
            "field" => new RuntimeFieldInfoAnalysisContext(field, type.DeclaringAssembly),
            "storage" => new StaticFieldStorageTypeAnalysisContext(type, type.DeclaringAssembly),
            "rgctx" => new RgctxTableTypeAnalysisContext(type, type.DeclaringAssembly),
            "method rgctx" => new MethodRgctxTableTypeAnalysisContext(target, type.DeclaringAssembly),
            _ => type,
        };
        var context = new InjectedMethodAnalysisContext(type, "Run", app.SystemTypes.SystemUIntPtrType, System.Reflection.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return, pointer)]) };
        var assembly = new AssemblyDefinition("Metadata" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Metadata", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature()));
        owner.Methods.Add(method);
        Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>().With.Message.Contains("pointer"));
    }
}
