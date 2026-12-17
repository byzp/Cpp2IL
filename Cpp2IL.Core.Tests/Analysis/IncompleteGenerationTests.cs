using System;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class IncompleteGenerationTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("receiver", "missing receiver")]
    [TestCase("value call", "missing arguments")]
    [TestCase("void call", "missing arguments")]
    [TestCase("return", "missing value")]
    [TestCase("box", "boxing")]
    [TestCase("throw empty", "known exception")]
    [TestCase("throw integer", "known exception")]
    [TestCase("throw string", "known exception")]
    public void UnknownInputsCannotBecomeSuccessfulRecoveryWithDefaultValues(string kind, string error)
    {
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemInt32Type,
            System.Reflection.MethodAttributes.Public | (kind == "receiver" ? 0 : System.Reflection.MethodAttributes.Static),
            kind == "receiver" ? [] : [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt32Type]);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, []);
        Instruction instruction = kind switch
        {
            "receiver" => new(0, OpCode.Call, target, result),
            "value call" => new(0, OpCode.Call, target, result, new Immediate(7)),
            "void call" => new(0, OpCode.CallVoid, target, new Immediate(7)),
            "return" => new(0, OpCode.Return),
            "throw empty" => new(0, OpCode.Throw),
            "throw integer" => new(0, OpCode.Throw, new Immediate(7)),
            "throw string" => new(0, OpCode.Throw, new StringLiteral("unknown exception")),
            _ => new(0, OpCode.Box, result),
        };
        context.ControlFlowGraph = new ISILControlFlowGraph([instruction, new Instruction(1, OpCode.Return, result)]);
        var assembly = new AssemblyDefinition("Incomplete" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Incomplete.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Incomplete", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var targetDefinition = new MethodDefinition("Target", IlAttributes.MethodAttributes.Public | (kind == "receiver" ? 0 : IlAttributes.MethodAttributes.Static),
            kind == "receiver" ? MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32)
                : MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
        owner.Methods.Add(targetDefinition); target.PutExtraData("AsmResolverMethod", targetDefinition);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature()));
        owner.Methods.Add(method);
        Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>().With.Message.Contains(error));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void EveryUnresolvedNativeCallAppearsInTheSemanticRecoveryDiagnostics(bool voidCall)
    {
        const long address = 0x180430990;
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var call = voidCall ? new Instruction(0, OpCode.CallVoid, new Immediate(address))
            : new Instruction(0, OpCode.Call, new Immediate(address), result);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, new Immediate(7))]) };
        var module = new ModuleDefinition("MissingNativeCall.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "MissingNativeCall", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32)); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.EqualTo(new[] { "Method not found @180430990" }));
        Assert.That(method.CilMethodBody!.Instructions.Any(i => Equals(i.Operand, "Unresolved IL generation: see il-generation.tsv")), Is.True);
    }
}
