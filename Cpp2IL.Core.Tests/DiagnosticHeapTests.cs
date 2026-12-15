using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests;

public class DiagnosticHeapTests
{
    [Test]
    public void ManyRecoveryIssuesCannotCorruptOriginalStringLiterals()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Unrecovered", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(Enumerable.Range(0, 60000)
                .Select(i => new Instruction(i, OpCode.NotImplemented, new StringLiteral($"native instruction {i:D6} " + new string('x', 250))))
                .Append(new Instruction(60000, OpCode.Return)).ToList()),
        };
        var assembly = new AssemblyDefinition("DiagnosticHeap" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Literals", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var unrecovered = new MethodDefinition("Unrecovered", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        type.Methods.Add(unrecovered);
        IlGenerator.GenerateIl(context, unrecovered);
        var issues = context.GetExtraData<string[]>("IlGenerationIssues")!;
        Assert.That(issues, Has.Length.EqualTo(60000));
        Assert.That(issues[59999], Does.Contain("059999"));
        Assert.That(issues[59999], Does.Contain(new string('x', 250)), "full native diagnostics remain available for the sidecar report");
        Assert.That(unrecovered.CilMethodBody!.Instructions.Where(i => i.OpCode == CilOpCodes.Ldstr).Select(i => i.Operand).Distinct().Count(), Is.EqualTo(1));

        // The original literal is deliberately added AFTER enough diagnostics
        // to exceed the 24-bit #US token range under the former implementation.
        const string original = "原始文本 / original literal 🧩\nsecond line";
        var getter = new MethodDefinition("GetText", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.String));
        type.Methods.Add(getter);
        getter.CilMethodBody = new CilMethodBody();
        getter.CilMethodBody.Instructions.Add(CilOpCodes.Ldstr, original);
        getter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var image = module.ToPEImage(new ManagedPEImageBuilder());
        Assert.That(image.DotNetDirectory!.Metadata!.GetStream<UserStringsStream>()!.GetPhysicalSize(), Is.LessThan(0x1000000));
        using var output = new MemoryStream();
        assembly.WriteManifest(output);
        var loaded = System.Reflection.Assembly.Load(output.ToArray()).GetType("Tests.Literals")!;
        Assert.That(loaded.GetMethod("GetText")!.Invoke(null, null), Is.EqualTo(original));
    }
}
