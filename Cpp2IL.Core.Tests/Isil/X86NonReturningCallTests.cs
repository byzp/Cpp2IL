using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Isil;

public class X86NonReturningCallTests
{
    [TestCase("none")]
    [TestCase("nop")]
    [TestCase("return")]
    [TestCase("ordinary instruction")]
    [TestCase("trap")]
    public void AProvenTerminalRaiseDoesNotNeedDiscardedTrapPadding(string padding)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var original = keys.il2cpp_vm_exception_raise;
        try
        {
            keys.il2cpp_vm_exception_raise = 0x3000;
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, []);
            var call = Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x3000);
            call.IP = 0x1000; call.Length = 5;
            var native = new List<Iced.Intel.Instruction> { call };
            if (padding != "none")
            {
                var suffix = Iced.Intel.Instruction.Create(padding switch
                {
                    "return" => Iced.Intel.Code.Retnq,
                    "trap" => Iced.Intel.Code.Int3,
                    _ => Iced.Intel.Code.Nopd,
                });
                if (padding == "ordinary instruction") suffix = Iced.Intel.Instruction.Create(Iced.Intel.Code.Mov_r64_rm64,
                    Iced.Intel.Register.RAX, Iced.Intel.Register.RCX);
                suffix.IP = call.NextIP; suffix.Length = padding == "ordinary instruction" ? 3 : 1;
                native.Add(suffix);
            }
            Assert.That(X86NonReturningCalls.Find(context, native), Is.EquivalentTo(new[] { 0 }));
            var converted = new X86InstructionSet().ConvertMethodInstructions(context, native);
            Assert.That(converted.Single(instruction => instruction.IsCall).IsNonReturning, Is.True);
            call = Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x3500);
            Assert.That(X86NonReturningCalls.Find(context, [call]), Is.Empty, "a terminal call still needs actual non-return evidence");
        }
        finally
        {
            keys.il2cpp_vm_exception_raise = original;
            app.NonReturningFunctionsByAddress.TryRemove(0x3000, out _);
            app.NonReturningFunctionsByAddress.TryRemove(0x3500, out _);
        }
    }

    [TestCase("linear", true)]
    [TestCase("tail", true)]
    [TestCase("conditional", false)]
    [TestCase("return", false)]
    [TestCase("trap", false)]
    [TestCase("cycle", false)]
    [TestCase("indirect", false)]
    public void OnlyAProvenTerminalRaiseOnEveryNormalPathCutsFallThrough(string kind, bool expected)
    {
        var trusted = new HashSet<ulong> { 0x3000 };
        var call = Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x3000);
        var ret = Iced.Intel.Instruction.Create(Iced.Intel.Code.Retnq);
        List<Iced.Intel.Instruction> body = kind switch
        {
            "linear" => [Iced.Intel.Instruction.Create(Iced.Intel.Code.Mov_r64_rm64, Iced.Intel.Register.RAX, Iced.Intel.Register.RCX),
                Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x4000), call],
            "tail" => [Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Jmp_rel32_64, 0x3000)],
            "conditional" => [Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Je_rel32_64, 0x1000), call, ret],
            "return" => [ret, call],
            "trap" => [Iced.Intel.Instruction.Create(Iced.Intel.Code.Int3), call],
            "cycle" => [Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x2000), ret],
            _ => [Iced.Intel.Instruction.Create(Iced.Intel.Code.Call_rm64, Iced.Intel.Register.RAX), call],
        };
        Assert.That(X86NonReturningCalls.Prove(0x2000, trusted, address => address == 0x2000 ? body : [ret]), Is.EqualTo(expected));
    }

    [Test]
    public void TheOriginalCallAndArgumentsRemainWhileDeadCodeLosesItsFalseExit()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Raiser", app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var target = new InjectedMethodAnalysisContext(owner, "Raise", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt32Type]);
        var assembly = new AssemblyDefinition("Raise" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Raise.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Raiser", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var effect = new FieldDefinition("Effect", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Int32); type.Fields.Add(effect);
        var method = new MethodDefinition("Raise", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32])); type.Methods.Add(method); target.PutExtraData("AsmResolverMethod", method);
        method.CilMethodBody = new CilMethodBody(); var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Stsfld, effect);
        var exception = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
        il.Add(CilOpCodes.Ldstr, "original raise"); il.Add(CilOpCodes.Newobj, exception); il.Add(CilOpCodes.Throw);
        var call = new Instruction(1, OpCode.CallVoid, target, new Immediate(42)) { IsNonReturning = true };
        var dead = new Instruction(2, OpCode.ShiftStack, new Immediate(123));
        var context = new InjectedMethodAnalysisContext(owner, "Run", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.ShiftStack, new Immediate(-32)), call, dead, new Instruction(3, OpCode.Return)]) };
        StackAnalyzer.Analyze(context);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Contain(call).And.Not.Contain(dead));
        Assert.That(call.Operands[0], Is.SameAs(target)); Assert.That(((Immediate)call.Operands[1]).Value, Is.EqualTo(42));
        var run = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        type.Methods.Add(run); IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Tests.Raiser")!;
        var failure = Assert.Throws<System.Reflection.TargetInvocationException>(() => loaded.GetMethod("Run")!.Invoke(null, null));
        Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("original raise"));
        Assert.That(loaded.GetField("Effect")!.GetValue(null), Is.EqualTo(42));
    }
}
