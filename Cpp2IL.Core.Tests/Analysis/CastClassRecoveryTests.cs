using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Native = Iced.Intel;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class CastClassRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [Test]
    public void InvalidCastRaiserProofMatchesExactBodyAndRejectsMutations()
    {
        const ulong corlib = 0x7000, name = 0x8000, ns = 0x9000, fromNameMsg = 0xB000, raise = 0x3000;
        const ulong fmt = 0x4000, cstr = 0x4100, getEx = 0x4200, raiser = 0x4300;
        var functions = new X86ExceptionHelpers.Functions(
            corlib, new HashSet<ulong>(), new HashSet<ulong>(), new HashSet<ulong>(),
            new HashSet<ulong> { raise }, new HashSet<ulong> { fromNameMsg });

        var body = new List<Native.Instruction>
        {
            Native.Instruction.Create(Native.Code.Sub_rm64_imm8, Native.Register.RSP, 0x48),
            Native.Instruction.Create(Native.Code.Mov_r64_rm64, Native.Register.R8, Native.Register.RDX),
            Native.Instruction.Create(Native.Code.Mov_r64_rm64, Native.Register.RDX, new Native.MemoryOperand(Native.Register.RCX, 0L)),
            Native.Instruction.Create(Native.Code.Mov_r64_rm64, Native.Register.RDX, new Native.MemoryOperand(Native.Register.RDX, 0x40)),
            Native.Instruction.Create(Native.Code.Lea_r64_m, Native.Register.RCX, new Native.MemoryOperand(Native.Register.RSP, 0x20)),
            Native.Instruction.CreateBranch(Native.Code.Call_rel32_64, fmt),
            Native.Instruction.Create(Native.Code.Nopd),
            Native.Instruction.Create(Native.Code.Lea_r64_m, Native.Register.RCX, new Native.MemoryOperand(Native.Register.RSP, 0x20)),
            Native.Instruction.CreateBranch(Native.Code.Call_rel32_64, cstr),
            Native.Instruction.Create(Native.Code.Mov_r64_rm64, Native.Register.RCX, Native.Register.RAX),
            Native.Instruction.CreateBranch(Native.Code.Call_rel32_64, getEx),
            Native.Instruction.Create(Native.Code.Xor_rm32_r32, Native.Register.EDX, Native.Register.EDX),
            Native.Instruction.Create(Native.Code.Mov_r64_rm64, Native.Register.RCX, Native.Register.RAX),
            Native.Instruction.CreateBranch(Native.Code.Call_rel32_64, raise),
            Native.Instruction.Create(Native.Code.Int3),
        };
        var bodies = new Dictionary<ulong, IReadOnlyList<Native.Instruction>>
        {
            [raiser] = body,
            [cstr] = [
                Native.Instruction.Create(Native.Code.Cmp_rm64_imm8, new Native.MemoryOperand(Native.Register.RCX, 0x18), 0x10),
                Native.Instruction.CreateBranch(Native.Code.Jb_rel32_64, cstr + 10),
            ],
            [getEx] = [
                Native.Instruction.Create(Native.Code.Mov_r64_rm64, Native.Register.R9, Native.Register.RCX),
                Native.Instruction.Create(Native.Code.Lea_r64_m, Native.Register.R8, new Native.MemoryOperand(Native.Register.RIP, (long)name, 8)),
                Native.Instruction.Create(Native.Code.Mov_r64_rm64, Native.Register.RCX, new Native.MemoryOperand(Native.Register.RIP, (long)corlib, 8)),
                Native.Instruction.Create(Native.Code.Lea_r64_m, Native.Register.RDX, new Native.MemoryOperand(Native.Register.RIP, (long)ns, 8)),
                Native.Instruction.CreateBranch(Native.Code.Jmp_rel32_64, fromNameMsg),
            ],
        };
        IReadOnlyList<Native.Instruction>? Read(ulong addr) => bodies.GetValueOrDefault(addr);
        string? ReadString(ulong addr) => addr == name ? "InvalidCastException" : addr == ns ? "System" : null;

        Assert.That(X86ExceptionHelpers.FindInvalidCastRaiser(raiser, functions, Read, ReadString), Is.True);
        for (var i = 0; i < body.Count; i++)
        {
            if (i == 6) continue; // nop slot
            var saved = body[i];
            body[i] = Native.Instruction.Create(Native.Code.Nopd);
            Assert.That(X86ExceptionHelpers.FindInvalidCastRaiser(raiser, functions, Read, ReadString), Is.False, $"mutated {i}");
            body[i] = saved;
        }
    }

    [Test]
    public void CastClassOpCodeEmitsManagedCastclassWithExactClrSemantics()
    {
        var input = new LocalVariable("obj", new Register(null, "rcx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var castResult = new LocalVariable("cast", new Register(null, "rax"), app.SystemTypes.SystemStringType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "CastToString",
            app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [input],
            Locals = [input, castResult],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.CastClass, castResult, app.SystemTypes.SystemStringType, input),
                new Instruction(1, OpCode.Return, castResult),
            ]),
        };

        var assembly = new AssemblyDefinition("CastClassTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Runner", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("CastToString", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.String, [module.CorLibTypeFactory.Object]));
        owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);

        using var stream = new MemoryStream();
        assembly.WriteManifest(stream);
        var loaded = Assembly.Load(stream.ToArray()).GetType("Tests.Runner")!.GetMethod("CastToString")!;
        Assert.That(loaded.Invoke(null, [null]), Is.Null);
        Assert.That(loaded.Invoke(null, ["hello"]), Is.EqualTo("hello"));
        var ex = Assert.Throws<TargetInvocationException>(() => loaded.Invoke(null, [123]));
        Assert.That(ex!.InnerException, Is.InstanceOf<InvalidCastException>());
    }
}
