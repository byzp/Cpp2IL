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

    [Test]
    public void UnboxAnyOpCodeEmitsManagedUnboxAnyWithExactClrSemantics()
    {
        var input = new LocalVariable("obj", new Register(null, "rcx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var unboxed = new LocalVariable("val", new Register(null, "xmm0"), app.SystemTypes.SystemSingleType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "UnboxFloat",
            app.SystemTypes.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [input],
            Locals = [input, unboxed],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.UnboxAny, unboxed, app.SystemTypes.SystemSingleType, input),
                new Instruction(1, OpCode.Return, unboxed),
            ]),
        };

        var assembly = new AssemblyDefinition("UnboxAnyTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Runner", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("UnboxFloat", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Single, [module.CorLibTypeFactory.Object]));
        owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);

        using var stream = new MemoryStream();
        assembly.WriteManifest(stream);
        var loaded = Assembly.Load(stream.ToArray()).GetType("Tests.Runner")!.GetMethod("UnboxFloat")!;
        Assert.That(loaded.Invoke(null, [3.5f]), Is.EqualTo(3.5f));
        var nre = Assert.Throws<TargetInvocationException>(() => loaded.Invoke(null, [null]));
        Assert.That(nre!.InnerException, Is.InstanceOf<NullReferenceException>());
        var ice = Assert.Throws<TargetInvocationException>(() => loaded.Invoke(null, ["not a float"]));
        Assert.That(ice!.InnerException, Is.InstanceOf<InvalidCastException>());
    }

    [Test]
    public void HierarchyIsInstRecoveryFoldsTypeHierarchyCheckIntoManagedIsInst()
    {
        var baseType = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "BaseEntity",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var derivedType = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "DerivedEntity",
            baseType, TypeAttributes.Public);

        var obj = new LocalVariable("obj", new Register(null, "rdx"), baseType) { ParameterIndex = 0 };
        var tgtKlass = new LocalVariable("tgtKlass", new Register(null, "tgtKlass"), new RuntimeClassTypeAnalysisContext(derivedType, derivedType.DeclaringAssembly));
        var objKlass = new LocalVariable("objKlass", new Register(null, "objKlass"), new RuntimeClassTypeAnalysisContext(baseType, baseType.DeclaringAssembly));
        var tgtDepth = new LocalVariable("tgtDepth", new Register(null, "tgtDepth"));
        var objDepth = new LocalVariable("objDepth", new Register(null, "objDepth"));
        var cf = new LocalVariable("cf", new Register(null, "cf"), app.SystemTypes.SystemBooleanType);
        var hier = new LocalVariable("hier", new Register(null, "hier"));
        var entry = new LocalVariable("entry", new Register(null, "entry"));
        var zf = new LocalVariable("zf", new Register(null, "zf"), app.SystemTypes.SystemBooleanType);
        var notEq = new LocalVariable("notEq", new Register(null, "notEq"), app.SystemTypes.SystemBooleanType);

        var entryBlk = new Block { ID = 0 };
        var depthBlk = new Block { ID = 1 };
        var hierBlk = new Block { ID = 2 };
        var matchBlk = new Block { ID = 3, Instructions = [new(20, OpCode.Return, new Immediate(1))] };
        var failBlk = new Block { ID = 4, Instructions = [new(21, OpCode.Return, new Immediate(0))] };
        var exitBlk = new Block { ID = 5 };

        depthBlk.Instructions.AddRange([
            new(1, OpCode.Move, tgtKlass, derivedType),
            new(2, OpCode.Move, objKlass, new MemoryOperand(obj, addend: 0) { WidthBits = 64 }),
            new(3, OpCode.Move, tgtDepth, new MemoryOperand(tgtKlass, addend: 0x12C) { WidthBits = 8 }),
            new(4, OpCode.Move, objDepth, new MemoryOperand(objKlass, addend: 0x12C) { WidthBits = 8 }),
            new(5, OpCode.IntegerCompareFlag, cf, objDepth, tgtDepth, new Immediate(8), new Immediate((int)IntegerFlag.Carry)),
            new(6, OpCode.ConditionalJump, failBlk, cf),
        ]);
        hierBlk.Instructions.AddRange([
            new(7, OpCode.Move, hier, new MemoryOperand(objKlass, addend: 0xC8) { WidthBits = 64 }),
            new(8, OpCode.Move, entry, new MemoryOperand(hier, tgtDepth, -8, 8) { WidthBits = 64 }),
            new(9, OpCode.IntegerCompareFlag, zf, entry, derivedType, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
            new(10, OpCode.Not, notEq, zf),
            new(11, OpCode.ConditionalJump, failBlk, notEq),
        ]);

        entryBlk.Successors = [depthBlk]; depthBlk.Predecessors = [entryBlk];
        depthBlk.Successors = [hierBlk, failBlk]; hierBlk.Predecessors = [depthBlk];
        hierBlk.Successors = [matchBlk, failBlk]; matchBlk.Predecessors = [hierBlk];
        failBlk.Predecessors = [depthBlk, hierBlk];
        matchBlk.Successors = [exitBlk]; failBlk.Successors = [exitBlk]; exitBlk.Predecessors = [matchBlk, failBlk];

        var cfg = new ISILControlFlowGraph([]);
        cfg.Blocks.Clear();
        cfg.Blocks.AddRange([entryBlk, depthBlk, hierBlk, matchBlk, failBlk, exitBlk]);
        cfg.EntryBlock = entryBlk;
        cfg.ExitBlock = exitBlk;

        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "IsDerived",
            app.SystemTypes.SystemBooleanType, MethodAttributes.Static, [baseType])
        {
            ParameterLocals = [obj],
            Locals = [obj, tgtKlass, objKlass, tgtDepth, objDepth, cf, hier, entry, zf, notEq],
            ControlFlowGraph = cfg,
        };

        Assert.That(HierarchyIsInstRecovery.Run(method), Is.True);
        Assert.That(cfg.Instructions.Any(i => i.OpCode == OpCode.IsInst), Is.True);
        Assert.That(cfg.Instructions.Any(i => i.Operands.OfType<MemoryOperand>().Any(m => m.Addend is 0x12C or 0xC8)), Is.False);
    }

    [Test]
    public void UnboxRecoveryHandles32BitIntegerInsertPayloadLoad()
    {
        var intType = app.SystemTypes.SystemInt32Type;
        var obj = new LocalVariable("obj", new Register(null, "rcx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var objKlass = new LocalVariable("objKlass", new Register(null, "r1"));
        var objElem = new LocalVariable("objElem", new Register(null, "r2"));
        var tgtKlass = new LocalVariable("tgtKlass", new Register(null, "r3"));
        var tgtElem = new LocalVariable("tgtElem", new Register(null, "r4"));
        var eq = new LocalVariable("eq", new Register(null, "r5"), app.SystemTypes.SystemBooleanType);
        var prev = new LocalVariable("prev", new Register(null, "r6"), app.SystemTypes.SystemInt64Type);
        var unboxed = new LocalVariable("unboxed", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);

        var entryBlk = new Block { ID = 0 };
        var checkBlk = new Block { ID = 1 };
        var okBlk = new Block { ID = 2 };
        var throwBlk = new Block { ID = 3 };
        var exitBlk = new Block { ID = 4 };

        checkBlk.Instructions.AddRange([
            new Instruction(0, OpCode.Move, tgtKlass, intType),
            new Instruction(1, OpCode.Move, objKlass, new MemoryOperand(obj, addend: 0) { WidthBits = 64 }),
            new Instruction(2, OpCode.Move, objElem, new MemoryOperand(objKlass, addend: 0x40) { WidthBits = 64 }),
            new Instruction(3, OpCode.Move, tgtElem, new MemoryOperand(tgtKlass, addend: 0x40) { WidthBits = 64 }),
            new Instruction(4, OpCode.CheckEqual, eq, objElem, tgtElem),
            new Instruction(5, OpCode.ConditionalJump, okBlk, eq),
        ]);
        okBlk.Instructions.AddRange([
            new Instruction(6, OpCode.IntegerInsert, unboxed, prev, new MemoryOperand(obj, addend: 0x10) { WidthBits = 32 }, new Immediate(32), new Immediate(0)),
            new Instruction(7, OpCode.Return, unboxed),
        ]);
        const ulong fakeRaiser = 0x180431230;
        var raiseRes = new LocalVariable("raiseRes", new Register(null, "r7"));
        throwBlk.Instructions.AddRange([
            new Instruction(8, OpCode.Call, new Immediate(unchecked((long)fakeRaiser)), raiseRes, obj, tgtKlass),
        ]);

        entryBlk.Successors = [checkBlk]; checkBlk.Predecessors = [entryBlk];
        checkBlk.Successors = [okBlk, throwBlk]; okBlk.Predecessors = [checkBlk]; throwBlk.Predecessors = [checkBlk];
        okBlk.Successors = [exitBlk]; throwBlk.Successors = [exitBlk]; exitBlk.Predecessors = [okBlk, throwBlk];

        var cfg = new ISILControlFlowGraph([]);
        cfg.Blocks.Clear();
        cfg.Blocks.AddRange([entryBlk, checkBlk, okBlk, throwBlk, exitBlk]);
        cfg.EntryBlock = entryBlk;
        cfg.ExitBlock = exitBlk;

        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "UnboxInt",
            intType, MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [obj],
            Locals = [obj, objKlass, objElem, tgtKlass, tgtElem, eq, prev, unboxed, raiseRes],
            ControlFlowGraph = cfg,
        };

        Assert.That(UnboxRecovery.Run(method, va => va == fakeRaiser), Is.True);
        Assert.That(cfg.Instructions.Any(i => i.OpCode == OpCode.UnboxAny
            && ReferenceEquals(i.Operands[0], unboxed)
            && ReferenceEquals(i.Operands[1], intType)), Is.True);
        Assert.That(unboxed.Type, Is.EqualTo(intType));
    }
}
