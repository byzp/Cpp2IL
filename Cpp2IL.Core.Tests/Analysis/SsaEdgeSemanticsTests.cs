using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;

namespace Cpp2IL.Core.Tests.Analysis;

public class SsaEdgeSemanticsTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AStoredCopyKeepsItsOldValueAfterItsSourceIsAssigned(bool compound)
    {
        RequireNative();
        var argument = Local("argument", "rcx"); argument.ParameterIndex = 0;
        var source = Local("source", "rax");
        var snapshot = Local("snapshot", "r8");
        var context = NewContext(1);
        context.Locals = [argument, source, snapshot]; context.ParameterLocals = [argument];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Add, source, argument, Imm(1)),
            new Instruction(1, OpCode.Move, snapshot, source),
            new Instruction(2, OpCode.Add, source, source, compound ? snapshot : Imm(7)),
            new Instruction(3, OpCode.Return, snapshot),
        ]);
        Simplifier.Simplify(context);
        var code = Hex("48 8d 41 01 49 89 c0 " + (compound ? "4c 01 c0" : "48 83 c0 07") + " 4c 89 c0 c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var native = Marshal.GetDelegateForFunctionPointer<Native1>(cpu.Address);
        var runs = Compile(context, 1).Select(run => (Func<long, long>)run.CreateDelegate(typeof(Func<long, long>))).ToArray();
        foreach (var value in Values())
        foreach (var run in runs)
        {
            Assert.That(run(value), Is.EqualTo(native(value)), $"snapshot({value})");
            Assert.That(run(value), Is.EqualTo(unchecked(value + 1)));
        }
    }

    [Test]
    public void ACopyKeepsItsValueWhenItsSourceIsAssignedOnOneBranch()
    {
        RequireNative();
        var argument = Local("argument", "rcx"); argument.ParameterIndex = 0;
        var flag = Local("flag", "rdx"); flag.ParameterIndex = 1;
        var source = Local("source", "rax");
        var snapshot = Local("snapshot", "r8");
        var condition = new LocalVariable("condition", Reg("condition"), app.SystemTypes.SystemBooleanType);
        var context = NewContext(2);
        context.Locals = [argument, flag, source, snapshot, condition]; context.ParameterLocals = [argument, flag];
        var returned = new Instruction(6, OpCode.Return, snapshot);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Add, source, argument, Imm(1)),
            new Instruction(1, OpCode.Move, snapshot, source),
            new Instruction(2, OpCode.CheckNotEqual, condition, flag, Imm(0)),
            new Instruction(3, OpCode.ConditionalJump, returned, condition),
            new Instruction(4, OpCode.Add, source, source, Imm(7)),
            new Instruction(5, OpCode.Jump, returned),
            returned,
        ]);
        Simplifier.Simplify(context);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("48 8d 41 01 49 89 c0 48 85 d2 75 04 48 83 c0 07 4c 89 c0 c3"));
        var native = Marshal.GetDelegateForFunctionPointer<Native2>(cpu.Address);
        var runs = Compile(context, 2).Select(run => (Func<long, long, long>)run.CreateDelegate(typeof(Func<long, long, long>))).ToArray();
        foreach (var initial in Values())
        foreach (var branch in new long[] { 0, 1, -1 })
        foreach (var run in runs)
            Assert.That(run(initial, branch), Is.EqualTo(native(initial, branch)), $"branch snapshot({initial}, {branch})");
    }

    [Test]
    public void ABackEdgePhiDoesNotOverwriteTheOldValueOnTheExitEdge()
    {
        RequireNative();
        // Save old RAX for the exit, but loop with the newly incremented RAX.
        var bytes = Hex("48 89 c8 49 89 c0 48 83 c0 07 48 ff ca 7f f4 4c 89 c0 c3");
        var context = Lift(bytes, 2);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<Native2>(cpu.Address);
        var runs = Compile(context, 2).Select(run => (Func<long, long, long>)run.CreateDelegate(typeof(Func<long, long, long>))).ToArray();
        foreach (var initial in Values())
        foreach (var count in Enumerable.Range(0, 9))
        foreach (var run in runs)
        {
            Assert.That(run(initial, count), Is.EqualTo(native(initial, count)), $"critical edge({initial}, {count})");
            Assert.That(run(initial, count), Is.EqualTo(unchecked(initial + 7L * Math.Max(count - 1, 0))));
        }
    }

    [Test]
    public void ParallelPhiCopiesRetainBothValuesInASwapCycle()
    {
        RequireNative();
        var bytes = Hex("4d 85 c0 7e 0e 48 89 c8 48 89 d1 48 89 c2 49 ff c8 eb ed 48 29 d1 48 89 c8 c3");
        var context = Lift(bytes, 3);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<Native3>(cpu.Address);
        var runs = Compile(context, 3).Select(run => (Func<long, long, long, long>)run.CreateDelegate(typeof(Func<long, long, long, long>))).ToArray();
        foreach (var first in Values())
        foreach (var second in Values())
        foreach (var count in Enumerable.Range(0, 7))
        foreach (var run in runs)
        {
            Assert.That(run(first, second, count), Is.EqualTo(native(first, second, count)), $"swap({first}, {second}, {count})");
            Assert.That(run(first, second, count), Is.EqualTo(unchecked(count % 2 == 0 ? first - second : second - first)));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AddressTakenCopiesKeepTheCalleesWritesOnTheOriginalStorage(bool writeCopy)
    {
        RequireNative();
        var argument = Local("argument", "rcx"); argument.ParameterIndex = 0;
        var source = Local("source", "rax");
        var snapshot = Local("snapshot", "r8");
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type)]);
        var context = NewContext(1);
        context.Locals = [argument, source, snapshot]; context.ParameterLocals = [argument];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Add, source, argument, Imm(1)),
            new Instruction(1, OpCode.Move, snapshot, source),
            new Instruction(2, OpCode.CallVoid, target, new AddressOf(writeCopy ? snapshot : source)),
            new Instruction(3, OpCode.Return, snapshot),
        ]);
        Simplifier.Simplify(context);
        var bytes = Hex("48 83 ec 28 48 8d 41 01 49 89 c0 48 89 44 24 20 48 8d 4c 24 20").ToList();
        var callOffset = bytes.Count;
        bytes.AddRange(Hex("e8 00 00 00 00"));
        bytes.AddRange(Hex(writeCopy ? "48 8b 44 24 20" : "4c 89 c0"));
        bytes.AddRange(Hex("48 83 c4 28 c3"));
        BitConverter.GetBytes(bytes.Count - callOffset - 5).CopyTo(System.Runtime.InteropServices.CollectionsMarshal.AsSpan(bytes)[(callOffset + 1)..]);
        bytes.AddRange(Hex("48 83 01 0d c3"));
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes.ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Native1>(cpu.Address);
        var runs = Compile(context, 1, target).Select(run => (Func<long, long>)run.CreateDelegate(typeof(Func<long, long>))).ToArray();
        foreach (var value in Values())
        foreach (var run in runs)
            Assert.That(run(value), Is.EqualTo(native(value)), $"addressed snapshot({value}, {writeCopy})");
    }

    [Test]
    public void APhiReadsTheReturnValueAfterItsProducingCall()
    {
        RequireNative();
        var argument = Local("argument", "rcx"); argument.ParameterIndex = 0;
        var flag = Local("flag", "rdx"); flag.ParameterIndex = 1;
        var result = Local("result", "rax");
        var merged = Local("merged", "rax");
        var condition = new LocalVariable("condition", Reg("condition"), app.SystemTypes.SystemBooleanType);
        var target = NewContext(1);
        var context = NewContext(2);
        context.Locals = [argument, flag, result, merged, condition]; context.ParameterLocals = [argument, flag];
        var returned = new Instruction(3, OpCode.Return, merged);
        var call = new Instruction(2, OpCode.Call, target, result, argument);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.CheckNotEqual, condition, flag, Imm(0)),
            new Instruction(1, OpCode.ConditionalJump, returned, condition),
            call,
            returned,
        ]);
        var join = context.ControlFlowGraph.FindBlockByInstruction(returned)!;
        join.Instructions.Insert(0, new Instruction(-1, OpCode.Phi,
            new List<IOperand> { merged }.Concat(join.Predecessors.Select(predecessor =>
                predecessor.Instructions.Contains(call) ? result : argument)).ToList()));
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("48 89 c8 48 85 d2 75 05 e8 01 00 00 00 c3 48 8d 41 0d c3"));
        var native = Marshal.GetDelegateForFunctionPointer<Native2>(cpu.Address);
        var runs = Compile(context, 2, target).Select(run => (Func<long, long, long>)run.CreateDelegate(typeof(Func<long, long, long>))).ToArray();
        foreach (var value in Values())
        foreach (var branch in new long[] { 0, 1, -1 })
        foreach (var run in runs)
            Assert.That(run(value, branch), Is.EqualTo(native(value, branch)), $"call phi({value}, {branch})");
    }

    [Test]
    public void SplittingASelfTargetKeepsTheBackEdgeOnTheBlockContainingTheBranch()
    {
        var start = new Instruction(0, OpCode.Move, Reg("rax"), Reg("rcx"));
        var header = new Instruction(1, OpCode.Add, Reg("rax"), Reg("rax"), Imm(7));
        var branch = new Instruction(2, OpCode.ConditionalJump, header, Reg("condition"));
        var cfg = new ISILControlFlowGraph([start, header, branch, new Instruction(3, OpCode.Return, Reg("rax"))]);
        var prefix = cfg.FindBlockByInstruction(start)!;
        var loop = cfg.FindBlockByInstruction(header)!;
        Assert.That(prefix.Successors, Is.EqualTo(new[] { loop }));
        Assert.That(loop.Successors, Does.Contain(loop));
        Assert.That(loop.Predecessors, Is.EquivalentTo(new[] { prefix, loop }));
        Assert.That(loop.Instructions, Does.Contain(branch));
        Assert.That(cfg.Blocks.SelectMany(block => block.Successors.Select(successor => (block, successor))).Distinct().Count(),
            Is.EqualTo(cfg.Blocks.Sum(block => block.Successors.Count)));
    }

    private MethodAnalysisContext Lift(byte[] bytes, int arguments)
    {
        var context = NewContext(arguments);
        context.RawBytes = new BinarySlice(bytes);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = new[] { Reg("rcx"), Reg("rdx"), Reg("r8"), Reg("r9") }.Take(arguments + 1).Cast<IOperand>().ToList();
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        return context;
    }

    private MethodAnalysisContext NewContext(int arguments)
        => new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            Enumerable.Repeat(app.SystemTypes.SystemInt64Type, arguments).ToArray());

    private System.Reflection.MethodInfo[] Compile(MethodAnalysisContext context, int arguments, MethodAnalysisContext? target = null)
    {
        var assembly = new AssemblyDefinition("EdgeSemantics" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Edges.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Edges", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        if (target != null)
        {
            var callee = new MethodDefinition("Target", MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(target.IsVoid ? module.CorLibTypeFactory.Void : module.CorLibTypeFactory.Int64,
                    [target.IsVoid ? new ByReferenceTypeSignature(module.CorLibTypeFactory.Int64) : module.CorLibTypeFactory.Int64]));
            type.Methods.Add(callee);
            callee.CilMethodBody = new CilMethodBody();
            callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            if (target.IsVoid)
            {
                callee.CilMethodBody.Instructions.Add(CilOpCodes.Dup);
                callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldind_I8);
            }
            callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I8, 13L);
            callee.CilMethodBody.Instructions.Add(CilOpCodes.Add);
            if (target.IsVoid) callee.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I8);
            callee.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            target.PutExtraData("AsmResolverMethod", callee);
        }
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Int64, arguments).ToArray()));
        type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        if (Environment.GetEnvironmentVariable("CPP2IL_SSA_EDGE_EXPORT") is { } export)
        {
            System.IO.Directory.CreateDirectory(export);
            System.IO.File.WriteAllBytes(System.IO.Path.Combine(export, arguments + ".dll"), binary);
            System.IO.File.WriteAllText(System.IO.Path.Combine(export, arguments + ".isil"), string.Join("\n", context.ControlFlowGraph!.Blocks.Select(block => block.ToString())));
        }
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        return new[] { binary, rebuilt }.Select(image => System.Reflection.Assembly.Load(image).GetType("Tests.Edges")!.GetMethod("Run")!).ToArray();
    }

    private LocalVariable Local(string name, string register) => new(name, Reg(register), app.SystemTypes.SystemInt64Type);
    private static Register Reg(string name) => new(null, name);
    private static Immediate Imm(long value) => new(value);
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static long[] Values() => [0, 1, -1, 7, -9, long.MinValue, long.MaxValue];
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native comparison requires x64 Windows or Linux");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Native1(long value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Native2(long value, long count);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Native3(long first, long second, long count);
}
