using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeUnobservedWideStorageTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [Test]
    public void RemovingAnInitializedUnusedSnapshotKeepsIndependentCalls()
    {
        var (method, storage, writes, read) = Fixture();
        var observer = new Instruction(2, OpCode.CallVoid, new Immediate(0x1000));
        method.ControlFlowGraph = new ISILControlFlowGraph([writes[0], observer, writes[1], read, new(4, OpCode.Return)]);
        Assert.That(NativeUnobservedWideStorage.Run(method), Is.True);
        DeadCodeEliminator.RunPostSsa(method);
        Assert.That(writes.Append(read).All(instruction => instruction.OpCode == OpCode.Nop), Is.True);
        Assert.That(observer.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(method.ControlFlowGraph.Instructions.Any(instruction => instruction.Operands.Any(operand =>
            Instruction.EnumerateOperandLocals(operand).Contains(storage))), Is.False);
    }

    [TestCase("live result")]
    [TestCase("second definition")]
    [TestCase("escaped address")]
    [TestCase("whole storage")]
    [TestCase("references")]
    [TestCase("undefined high bytes")]
    [TestCase("missing write")]
    [TestCase("read before write")]
    [TestCase("out of bounds")]
    [TestCase("alignment")]
    [TestCase("unregistered")]
    [TestCase("typed storage")]
    public void UnusedReadsCannotHideUnprovedStorageOrObservers(string mismatch)
    {
        var (method, storage, writes, read) = Fixture();
        var body = new List<Instruction>(writes) { read };
        var result = (LocalVariable)read.Operands[0];
        switch (mismatch)
        {
            case "live result": body.Add(new(4, OpCode.CallVoid, new Immediate(0x1000), result)); break;
            case "second definition": body.Add(new(4, OpCode.Move, result, new Immediate(0))); break;
            case "escaped address": body.Add(new(4, OpCode.CallVoid, new Immediate(0x1000), new AddressOf(storage))); break;
            case "whole storage": body.Add(new(4, OpCode.CallVoid, new Immediate(0x1000), storage)); break;
            case "references": ((LocalVariable)writes[0].Operands[1]).Type = app.SystemTypes.SystemObjectType; break;
            case "undefined high bytes": ((LocalVariable)writes[1].Operands[1]).Type = app.SystemTypes.SystemByteType; break;
            case "missing write": body.Remove(writes[1]); break;
            case "read before write": body.Remove(read); body.Insert(1, read); break;
            case "out of bounds": read.SetOperand(1, Memory(storage, 8, 128)); break;
            case "alignment": var memory = (MemoryOperand)read.Operands[1]; memory.RequiredAlignment = 16; read.SetOperand(1, memory); break;
            case "unregistered": method.RemoveExtraData(NativeStackWideSpills.SizesKey); break;
            case "typed storage": storage.Type = app.SystemTypes.SystemInt64Type; break;
        }
        body.Add(new(5, OpCode.Return));
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        Assert.That(NativeUnobservedWideStorage.Run(method), Is.False);
        Assert.That(read.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(writes.All(instruction => instruction.OpCode == OpCode.Move), Is.True);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InitializationMustReachTheReadOnTheFirstIterationAndEveryBranch(bool loop)
    {
        var (method, _, writes, read) = Fixture();
        var condition = new LocalVariable("condition", new Register(null, "condition"), app.SystemTypes.SystemBooleanType);
        List<Instruction> body = loop
            ? [writes[0], read, writes[1], new(4, OpCode.ConditionalJump, read, condition), new(5, OpCode.Return)]
            : [writes[0], new(1, OpCode.ConditionalJump, read, condition), writes[1], read, new(5, OpCode.Return)];
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        Assert.That(NativeUnobservedWideStorage.Run(method), Is.False);
        Assert.That(writes.Append(read).All(instruction => instruction.OpCode == OpCode.Move), Is.True);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NativeWideStorageMustRemainInsideTheAllocatedFrame(bool allocated)
    {
        var program = (allocated ? "4883ec28" : "") + "48895424f04c894424f80f104424f0"
            + (allocated ? "4883c428" : "") + "c3";
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static,
            [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
        NativeReturnBufferMethodTests.Lift(method, Convert.FromHexString(program));
        Assert.That(NativeUnobservedWideStorage.Run(method), Is.False);
        Assert.That(method.ControlFlowGraph!.Instructions.Any(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { WidthBits: 128 }] }), Is.True);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NativeUnusedVectorReadsRetainPointerWritesAndUnchangedCSharpBehavior(bool twice)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var program = "4883ec2848895424084c894424100f10442408" + (twice ? "0f104c2408" : "") + "4889114889d04883c428c3";
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemInt64Type);
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [pointer, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
        NativeReturnBufferMethodTests.Lift(method, Convert.FromHexString(program));
        Assert.That(NativeUnobservedWideStorage.Run(method), Is.True,
            "Bounds: " + string.Join(",", method.GetExtraData<Dictionary<string, int>>(NativeStackWideSpills.SizesKey) ?? [])
            + "\n" + string.Join("\n", method.ControlFlowGraph!.Instructions)
            + "\n" + string.Join("\n", method.Locals.Select(local => local + " TYPE " + local.Type?.FullName)));
        DeadCodeEliminator.RunPostSsa(method); LocalVariables.RemoveUnused(method);
        var assembly = new AssemblyDefinition("UnusedWide" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("UnusedWide.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
                [module.CorLibTypeFactory.Int64.MakePointerType(), module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64]));
        owner.Methods.Add(emitted); IlGenerator.GenerateIl(method, emitted);
        Assert.That(method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(method.AnalysisWarnings, Is.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        var address = Marshal.AllocHGlobal(8);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var compiled = (NativeCall)R.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(NativeCall));
                foreach (var first in new long[] { 0, 1, -1, long.MinValue, long.MaxValue, 0x7ff8123456789abc })
                foreach (var second in new long[] { 0, -1, long.MinValue, 0x123456789abcdef })
                {
                    Marshal.WriteInt64(address, 37);
                    Assert.That(native((long*)address, first, second), Is.EqualTo(first));
                    Assert.That(Marshal.ReadInt64(address), Is.EqualTo(first));
                    Marshal.WriteInt64(address, 37);
                    Assert.That(compiled((long*)address, first, second), Is.EqualTo(first));
                    Assert.That(Marshal.ReadInt64(address), Is.EqualTo(first));
                }
            }
        }
        finally { Marshal.FreeHGlobal(address); }
    }

    private (MethodAnalysisContext Method, LocalVariable Storage, Instruction[] Writes, Instruction Read) Fixture()
    {
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []);
        var storage = new LocalVariable("storage", new Register(null, "native_stack_wide_20") { IsStorage = true });
        var first = new LocalVariable("first", new Register(null, "first"), app.SystemTypes.SystemInt64Type);
        var second = new LocalVariable("second", new Register(null, "second"), app.SystemTypes.SystemInt64Type);
        var result = new LocalVariable("unused", new Register(null, "xmm0"));
        Instruction[] writes = [new(0, OpCode.Move, Memory(storage, 0, 64), first), new(1, OpCode.Move, Memory(storage, 8, 64), second)];
        var read = new Instruction(3, OpCode.Move, result, Memory(storage, 0, 128));
        method.Locals = [storage, first, second, result];
        method.PutExtraData(NativeStackWideSpills.SizesKey, new Dictionary<string, int> { [storage.Register.Name] = 16 });
        return (method, storage, writes, read);
    }

    private static MemoryOperand Memory(LocalVariable storage, long offset, int width) => new(storage, addend: offset) { WidthBits = width };
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeCall(long* pointer, long first, long second);
}
