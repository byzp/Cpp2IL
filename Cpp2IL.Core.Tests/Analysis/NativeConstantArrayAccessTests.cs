using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeConstantArrayAccessTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("int", false)]
    [TestCase("int", true)]
    [TestCase("string", false)]
    [TestCase("string", true)]
    [TestCase("object", false)]
    [TestCase("object", true)]
    public void EveryAllocationPathRetainsAllFiveElementWritesAndIdentity(string kind, bool aliases)
    {
        var fixture = Fixture(kind, aliases);
        ArrayRecovery.Run(fixture.Context);
        Assert.That(fixture.Stores.Select(store => store.Destination), Is.All.TypeOf<ArrayAccess>());
        DeadCodeEliminator.Run(fixture.Context);
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var original = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([fixture.Assembly], [original])[0];
        foreach (var bytes in new[] { original, source })
        {
            var run = Assembly.Load(bytes).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var branch in new[] { false, true })
            foreach (var value in kind == "int" ? new object?[] { 0, 1, -1, int.MinValue, int.MaxValue }
                : kind == "string" ? new object?[] { null, new string(['x', 'y']) } : new object?[] { null, new object(), new string(['z']) })
            {
                var first = (Array)run.Invoke(null, [value, branch])!;
                var second = (Array)run.Invoke(null, [value, branch])!;
                Assert.That(first, Is.Not.SameAs(second));
                Assert.That(first.Length, Is.EqualTo(branch ? 7 : 5));
                for (var index = 0; index < 5; index++)
                    if (kind == "int") Assert.That(first.GetValue(index), Is.EqualTo(value));
                    else Assert.That(first.GetValue(index), Is.SameAs(value));
                for (var index = 5; index < first.Length; index++)
                    Assert.That(first.GetValue(index), Is.EqualTo(kind == "int" ? (object)0 : null));
            }
        }
        if (kind != "int" || aliases || !OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64) return;
        // Independent native stores use the original array header and int stride.
        // NativeProgram adapts SysV arguments to RCX/RDX/R8.
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(
            "4C8D41204189104C8D41244189104C8D41284189104C8D412C4189104C8D413041891031C0C3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeWrite>(cpu.Address);
        var memory = Marshal.AllocHGlobal(32 + 7 * 4);
        try
        {
            foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue, 1234567 })
            {
                for (var offset = 0; offset < 32 + 7 * 4; offset += 4) Marshal.WriteInt32(memory, offset, 17);
                native(memory, value, 0);
                for (var index = 0; index < 5; index++) Assert.That(Marshal.ReadInt32(memory, 32 + 4 * index), Is.EqualTo(value));
                for (var offset = 0; offset < 32; offset += 4) Assert.That(Marshal.ReadInt32(memory, offset), Is.EqualTo(17));
                for (var index = 5; index < 7; index++) Assert.That(Marshal.ReadInt32(memory, 32 + 4 * index), Is.EqualTo(17));
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("short branch")]
    [TestCase("unknown branch")]
    [TestCase("different allocation type")]
    [TestCase("future allocation")]
    [TestCase("changed array")]
    [TestCase("stale loop array")]
    [TestCase("escaped array")]
    [TestCase("escaped source array")]
    [TestCase("escaped address")]
    [TestCase("multiple address writes")]
    [TestCase("real load")]
    [TestCase("partial width")]
    [TestCase("floating store")]
    [TestCase("unaligned element")]
    [TestCase("overflow")]
    public void UnprovenStorageOrBoundsRetainTheOriginalNativeAccess(string reason)
    {
        var fixture = Fixture(reason == "different allocation type" ? "object" : "string", true);
        var graph = fixture.Context.ControlFlowGraph!;
        var store = fixture.Stores.Last();
        var original = store.Operands[0];
        var memory = (MemoryOperand)original;
        var address = (LocalVariable)memory.Base!;
        var definition = graph.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, address));
        var block = graph.FindBlockByInstruction(store)!;
        var array = fixture.Array;
        if (reason == "different allocation type")
            foreach (var allocation in graph.Instructions.Where(instruction => instruction.OpCode == OpCode.NewArr))
                allocation.SetOperand(1, new SzArrayTypeAnalysisContext(app.SystemTypes.SystemStringType));
        if (reason == "short branch") graph.Instructions.Last(instruction => instruction.OpCode == OpCode.NewArr).SetOperand(2, new Immediate(1));
        if (reason == "unknown branch")
        {
            var allocation = graph.Instructions.Last(instruction => instruction.OpCode == OpCode.NewArr);
            allocation.OpCode = OpCode.Move; allocation.SetOperands(array, new Immediate(0));
        }
        if (reason == "future allocation")
        {
            foreach (var allocation in graph.Instructions.Where(instruction => instruction.OpCode == OpCode.NewArr).ToArray())
            {
                graph.FindBlockByInstruction(allocation)!.Instructions.Remove(allocation);
                block.Instructions.Insert(block.Instructions.IndexOf(store) + 1, allocation);
            }
        }
        if (reason == "changed array") block.Instructions.Insert(block.Instructions.IndexOf(store), new Instruction(-1, OpCode.NewArr, array,
            array.Type!, new Immediate(7), new Immediate(64)));
        if (reason == "stale loop array")
        {
            var returned = block.Instructions.Last(); block.Instructions.Remove(returned); block.Instructions.Remove(store);
            var loop = new Block { ID = graph.Blocks.Max(item => item.ID) + 1 };
            loop.Instructions.AddRange([store, new Instruction(-1, OpCode.NewArr, array, array.Type!, new Immediate(7), new Immediate(64)),
                new Instruction(-1, OpCode.ConditionalJump, loop, fixture.Context.ParameterLocals[1])]);
            var exit = new Block { ID = loop.ID + 1 }; exit.Instructions.Add(returned);
            block.Instructions.Add(new Instruction(-1, OpCode.Jump, loop));
            block.Successors.Clear(); block.Successors.Add(loop); loop.Predecessors.AddRange([block, loop]);
            loop.Successors.AddRange([loop, exit]); exit.Predecessors.Add(loop); exit.Successors.Add(graph.ExitBlock);
            graph.Blocks.AddRange([loop, exit]); graph.ExitBlock.Predecessors.Add(exit);
        }
        if (reason is "escaped array" or "escaped address") block.Instructions.Insert(block.Instructions.IndexOf(store),
            new Instruction(-1, OpCode.Move, new LocalVariable("escaped", new Register(null, "escaped")), new AddressOf(reason == "escaped array" ? array : address)));
        if (reason == "escaped source array")
        {
            var source = new LocalVariable("sourceArray", new Register(null, "sourceArray"), array.Type);
            fixture.Context.Locals.Add(source);
            foreach (var allocation in graph.Instructions.Where(instruction => instruction.OpCode == OpCode.NewArr).ToArray())
            {
                allocation.SetOperand(0, source);
                var owner = graph.FindBlockByInstruction(allocation)!;
                owner.Instructions.InsertRange(owner.Instructions.IndexOf(allocation) + 1,
                    [new Instruction(-1, OpCode.Move, new LocalVariable("escaped", new Register(null, "escaped")), new AddressOf(source)),
                        new Instruction(-1, OpCode.Move, array, source)]);
            }
        }
        if (reason == "multiple address writes") block.Instructions.Insert(block.Instructions.IndexOf(store), new Instruction(-1, OpCode.Move, address, new Immediate(0)));
        if (reason == "real load") { definition.OpCode = OpCode.Move; definition.SetOperands(address, new MemoryOperand(array, addend: 64) { WidthBits = 64 }); }
        if (reason == "floating store") { memory.IsFloatingPoint = true; store.SetOperand(0, memory); original = store.Operands[0]; }
        if (reason == "partial width") { memory.WidthBits = 32; store.SetOperand(0, memory); original = store.Operands[0]; }
        if (reason == "unaligned element") { memory.Addend = 1; store.SetOperand(0, memory); original = store.Operands[0]; }
        if (reason == "overflow") { memory.Addend = long.MaxValue; store.SetOperand(0, memory); original = store.Operands[0]; }
        ArrayRecovery.Run(fixture.Context);
        Assert.That(store.Operands[0], Is.EqualTo(original));
    }

    [Test]
    public void LoopCarriedAllocationsKeepTheMinimumLengthOnEveryIteration()
    {
        var fixture = Fixture("int", false);
        var graph = fixture.Context.ControlFlowGraph!;
        var head = graph.FindBlockByInstruction(fixture.Stores[0])!;
        var returned = head.Instructions.Last();
        head.Instructions.Remove(returned);
        var again = new Block { ID = graph.Blocks.Max(block => block.ID) + 1 };
        again.Instructions.Add(new Instruction(-1, OpCode.NewArr, fixture.Array, fixture.Array.Type!, new Immediate(7), new Immediate(64)));
        again.Instructions.Add(new Instruction(-1, OpCode.Jump, head));
        graph.Blocks.Add(again);
        head.Instructions.Add(new Instruction(-1, OpCode.ConditionalJump, again, fixture.Context.ParameterLocals[1]));
        var exit = new Block { ID = again.ID + 1 }; exit.Instructions.Add(returned); graph.Blocks.Add(exit);
        head.Successors.Clear(); head.Successors.AddRange([again, exit]); again.Predecessors.Add(head); again.Successors.Add(head); head.Predecessors.Add(again);
        exit.Predecessors.Add(head); exit.Successors.Add(graph.ExitBlock); graph.ExitBlock.Predecessors.Add(exit);
        ArrayRecovery.Run(fixture.Context);
        Assert.That(fixture.Stores.Select(store => store.Destination), Is.All.TypeOf<ArrayAccess>());
        again.Instructions[0].SetOperand(2, new Immediate(1));
        Assert.That(new ArrayIndexProof(fixture.Context).At(fixture.Stores.Last(), fixture.Array, new Immediate(4)), Is.False);
    }

    private (AssemblyDefinition Assembly, MethodDefinition Method, MethodAnalysisContext Context, LocalVariable Array, List<Instruction> Stores)
        Fixture(string kind, bool aliases)
    {
        var element = kind == "int" ? app.SystemTypes.SystemInt32Type : kind == "string" ? app.SystemTypes.SystemStringType : app.SystemTypes.SystemObjectType;
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var value = new LocalVariable("value", new Register(null, "value"), element) { ParameterIndex = 0 };
        var choose = new LocalVariable("choose", new Register(null, "choose"), app.SystemTypes.SystemBooleanType) { ParameterIndex = 1 };
        var array = new LocalVariable("array", new Register(null, "array"), arrayType);
        var locals = new List<LocalVariable> { value, choose, array };
        var alternate = new Instruction(3, OpCode.NewArr, array, arrayType, new Immediate(7), new Immediate(64));
        var join = new Instruction(4, OpCode.Nop);
        var program = new List<Instruction> { new(0, OpCode.ConditionalJump, alternate, choose),
            new(1, OpCode.NewArr, array, arrayType, new Immediate(5), new Immediate(64)), new(2, OpCode.Jump, join), alternate, join };
        var stores = new List<Instruction>();
        for (var index = 0; index < 5; index++)
        {
            var pointer = new LocalVariable("pointer" + index, new Register(null, "pointer" + index)); locals.Add(pointer);
            program.Add(new Instruction(program.Count, OpCode.Add, pointer, array, new Immediate(32 + index * (kind == "int" ? 4 : 8))));
            if (aliases)
            {
                var copy = new LocalVariable("copy" + index, new Register(null, "copy" + index)); locals.Add(copy);
                program.Add(new Instruction(program.Count, OpCode.Move, copy, pointer)); pointer = copy;
            }
            var store = new Instruction(program.Count, OpCode.Move, new MemoryOperand(pointer) { WidthBits = kind == "int" ? 32 : 64 }, value);
            program.Add(store); stores.Add(store);
        }
        program.Add(new Instruction(program.Count, OpCode.Return, array));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", arrayType,
            MethodAttributes.Public | MethodAttributes.Static, [element, app.SystemTypes.SystemBooleanType])
        { Locals = locals, ParameterLocals = [value, choose], ControlFlowGraph = new ISILControlFlowGraph(program) };
        var assembly = new AssemblyDefinition("ConstantArray" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ConstantArray.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var signature = kind == "int" ? module.CorLibTypeFactory.Int32 : kind == "string" ? module.CorLibTypeFactory.String : module.CorLibTypeFactory.Object;
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(new SzArrayTypeSignature(signature), [signature, module.CorLibTypeFactory.Boolean])); type.Methods.Add(method);
        return (assembly, method, context, array, stores);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate int NativeWrite(IntPtr array, int value, int ignored);
}
