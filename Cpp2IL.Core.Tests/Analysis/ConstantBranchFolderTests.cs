using System;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstantBranchFolderTests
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
    public void ConstantBranchesDiscardOnlyTheirUnreachableCallsAndKeepNativeStores(bool taken)
    {
        var type = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var counter = new LocalVariable("counter", new Register(null, "counter"), type) { ParameterIndex = 0 };
        var before = new Instruction(0, OpCode.Move, new ArrayAccess(counter, new Immediate(0)), new Immediate(7));
        var live = new Instruction(3, OpCode.Move, new ArrayAccess(counter, new Immediate(0)), new Immediate(11));
        var result = new Instruction(4, OpCode.Return, new Immediate(42));
        var dead = new Instruction(5, OpCode.CallVoid, new StringLiteral("unreachable_native_call"));
        var deadReturn = new Instruction(6, OpCode.Return, new Immediate(99));
        var branch = new Instruction(1, OpCode.ConditionalJump, taken ? live : dead, new Immediate(taken ? 1 : 0));
        var instructions = taken ? new[] { before, branch, dead, deadReturn, live, result } : new[] { before, branch, live, result, dead, deadReturn };
        var context = Context([counter], [type], instructions);
        ConstantBranchFolder.Run(context);
        Assert.That(branch.OpCode, Is.EqualTo(OpCode.Jump));
        Assert.That(context.ControlFlowGraph!.Blocks.Any(block => block.Instructions.Contains(dead)), Is.False);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(before).And.Contain(live));
        Assert.That(context.ControlFlowGraph.FindBlockByInstruction(branch)!.Successors, Has.Count.EqualTo(1));
        foreach (var method in Compile(context))
        {
            var value = new int[1]; Assert.That(method.Invoke(null, [value]), Is.EqualTo(42)); Assert.That(value[0], Is.EqualTo(11));
        }
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires x64 native execution.");
        var prefix = Convert.FromHexString("c70107000000b8" + (taken ? "01000000" : "00000000") + "85c075");
        var normal = Convert.FromHexString("c7010b000000b82a000000c3");
        var failure = Convert.FromHexString("c701630000000f0b");
        var program = prefix.Concat(new[] { (byte)(taken ? failure.Length : normal.Length) })
            .Concat(taken ? failure : normal).Concat(taken ? normal : failure).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<Run>(cpu.Address); var memory = Marshal.AllocHGlobal(4);
        try { foreach (var incoming in new[] { 0L, 19, long.MinValue, long.MaxValue }) { Marshal.WriteInt32(memory, 0); Assert.That(native(memory, incoming, incoming), Is.EqualTo(42)); Assert.That(Marshal.ReadInt32(memory), Is.EqualTo(11)); } }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void PrunedDescendantsRemoveOnlyTheirMatchingPhiInputs(bool taken, bool loop)
    {
        var chosen = new LocalVariable("chosen", new Register(null, "chosen"), app.SystemTypes.SystemInt32Type);
        var other = new LocalVariable("other", new Register(null, "other"), app.SystemTypes.SystemInt32Type);
        var merged = new LocalVariable("merged", new Register(null, "merged"), app.SystemTypes.SystemInt32Type);
        var left = new Instruction(3, OpCode.Move, chosen, new Immediate(42));
        var right = new Instruction(1, OpCode.Move, other, new Immediate(99));
        var phi = new Instruction(5, OpCode.Phi, merged);
        var toLeft = new Instruction(0, OpCode.ConditionalJump, taken ? left : right, new Immediate(taken ? 1 : 0));
        var rightExit = new Instruction(2, OpCode.Jump, loop ? right : phi);
        var leftExit = new Instruction(4, OpCode.Jump, phi);
        var instructions = taken ? new[] { toLeft, right, rightExit, left, leftExit, phi, new Instruction(6, OpCode.Return, merged) }
            : new[] { toLeft, left, leftExit, right, rightExit, phi, new Instruction(6, OpCode.Return, merged) };
        var context = Context([], [], instructions); context.Locals!.AddRange([chosen, other, merged]);
        var graph = context.ControlFlowGraph!; var merge = graph.FindBlockByInstruction(phi)!;
        foreach (var predecessor in merge.Predecessors)
            phi.AddOperands([predecessor.Instructions.Contains(left) ? chosen : other]);
        ConstantBranchFolder.Run(context);
        Assert.That(graph.Blocks.Any(block => block.Instructions.Contains(right)), Is.False);
        Assert.That(phi.Operands, Has.Count.EqualTo(2)); Assert.That(phi.Operands[1], Is.SameAs(chosen));
        Assert.That(merge.Predecessors, Has.Count.EqualTo(1));
        SsaForm.Remove(context); Simplifier.Simplify(context);
        foreach (var method in Compile(context)) Assert.That(method.Invoke(null, null), Is.EqualTo(42));
    }

    [Test]
    public void UnknownConditionsKeepBothReachableBranches()
    {
        var condition = new LocalVariable("condition", new Register(null, "condition"), app.SystemTypes.SystemBooleanType) { ParameterIndex = 0 };
        var yes = new Instruction(2, OpCode.Return, new Immediate(42)); var no = new Instruction(1, OpCode.Return, new Immediate(99));
        var branch = new Instruction(0, OpCode.ConditionalJump, yes, condition);
        var context = Context([condition], [app.SystemTypes.SystemBooleanType], [branch, no, yes]);
        var blocks = context.ControlFlowGraph!.Blocks.ToArray(); ConstantBranchFolder.Run(context);
        Assert.That(branch.OpCode, Is.EqualTo(OpCode.ConditionalJump)); Assert.That(context.ControlFlowGraph.Blocks, Is.EqualTo(blocks));
        foreach (var method in Compile(context)) { Assert.That(method.Invoke(null, [true]), Is.EqualTo(42)); Assert.That(method.Invoke(null, [false]), Is.EqualTo(99)); }
    }

    [Test]
    public void MalformedPhiAlignmentDoesNotAuthorizeRemovingAPredecessor()
    {
        var phi = new Instruction(3, OpCode.Phi, new LocalVariable("bad", new Register(null, "bad"), app.SystemTypes.SystemInt32Type));
        var branch = new Instruction(0, OpCode.ConditionalJump, phi, new Immediate(1));
        var context = Context([], [], [branch, new Instruction(1, OpCode.Jump, phi), phi, new Instruction(4, OpCode.Return, new Immediate(42))]);
        var graph = context.ControlFlowGraph!; var before = graph.Blocks.Select(block => block.Successors.ToArray()).ToArray();
        ConstantBranchFolder.Run(context);
        Assert.That(branch.OpCode, Is.EqualTo(OpCode.ConditionalJump));
        for (var index = 0; index < graph.Blocks.Count; index++) Assert.That(graph.Blocks[index].Successors, Is.EqualTo(before[index]));
    }

    private MethodAnalysisContext Context(LocalVariable[] parameters, TypeAnalysisContext[] types, Instruction[] instructions) =>
        new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, types)
        { ParameterLocals = parameters.ToList(), Locals = parameters.ToList(), ControlFlowGraph = new ISILControlFlowGraph(instructions.ToList()) };
    private static MethodInfo[] Compile(MethodAnalysisContext context)
    {
        LocalVariables.RemoveUnused(context); var methods = NativeArrayHelperTests.Compile(context);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); return methods;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int Run(IntPtr counter, long scratch, long incoming);
}
