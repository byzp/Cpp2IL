using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class InternalCallPreservationTests
{
    private ApplicationAnalysisContext app = null!;
    private ulong nameAddress;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        const string prefix = "UnityEngine.Time::get_deltaTime";
        var raw = File.ReadAllBytes(Paths.Simple2019Game.GameAssembly);
        var offset = raw.AsSpan().IndexOf(Encoding.ASCII.GetBytes(prefix));
        Assert.That(offset, Is.GreaterThanOrEqualTo(0));
        nameAddress = app.Binary.MapRawAddressToVirtual((uint)offset);
        var end = Array.IndexOf(raw, (byte)0, offset);
        var name = Encoding.ASCII.GetString(raw, offset, end - offset);
        Assert.That(ThrowHelperRecovery.ReadCStringAtVirtualAddress(app, nameAddress, 256), Is.EqualTo(name));
        Assert.That(KeyFunctionRecovery.ResolveInternalCallName(app, name), Is.Not.Null,
            "the regression requires a real name with a matching declaration");
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void MatchingMetadataDoesNotProveLookupSuccessOrAuthorizeChangingCacheReads(bool guarded, bool copiedAddress)
    {
        var context = Context();
        var address = new LocalVariable("name", new Register(null, "rcx"));
        var result = new LocalVariable("resolved", new Register(null, "rax"));
        var cached = new LocalVariable("cached", new Register(null, "cached"));
        var condition = new LocalVariable("condition", new Register(null, "condition"));
        var cache = new MemoryOperand(addend: 0x12345678) { WidthBits = 64 };
        var read = new Instruction(0, OpCode.Move, cached, cache);
        var lookup = new Instruction(4, OpCode.Call, new StringLiteral(nameof(BaseKeyFunctionAddresses.InternalCalls_Resolve)), result,
            copiedAddress ? address : new Immediate(unchecked((long)nameAddress)));
        var store = new Instruction(5, OpCode.Move, cache, result);
        var merge = new Instruction(7, OpCode.Move, cached, cache);
        Instruction[] instructions = guarded ? [read,
            new Instruction(1, OpCode.Move, address, new Immediate(unchecked((long)nameAddress))),
            new Instruction(2, OpCode.CheckNotEqual, condition, cached, new Immediate(0)),
            new Instruction(3, OpCode.ConditionalJump, merge, condition), lookup, store, new Instruction(6, OpCode.Jump, merge), merge,
            new Instruction(8, OpCode.Return, cached)]
            : [read, new Instruction(1, OpCode.Move, address, new Immediate(unchecked((long)nameAddress))), lookup, store, merge,
                new Instruction(8, OpCode.Return, result)];
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions.ToList());
        Preserve(context);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void LookupRegionsRetainOtherCallsStoresAndMergeValues(bool unequalPhi)
    {
        var context = Context();
        var result = new LocalVariable("resolved", new Register(null, "rax"));
        var condition = new LocalVariable("condition", new Register(null, "condition"));
        var merged = new LocalVariable("merged", new Register(null, "merged"));
        var lookup = new Instruction(1, OpCode.Call, new StringLiteral(nameof(BaseKeyFunctionAddresses.InternalCalls_Resolve)), result,
            new Immediate(unchecked((long)nameAddress)));
        var effect = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "MutateAndPossiblyThrow", app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var merge = unequalPhi ? new Instruction(6, OpCode.Phi, merged, new Immediate(7), result)
            : new Instruction(6, OpCode.Move, merged, new Immediate(7));
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.ConditionalJump, merge, condition), lookup,
            new Instruction(2, OpCode.CallVoid, effect),
            new Instruction(3, OpCode.Move, new MemoryOperand(addend: 0x12345678), result),
            new Instruction(4, OpCode.Move, new MemoryOperand(addend: 0x99999999), new Immediate(1)),
            new Instruction(5, OpCode.Jump, merge), merge, new Instruction(7, OpCode.Return, merged),
        ]);
        Preserve(context);
    }

    private static void Preserve(MethodAnalysisContext context)
    {
        var cfg = context.ControlFlowGraph!;
        var blocks = cfg.Blocks.ToArray();
        var instructions = cfg.Instructions.ToArray();
        var opcodes = instructions.Select(i => i.OpCode).ToArray();
        var operands = instructions.Select(i => i.Operands.ToArray()).ToArray();
        var edges = blocks.Select(b => (b.Predecessors.ToArray(), b.Successors.ToArray())).ToArray();
        KeyFunctionRecovery.Run(context);
        InternalCallGuardRemover.Run(context);
        Assert.That(cfg.Blocks, Is.EqualTo(blocks));
        Assert.That(cfg.Instructions, Is.EqualTo(instructions));
        for (var i = 0; i < instructions.Length; i++)
        {
            Assert.That(instructions[i].OpCode, Is.EqualTo(opcodes[i]));
            Assert.That(instructions[i].Operands, Is.EqualTo(operands[i]));
        }
        for (var i = 0; i < blocks.Length; i++)
        {
            Assert.That(blocks[i].Predecessors, Is.EqualTo(edges[i].Item1));
            Assert.That(blocks[i].Successors, Is.EqualTo(edges[i].Item2));
        }
    }

    private MethodAnalysisContext Context() => new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
        app.SystemTypes.SystemIntPtrType, MethodAttributes.Static, []);
}
