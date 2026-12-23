using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class SealedIsInstRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2022Game();

    [Test]
    public void SealedClassIdentityDiamondCollapsesToIsInstAndTypesFields()
    {
        var sealedType = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "SealedMsg",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Sealed);
        var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, sealedType, 0x18);
        sealedType.Fields.Add(field);

        var other = new LocalVariable("other", new Register(null, "rdx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var zf1 = new LocalVariable("zf1", new Register(null, "zf1"), app.SystemTypes.SystemBooleanType);
        var header = new LocalVariable("header", new Register(null, "header"));
        var zf2 = new LocalVariable("zf2", new Register(null, "zf2"), app.SystemTypes.SystemBooleanType);
        var notEq = new LocalVariable("notEq", new Register(null, "notEq"), app.SystemTypes.SystemBooleanType);
        var matched = new LocalVariable("matched", new Register(null, "matched"));
        var result = new LocalVariable("result", new Register(null, "result"));
        var loaded = new LocalVariable("loaded", new Register(null, "loaded"));

        var guard = new Block { ID = 1 };
        var check = new Block { ID = 2 };
        var matchBlock = new Block { ID = 3 };
        var merge = new Block { ID = 4 };
        var entry = new Block { ID = 0 };
        var exit = new Block { ID = 5 };

        var phi = new Instruction(10, OpCode.Phi, result, new Immediate(0), new Immediate(0), matched);
        guard.Instructions.AddRange([
            new Instruction(1, OpCode.IntegerTestFlag, zf1, other, other, new Immediate(64), new Immediate(0)),
            new Instruction(2, OpCode.ConditionalJump, merge, zf1),
        ]);
        check.Instructions.AddRange([
            new Instruction(3, OpCode.Move, header, new MemoryOperand(other, addend: 0) { WidthBits = 64 }),
            new Instruction(4, OpCode.IntegerCompareFlag, zf2, header, sealedType, new Immediate(64), new Immediate(0)),
            new Instruction(5, OpCode.Not, notEq, zf2),
            new Instruction(6, OpCode.ConditionalJump, merge, notEq),
        ]);
        matchBlock.Instructions.AddRange([
            new Instruction(7, OpCode.Move, matched, other),
            new Instruction(8, OpCode.Jump, merge),
        ]);
        merge.Instructions.AddRange([
            phi,
            new Instruction(11, OpCode.Move, loaded, new MemoryOperand(result, addend: 0x18) { WidthBits = 32 }),
            new Instruction(12, OpCode.Return, loaded),
        ]);

        entry.Successors = [guard]; guard.Predecessors = [entry];
        guard.Successors = [check, merge]; check.Predecessors = [guard];
        check.Successors = [matchBlock, merge]; matchBlock.Predecessors = [check];
        matchBlock.Successors = [merge];
        merge.Predecessors = [guard, check, matchBlock];
        merge.Successors = [exit]; exit.Predecessors = [merge];

        var cfg = new ISILControlFlowGraph([]);
        cfg.Blocks.Clear();
        cfg.Blocks.AddRange([entry, guard, check, matchBlock, merge, exit]);
        cfg.EntryBlock = entry;
        cfg.ExitBlock = exit;

        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "CastAndRead",
            app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [other],
            Locals = [other, zf1, header, zf2, notEq, matched, result, loaded],
            ControlFlowGraph = cfg,
        };

        Assert.That(SealedIsInstRecovery.Run(method), Is.True);
        var isInst = cfg.Instructions.Single(i => i.OpCode == OpCode.IsInst);
        Assert.That(isInst.Operands[0], Is.SameAs(result));
        Assert.That(isInst.Operands[1], Is.SameAs(sealedType));
        Assert.That(isInst.Operands[2], Is.SameAs(other));
        Assert.That(result.Type, Is.SameAs(sealedType));

        LocalVariables.ResolveTypesAndFields(method);
        var fieldMove = cfg.Instructions.Single(i => i.Index == 11);
        Assert.That(fieldMove.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)fieldMove.Operands[1]).Field, Is.SameAs(field));
    }

    [TestCase("unsealed")]
    [TestCase("interface")]
    [TestCase("valuetype")]
    [TestCase("side-effect")]
    [TestCase("nonzero-fail")]
    public void InvalidSealedIsInstDiamondsAreRejected(string kind)
    {
        TypeAnalysisContext targetType = kind switch
        {
            "unsealed" => new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "OpenMsg",
                app.SystemTypes.SystemObjectType, TypeAttributes.Public),
            "interface" => new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "IMsg",
                null, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract),
            "valuetype" => app.SystemTypes.SystemInt32Type,
            _ => new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "SealedMsg2",
                app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Sealed),
        };

        var other = new LocalVariable("other", new Register(null, "rdx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var zf1 = new LocalVariable("zf1", new Register(null, "zf1"), app.SystemTypes.SystemBooleanType);
        var header = new LocalVariable("header", new Register(null, "header"));
        var zf2 = new LocalVariable("zf2", new Register(null, "zf2"), app.SystemTypes.SystemBooleanType);
        var notEq = new LocalVariable("notEq", new Register(null, "notEq"), app.SystemTypes.SystemBooleanType);
        var matched = new LocalVariable("matched", new Register(null, "matched"));
        var result = new LocalVariable("result", new Register(null, "result"));

        var entry = new Block { ID = 0 };
        var guard = new Block { ID = 1 };
        var check = new Block { ID = 2 };
        var matchBlock = new Block { ID = 3 };
        var merge = new Block { ID = 4 };
        var exit = new Block { ID = 5 };

        guard.Instructions.AddRange([
            new Instruction(1, OpCode.IntegerTestFlag, zf1, other, other, new Immediate(64), new Immediate(0)),
            new Instruction(2, OpCode.ConditionalJump, merge, zf1),
        ]);
        check.Instructions.Add(new Instruction(3, OpCode.Move, header, new MemoryOperand(other, addend: 0) { WidthBits = 64 }));
        if (kind == "side-effect")
            check.Instructions.Add(new Instruction(30, OpCode.CallVoid, new Immediate(0x1234)));
        check.Instructions.AddRange([
            new Instruction(4, OpCode.IntegerCompareFlag, zf2, header, targetType, new Immediate(64), new Immediate(0)),
            new Instruction(5, OpCode.Not, notEq, zf2),
            new Instruction(6, OpCode.ConditionalJump, merge, notEq),
        ]);
        matchBlock.Instructions.AddRange([
            new Instruction(7, OpCode.Move, matched, other),
            new Instruction(8, OpCode.Jump, merge),
        ]);
        merge.Instructions.AddRange([
            new Instruction(10, OpCode.Phi, result, new Immediate(0), new Immediate(kind == "nonzero-fail" ? 1 : 0), matched),
            new Instruction(12, OpCode.Return, result),
        ]);

        entry.Successors = [guard]; guard.Predecessors = [entry];
        guard.Successors = [check, merge]; check.Predecessors = [guard];
        check.Successors = [matchBlock, merge]; matchBlock.Predecessors = [check];
        matchBlock.Successors = [merge];
        merge.Predecessors = [guard, check, matchBlock];
        merge.Successors = [exit]; exit.Predecessors = [merge];

        var cfg = new ISILControlFlowGraph([]);
        cfg.Blocks.Clear();
        cfg.Blocks.AddRange([entry, guard, check, matchBlock, merge, exit]);
        cfg.EntryBlock = entry;
        cfg.ExitBlock = exit;

        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [other],
            Locals = [other, zf1, header, zf2, notEq, matched, result],
            ControlFlowGraph = cfg,
        };

        Assert.That(SealedIsInstRecovery.Run(method), Is.False);
        Assert.That(cfg.Instructions.Any(i => i.OpCode == OpCode.IsInst), Is.False);
    }

    [Test]
    public void SsaSimplifierNeverConstantFoldsOrDropsAddressedLocal()
    {
        var outSlot = new LocalVariable("slot", new Register(null, "stack_20_v1"), app.SystemTypes.SystemInt64Type);
        var loaded = new LocalVariable("loaded", new Register(null, "rcx_v1"), app.SystemTypes.SystemInt64Type);
        var init = new Instruction(0, OpCode.Move, outSlot, new Immediate(0));
        var call = new Instruction(1, OpCode.CallVoid, new Immediate(0x1234), new AddressOf(outSlot));
        var read = new Instruction(2, OpCode.Move, loaded, outSlot);
        var ret = new Instruction(3, OpCode.Return, loaded);

        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            app.SystemTypes.SystemInt64Type, MethodAttributes.Static, [])
        {
            Locals = [outSlot, loaded],
            ControlFlowGraph = new ISILControlFlowGraph([init, call, read, ret]),
        };

        SsaSimplifier.Run(method);

        Assert.That(init.OpCode, Is.EqualTo(OpCode.Move), "zero initialization before out-ref call must remain live");
        Assert.That(ret.Operands[0], Is.SameAs(outSlot).Or.SameAs(loaded));
        Assert.That(ret.Operands[0], Is.Not.TypeOf<Immediate>(), "post-call read of addressed local must not fold to pre-call 0");
    }

    [Test]
    public void GenericInstanceInterfacesAndInvariantByRefCompatibilityWork()
    {
        var iEnumeratorOfT = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.IEnumerator`1")!;
        var iEnumerator = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.IEnumerator")!;
        var iListOfT = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.IList`1")!;
        var iEnumerable = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.IEnumerable")!;

        var enumOfString = iEnumeratorOfT.MakeGenericInstanceType(app.SystemTypes.SystemStringType);
        var listOfString = iListOfT.MakeGenericInstanceType(app.SystemTypes.SystemStringType);

        var enumLocal = new LocalVariable("e", new Register(null, "rcx"), enumOfString);
        var listLocal = new LocalVariable("l", new Register(null, "rcx"), listOfString);

        Assert.That(enumOfString.InterfaceContexts.Any(t => ReferenceEquals(t, iEnumerator)), Is.True);
        Assert.That(NativeMethodInfoDispatchRecovery.Compatible(enumLocal, iEnumerator), Is.True);
        Assert.That(NativeMethodInfoDispatchRecovery.Compatible(listLocal, iEnumerable), Is.True);

        var strRef = new LocalVariable("sr", new Register(null, "rdx"), new ByRefTypeAnalysisContext(app.SystemTypes.SystemStringType));
        var strLocal = new LocalVariable("s", new Register(null, "r8"), app.SystemTypes.SystemStringType);
        Assert.That(NativeMethodInfoDispatchRecovery.Compatible(strRef, new ByRefTypeAnalysisContext(app.SystemTypes.SystemStringType)), Is.True);
        Assert.That(NativeMethodInfoDispatchRecovery.Compatible(new AddressOf(strLocal), new ByRefTypeAnalysisContext(app.SystemTypes.SystemStringType)), Is.True);
        Assert.That(NativeMethodInfoDispatchRecovery.Compatible(strRef, new ByRefTypeAnalysisContext(app.SystemTypes.SystemObjectType)), Is.False,
            "byref parameters are invariant");
    }

    [Test]
    public void DirectRawCallCapturesProvenOutgoingStackArguments()
    {
        string[] raw = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];
        var call = new Instruction(2, OpCode.CallVoid, new Immediate(0x1000)) { NativeArgumentRegisters = raw.ToList() };
        call.AddOperands(raw.Select(name => (IOperand)new Register(null, name)));
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.ShiftStack, new Immediate(-0x38)),
                new Instruction(1, OpCode.Move, new StackOffset(0x20) { WidthBits = 64 }, new Immediate(42)),
                call,
                new Instruction(3, OpCode.ShiftStack, new Immediate(0x38)),
                new Instruction(4, OpCode.Return),
            ]),
        };

        StackAnalyzer.Analyze(caller);
        Assert.That(call.NativeStackArgumentOffsets, Is.EqualTo(new[] { 0x20 }));
    }
}
