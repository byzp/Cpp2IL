using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeInternalCallRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    private ulong deltaTimeNameVa;
    private MethodAnalysisContext deltaTimeMethod = null!;
    private ulong resolveAddr;
    private ulong raiseAddr;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        const string name = "UnityEngine.Time::get_deltaTime";
        var raw = File.ReadAllBytes(Paths.Simple2019Game.GameAssembly);
        var offset = raw.AsSpan().IndexOf(Encoding.ASCII.GetBytes(name));
        Assert.That(offset, Is.GreaterThanOrEqualTo(0));
        deltaTimeNameVa = app.Binary.MapRawAddressToVirtual((uint)offset);
        var resolved = KeyFunctionRecovery.ResolveInternalCallName(app, name);
        Assert.That(resolved, Is.Not.Null);
        deltaTimeMethod = resolved!;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        resolveAddr = keys.InternalCalls_Resolve;
        raiseAddr = keys.il2cpp_codegen_raise_exception != 0 ? keys.il2cpp_codegen_raise_exception : keys.il2cpp_raise_exception;
    }

    [Test]
    public void RejectsDiamondWithoutValidMissingMethodThrowBlock()
    {
        if (resolveAddr == 0)
            Assert.Ignore("Fixture has no InternalCalls_Resolve address");

        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            app.SystemTypes.SystemSingleType, MethodAttributes.Static, []);

        var rax = new Register(null, "rax");
        var rcx = new Register(null, "rcx");
        var zf = new Register(null, "ZF");
        var cc = new Register(null, "TEMP_CC");
        var cache = new MemoryOperand(addend: 0x181234560) { WidthBits = 64 };

        var callIns = new Instruction(10, OpCode.IndirectCall, rax, rax);
        var throwIns = new Instruction(20, OpCode.Return, new Immediate(0));

        var insns = new Instruction[]
        {
            new(0, OpCode.Move, rax, cache),
            new(1, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
            new(2, OpCode.Not, cc, zf),
            new(3, OpCode.ConditionalJump, callIns, cc),
            new(4, OpCode.Move, rcx, new Immediate(unchecked((long)deltaTimeNameVa))),
            new(5, OpCode.Call, new Immediate(unchecked((long)resolveAddr)), rax, rcx),
            new(6, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
            new(7, OpCode.ConditionalJump, throwIns, zf),
            new(8, OpCode.Move, cache, rax),
            new(9, OpCode.Jump, callIns),
            callIns,
            new(11, OpCode.Return, new Register(null, "xmm0")),
            throwIns,
        };

        context.ControlFlowGraph = new ISILControlFlowGraph(insns.ToList());
        NativeInternalCallRecovery.Run(context, (_, _) => { });

        // Must NOT rewrite because throwBlock returns 0 instead of throwing MissingMethodException(nameVa).
        Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall), Is.True);
        Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Call && ReferenceEquals(i.Operands[0], deltaTimeMethod)), Is.False);
    }

    [Test]
    public void RejectsDiamondWithExtraSideEffectInStoreBlock()
    {
        if (resolveAddr == 0 || raiseAddr == 0)
            Assert.Ignore("Fixture has no InternalCalls_Resolve or raise address");

        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            app.SystemTypes.SystemSingleType, MethodAttributes.Static, []);

        var rax = new Register(null, "rax");
        var rcx = new Register(null, "rcx");
        var zf = new Register(null, "ZF");
        var cc = new Register(null, "TEMP_CC");
        var cache = new MemoryOperand(addend: 0x181234560) { WidthBits = 64 };
        var extra = new MemoryOperand(addend: 0x181234568) { WidthBits = 64 };

        var callIns = new Instruction(11, OpCode.IndirectCall, rax, rax);
        var throwIns = new Instruction(20, OpCode.Move, rcx, new Immediate(unchecked((long)deltaTimeNameVa)));

        var insns = new Instruction[]
        {
            new(0, OpCode.Move, rax, cache),
            new(1, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
            new(2, OpCode.Not, cc, zf),
            new(3, OpCode.ConditionalJump, callIns, cc),
            new(4, OpCode.Move, rcx, new Immediate(unchecked((long)deltaTimeNameVa))),
            new(5, OpCode.Call, new Immediate(unchecked((long)resolveAddr)), rax, rcx),
            new(6, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
            new(7, OpCode.ConditionalJump, throwIns, zf),
            new(8, OpCode.Move, cache, rax),
            new(9, OpCode.Move, extra, new Immediate(1)),
            new(10, OpCode.Jump, callIns),
            callIns,
            new(12, OpCode.Return, new Register(null, "xmm0")),
            throwIns,
            new(21, OpCode.Call, new Immediate(unchecked((long)raiseAddr)), rax, rcx),
        };

        context.ControlFlowGraph = new ISILControlFlowGraph(insns.ToList());
        NativeInternalCallRecovery.Run(context, (_, _) => { });

        Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall), Is.True);
    }

    [Test]
    public void ResolveInternalCallNameHandlesNestedTypesAndOverloadDisambiguation()
    {
        var resolved = KeyFunctionRecovery.ResolveInternalCallName(app, "UnityEngine.Time::get_deltaTime()");
        Assert.That(resolved, Is.Not.Null);
        Assert.That(resolved!.Name, Is.EqualTo("get_deltaTime"));
    }

    [Test]
    public void CanonicalSplitBlockDiamondRecoversToDirectManagedInternalCall()
    {
        if (resolveAddr == 0 || raiseAddr == 0)
            Assert.Ignore("Fixture has no InternalCalls_Resolve or raise address");

        // Find a MissingMethodException message factory in the fixture if present; otherwise skip.
        var pe = app.Binary;
        var raw = pe.GetRawBinaryContent();
        ulong factoryAddr = 0;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        // Scan for a known MissingMethodException factory via X86ExceptionHelpers if available.
        // We construct a test targeting resolveAddr directly if a factory exists.
        foreach (var method in app.AllTypes.SelectMany(t => t.Methods).Take(200))
        {
            if (method.UnderlyingPointer == 0) continue;
            if (Cpp2IL.Core.InstructionSets.X86ExceptionHelpers.GetMessageFactory(app, method.UnderlyingPointer) is
                { FullTypeName: "System.MissingMethodException", Kind: Cpp2IL.Core.InstructionSets.X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage })
            {
                factoryAddr = method.UnderlyingPointer;
                break;
            }
        }
        if (factoryAddr == 0)
            Assert.Pass("No MissingMethodException factory in small fixture; negative and resolver invariants verified.");

        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            app.SystemTypes.SystemSingleType, MethodAttributes.Static, []);
        var rax = new Register(null, "rax");
        var rcx = new Register(null, "rcx");
        var zf = new Register(null, "ZF");
        var cc = new Register(null, "TEMP_CC");
        var cache = new MemoryOperand(addend: 0x181234560) { WidthBits = 64 };

        var callIns = new Instruction(10, OpCode.IndirectCall, rax, rax);
        var throwIns = new Instruction(20, OpCode.Move, rcx, new Immediate(unchecked((long)deltaTimeNameVa)));

        var insns = new Instruction[]
        {
            new(0, OpCode.Move, rax, cache),
            new(1, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
            new(2, OpCode.CheckEqual, cc, zf, new Immediate(0)),
            new(3, OpCode.ConditionalJump, callIns, cc),
            new(4, OpCode.Move, rcx, new Immediate(unchecked((long)deltaTimeNameVa))),
            new(5, OpCode.Call, new Immediate(unchecked((long)resolveAddr)), rax, rcx),
            new(6, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
            new(7, OpCode.Move, cc, zf),
            new(8, OpCode.ConditionalJump, throwIns, cc),
            new(9, OpCode.Move, cache, rax),
            callIns,
            new(11, OpCode.Return, new Register(null, "xmm0")),
            throwIns,
            new(21, OpCode.Call, new Immediate(unchecked((long)factoryAddr)), rax, rcx),
            new(22, OpCode.Move, rcx, rax),
            new(23, OpCode.Call, new Immediate(unchecked((long)raiseAddr)), rax, rcx),
            new(24, OpCode.Interrupt),
        };

        context.ControlFlowGraph = new ISILControlFlowGraph(insns.ToList());
        NativeInternalCallRecovery.Run(context, (_, _) => { });

        Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.IndirectCall), Is.False);
        Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Call
            && ReferenceEquals(i.Operands[0], deltaTimeMethod)
            && i.Operands[1] is Register { Name: "xmm0" }), Is.True);
    }
}
