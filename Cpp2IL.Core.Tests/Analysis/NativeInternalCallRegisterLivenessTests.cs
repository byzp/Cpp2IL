using System.Collections.Generic;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeInternalCallRegisterLivenessTests
{
    [TestCase("single conversion", true)]
    [TestCase("double conversion", true)]
    [TestCase("wide conversion", true)]
    [TestCase("integer extraction", true)]
    [TestCase("comparison result", true)]
    [TestCase("direct call result", true)]
    [TestCase("indirect call result", true)]
    [TestCase("indirect call target", false)]
    [TestCase("call argument", false)]
    [TestCase("memory destination", false)]
    [TestCase("address escape", false)]
    [TestCase("arithmetic input", false)]
    [TestCase("partial insert", false)]
    [TestCase("full insert", true)]
    [TestCase("inserted input", false)]
    [TestCase("returned pointer", false)]
    public void CachePointerLifetimeDistinguishesResultsFromInputs(string operation, bool expected)
    {
        var pointer = new Register(null, "rax"); var value = new Register(null, "rdx"); var floating = new Register(null, "xmm0");
        var originalCall = new Instruction(0, OpCode.IndirectCall, pointer, pointer);
        var use = operation switch
        {
            "single conversion" => new Instruction(1, OpCode.FloatToInteger, pointer, floating, new Immediate(32), new Immediate(32)),
            "double conversion" => new Instruction(1, OpCode.FloatToInteger, pointer, floating, new Immediate(64), new Immediate(32)),
            "wide conversion" => new Instruction(1, OpCode.FloatToInteger, pointer, floating, new Immediate(32), new Immediate(64)),
            "integer extraction" => new Instruction(1, OpCode.IntegerExtract, pointer, value, new Immediate(32), new Immediate(0), new Immediate(0)),
            "comparison result" => new Instruction(1, OpCode.CheckNotEqual, pointer, value, new Immediate(0)),
            "direct call result" => new Instruction(1, OpCode.Call, new Immediate(0x180001000), pointer, value),
            "indirect call result" => new Instruction(1, OpCode.IndirectCall, value, pointer, new Register(null, "rcx")),
            "indirect call target" => new Instruction(1, OpCode.IndirectCall, pointer, pointer),
            "call argument" => new Instruction(1, OpCode.Call, new Immediate(0x180001000), pointer, pointer),
            "memory destination" => new Instruction(1, OpCode.Move, new MemoryOperand(pointer) { WidthBits = 64 }, new Immediate(1)),
            "address escape" => new Instruction(1, OpCode.Move, value, new AddressOf(pointer)),
            "arithmetic input" => new Instruction(1, OpCode.Add, pointer, pointer, new Immediate(1)),
            "partial insert" => new Instruction(1, OpCode.IntegerInsert, pointer, pointer, value, new Immediate(8), new Immediate(0)),
            "full insert" => new Instruction(1, OpCode.IntegerInsert, pointer, pointer, value, new Immediate(32), new Immediate(0)),
            "inserted input" => new Instruction(1, OpCode.IntegerInsert, pointer, value, pointer, new Immediate(32), new Immediate(0)),
            _ => new Instruction(1, OpCode.Return, pointer),
        };
        var graph = new ISILControlFlowGraph([originalCall, use, new Instruction(2, OpCode.Return, pointer)]);
        Assert.That(NativeInternalCallRecovery.IsRegisterDeadAfterCall(graph.FindBlockByInstruction(originalCall)!, 0, pointer, floating), Is.EqualTo(expected));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void EverySuccessorMustOverwriteThePointerBeforeReadingIt(bool onePathReads)
    {
        var pointer = new Register(null, "rax"); var floating = new Register(null, "xmm0"); var scratch = new Register(null, "rdx");
        var call = new Instruction(0, OpCode.IndirectCall, pointer, pointer);
        var other = onePathReads ? new Instruction(4, OpCode.Move, scratch, pointer)
            : new Instruction(4, OpCode.FloatToInteger, pointer, floating, new Immediate(32), new Immediate(32));
        var graph = new ISILControlFlowGraph([
            call, new Instruction(1, OpCode.ConditionalJump, other, scratch),
            new Instruction(2, OpCode.Move, pointer, new Immediate(7)), new Instruction(3, OpCode.Return, pointer),
            other, new Instruction(5, OpCode.Return, new Immediate(0)),
        ]);
        Assert.That(NativeInternalCallRecovery.IsRegisterDeadAfterCall(graph.FindBlockByInstruction(call)!, 0, pointer, floating), Is.EqualTo(!onePathReads));
    }
}
