using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class ExceptionStackResetTests
{
    [Test]
    public void AStackResetIsNotAPureRaiserAndRequiresEveryNativeOperation()
    {
        const ulong start = 0x1000, zero = 0x2000, raise = 0x3000;
        var body = Decode("48 83 ec 28 48 8b c1 48 83 c1 38 e8 00 00 00 00 48 8d 48 40 e8 00 00 00 00 48 8b c8 e8 00 00 00 00 cc", start);
        body[3] = N.Instruction.CreateBranch(N.Code.Call_rel32_64, zero); body[5] = N.Instruction.CreateBranch(N.Code.Call_rel32_64, zero);
        body[7] = N.Instruction.CreateBranch(N.Code.Call_rel32_64, raise);
        var store = Decode("48 c7 01 00 00 00 00 c3", zero);
        var raisers = new HashSet<ulong> { raise };
        IReadOnlyList<N.Instruction>? Read(ulong address) => address == start ? body : address == zero ? store : null;
        Assert.That(X86ExceptionHelpers.FindStackResetRaiser(start, raisers, Read), Is.EqualTo(new X86ExceptionHelpers.StackReset(0x38, 0x40)));
        Assert.That(X86ExceptionHelpers.ProvePureRaiser(start, raisers, Read), Is.False);
        foreach (var instructions in new[] { body, store })
            for (var i = 0; i < instructions.Count; i++)
            {
                var saved = instructions[i]; instructions[i] = N.Instruction.Create(N.Code.Nopd);
                Assert.That(X86ExceptionHelpers.FindStackResetRaiser(start, raisers, Read), Is.Null, $"changed native reset operation {i}");
                instructions[i] = saved;
            }
        body.Insert(7, N.Instruction.CreateBranch(N.Code.Call_rel32_64, 0x4000));
        Assert.That(X86ExceptionHelpers.FindStackResetRaiser(start, raisers, Read), Is.Null, "additional work cannot disappear");
    }

    [Test]
    public void StackResetForwardersMustPreserveTheObjectAndEndAtAKnownRaise()
    {
        var bodies = new Dictionary<ulong, IReadOnlyList<N.Instruction>>
        {
            [0x1000] = [N.Instruction.CreateBranch(N.Code.Jmp_rel32_64, 0x1100)],
            [0x1100] = [N.Instruction.Create(N.Code.Sub_rm64_imm8, N.Register.RSP, 0x28),
                N.Instruction.CreateBranch(N.Code.Call_rel32_64, 0x1200), N.Instruction.Create(N.Code.Int3)],
            [0x1200] = Decode("48 83 ec 28 48 8b c1 48 83 c1 38 e8 00 00 00 00 48 8d 48 40 e8 00 00 00 00 48 8b c8 e8 00 00 00 00 cc", 0x1200),
            [0x2000] = Decode("48 c7 01 00 00 00 00 c3", 0x2000),
        };
        var body = (List<N.Instruction>)bodies[0x1200];
        body[3] = N.Instruction.CreateBranch(N.Code.Call_rel32_64, 0x2000); body[5] = body[3];
        body[7] = N.Instruction.CreateBranch(N.Code.Call_rel32_64, 0x3000);
        IReadOnlyList<N.Instruction>? Read(ulong address) => bodies.GetValueOrDefault(address);
        var raisers = new HashSet<ulong> { 0x3000 };
        Assert.That(X86ExceptionHelpers.FindStackResetRaiser(0x1000, raisers, Read), Is.Not.Null);
        body[7] = N.Instruction.CreateBranch(N.Code.Call_rel32_64, 0x4000);
        Assert.That(X86ExceptionHelpers.FindStackResetRaiser(0x1000, raisers, Read), Is.Null);
        bodies[0x1100] = [N.Instruction.CreateBranch(N.Code.Jmp_rel32_64, 0x1000)];
        Assert.That(X86ExceptionHelpers.FindStackResetRaiser(0x1000, raisers, Read), Is.Null);
    }

    [TestCase("exact", true)]
    [TestCase("offset", false)]
    [TestCase("type", false)]
    [TestCase("static", false)]
    [TestCase("name", false)]
    [TestCase("duplicate", false)]
    public void NativeWritesMustNameTheActualClrStackFields(string kind, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var type = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "ExceptionLayout", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        type.Fields.Add(new InjectedFieldAnalysisContext(kind == "name" ? "other" : "_stackTrace", kind == "type" ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemObjectType,
            kind == "static" ? FieldAttributes.Static : FieldAttributes.Private, type, kind == "offset" ? 0x30 : 0x38));
        type.Fields.Add(new InjectedFieldAnalysisContext("_stackTraceString", app.SystemTypes.SystemStringType, FieldAttributes.Private, type, 0x40));
        if (kind == "duplicate") type.Fields.Add(new InjectedFieldAnalysisContext("_stackTrace", app.SystemTypes.SystemObjectType, FieldAttributes.Private, type, 0x38));
        Assert.That(ThrowHelperRecovery.MatchesStackResetLayout(type, new X86ExceptionHelpers.StackReset(0x38, 0x40)), Is.EqualTo(expected));
    }

    [TestCase("direct", true)]
    [TestCase("copy", true)]
    [TestCase("parameter", false)]
    [TestCase("null", false)]
    [TestCase("field", false)]
    [TestCase("multiple definitions", false)]
    [TestCase("later definition", false)]
    [TestCase("bypass", false)]
    [TestCase("address escape", false)]
    [TestCase("object escape", false)]
    [TestCase("cycle", false)]
    [TestCase("wrong constructor", false)]
    [TestCase("return buffer", false)]
    [TestCase("wrong register", false)]
    public void AResetRequiresADominatingFreshExceptionWithNoEscapedCopies(string kind, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var exceptionType = app.SystemTypes.SystemExceptionType;
        var constructor = exceptionType.Methods.Single(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Count == 0);
        var root = new LocalVariable("root", new Register(null, "root"));
        var copy = new LocalVariable("copy", new Register(null, "copy"));
        var call = new Instruction(2, OpCode.CallVoid, new Immediate(0x1234), kind == "direct" ? root : copy);
        var allocation = new Instruction(0, OpCode.NewException, root, kind == "wrong constructor"
            ? new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, ".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public, []) : constructor);
        var move = new Instruction(1, OpCode.Move, copy, root);
        var instructions = new List<Instruction> { allocation, move, call, new(3, OpCode.Return) };
        switch (kind)
        {
            case "parameter": instructions.Remove(move); break;
            case "null": move.SetOperand(1, new Immediate(0)); break;
            case "field":
                var field = new InjectedFieldAnalysisContext("Error", exceptionType, FieldAttributes.Static, app.SystemTypes.SystemObjectType);
                move.SetOperand(1, new FieldReference(field, root, 0)); break;
            case "multiple definitions": instructions.Insert(2, new Instruction(4, OpCode.Move, copy, new Immediate(0))); break;
            case "later definition": instructions.Remove(allocation); instructions.Insert(3, allocation); break;
            case "bypass":
                var condition = new LocalVariable("condition", new Register(null, "condition"), app.SystemTypes.SystemBooleanType);
                instructions.Insert(0, new Instruction(4, OpCode.ConditionalJump, call, condition)); break;
            case "address escape": instructions.Insert(2, new Instruction(4, OpCode.CallVoid, new Immediate(0x5678), new AddressOf(root))); break;
            case "object escape": instructions.Insert(2, new Instruction(4, OpCode.CallVoid, new Immediate(0x5678), root)); break;
            case "cycle": allocation.OpCode = OpCode.Move; allocation.SetOperands(root, copy); break;
            case "return buffer": call.HasNativeReturnBuffer = true; break;
            case "wrong register": call.NativeArgumentRegisters = ["rdx"]; break;
        }
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType, MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        Assert.That(ThrowHelperRecovery.FindFreshException(context, call) != null, Is.EqualTo(expected));
    }

    [TestCase("newobj ctor", true)]
    [TestCase("newobj nullcheck ctor", true)]
    [TestCase("newobj escape", false)]
    [TestCase("newobj arg escape", false)]
    [TestCase("newobj non-exception", false)]
    [TestCase("message newexception", true)]
    public void StackResetAcceptsFreshNewobjExceptionsAndMessageFactoriesWhileRejectingEscapes(string kind, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var exceptionType = app.SystemTypes.SystemExceptionType;
        var stringCtor = exceptionType.Methods.Single(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters is [{ ParameterType.FullName: "System.String" }]);
        var root = new LocalVariable("root", new Register(null, "root"));
        var zf = new LocalVariable("zf", new Register(null, "zf"), app.SystemTypes.SystemBooleanType);
        var call = new Instruction(10, OpCode.CallVoid, new Immediate(0x1234), root);
        List<Instruction> instructions = kind switch
        {
            "newobj ctor" => [
                new(0, OpCode.Newobj, root, exceptionType),
                new(1, OpCode.CallVoid, stringCtor, root, new StringLiteral("boom")),
                call, new(11, OpCode.Return),
            ],
            "newobj nullcheck ctor" => [
                new(0, OpCode.Newobj, root, exceptionType),
                new(1, OpCode.IntegerTestFlag, zf, root, root, new Immediate(64), new Immediate(0)),
                new(2, OpCode.CallVoid, stringCtor, root, new StringLiteral("boom")),
                call, new(11, OpCode.Return),
            ],
            "newobj escape" => [
                new(0, OpCode.Newobj, root, exceptionType),
                new(1, OpCode.CallVoid, stringCtor, root, new StringLiteral("boom")),
                new(2, OpCode.CallVoid, new Immediate(0x5678), root),
                call, new(11, OpCode.Return),
            ],
            "newobj arg escape" => [
                new(0, OpCode.Newobj, root, exceptionType),
                new(1, OpCode.CallVoid, stringCtor, root, root),
                call, new(11, OpCode.Return),
            ],
            "newobj non-exception" => [
                new(0, OpCode.Newobj, root, app.SystemTypes.SystemObjectType),
                call, new(11, OpCode.Return),
            ],
            _ => [
                new(0, OpCode.NewException, root, stringCtor, new StringLiteral("boom")),
                call, new(11, OpCode.Return),
            ],
        };
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType, MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        Assert.That(ThrowHelperRecovery.FindFreshException(context, call) != null, Is.EqualTo(expected));
    }

    private static List<N.Instruction> Decode(string hex, ulong address)
    {
        var bytes = Convert.FromHexString(hex.Replace(" ", ""));
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var instructions = new List<N.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) instructions.Add(decoder.Decode());
        return instructions;
    }
}
