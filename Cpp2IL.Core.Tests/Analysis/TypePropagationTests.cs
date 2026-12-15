using System.Collections.Generic;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypePropagationTests
{
    [Test]
    public void CopyCoalescingCannotInventATypeForAnUnknownValue()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var unknown = new LocalVariable("unknown", new Register(null, "r15", 1));
        var count = new LocalVariable("count", new Register(null, "r15", 2), app.SystemTypes.SystemInt32Type);
        var copy = new Instruction(0, OpCode.Move, count, unknown);
        var graph = new ISILControlFlowGraph([copy, new Instruction(1, OpCode.Return, count)]);
        CopyCoalescer.Run(graph);
        Assert.That(copy.Operands[0], Is.Not.SameAs(copy.Operands[1]));
        Assert.That(unknown.Type, Is.Null);
    }

    [Test]
    public void PhiCannotTypeAnArrayCountAsAnUnrelatedReference()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var strings = app.SystemTypes.SystemStringType;
        var arrayType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var array = new LocalVariable("array", new Register(null, "array"), arrayType) { ParameterIndex = 0 };
        var reference = new LocalVariable("reference", new Register(null, "reference"), strings) { ParameterIndex = 1 };
        var count = new LocalVariable("count", new Register(null, "r15", 1));
        var merged = new LocalVariable("merged", new Register(null, "r15", 2));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Static, [arrayType, strings])
        {
            ParameterLocals = [array, reference], Locals = [array, reference, count, merged],
            ControlFlowGraph = new ISILControlFlowGraph([
                // Place the phi before the load, as loop layouts in real native methods do.
                new Instruction(0, OpCode.Phi, merged, reference, count),
                new Instruction(1, OpCode.Move, count, new MemoryOperand(array, addend: 24)),
                new Instruction(2, OpCode.Return),
            ]),
        };
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(count.Type, Is.SameAs(app.SystemTypes.SystemInt32Type),
            "an unrelated typed phi arm must not override the actual array-length load");
    }
}
