using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class LocalTypePropagationTests
{
    [Test]
    public void LongBackwardCopyChainSettlesWithoutRepeatingMetadataResolution()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var locals = Enumerable.Range(0, 4096)
            .Select(index => new LocalVariable("copy" + index, new Register(index, "rax", index)))
            .ToList();
        var body = new List<Instruction>();
        for (var index = 0; index < locals.Count - 1; index++)
            body.Add(new Instruction(index, OpCode.Move, locals[index], locals[index + 1]));
        body.Add(new Instruction(body.Count, OpCode.Move, locals[^1], new StringLiteral("value")));
        body.Add(new Instruction(body.Count, OpCode.Return));
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Copies",
            app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(body),
            Locals = locals,
            ParameterLocals = [],
        };
        var previousLimit = LocalVariables.MaxTypePropagationLoopCount;
        try
        {
            LocalVariables.MaxTypePropagationLoopCount = 3;
            LocalVariables.ResolveTypesAndFields(method);
            Assert.That(locals.Select(local => local.Type), Is.All.SameAs(app.SystemTypes.SystemStringType));
        }
        finally
        {
            LocalVariables.MaxTypePropagationLoopCount = previousLimit;
        }
    }
}
