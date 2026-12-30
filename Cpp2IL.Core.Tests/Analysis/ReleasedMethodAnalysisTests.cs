using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReleasedMethodAnalysisTests
{
    [Test]
    public void ReleasedLocalsAreCollectibleAndNativeStorageCanBeAnalyzedAgain()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new NativeMethod(app.SystemTypes.SystemObjectType)
        {
            RawBytes = new BinarySlice(Convert.FromHexString("4883EC284C89442408488954240C488B4424084883C428C3"))
        };
        var first = AnalyzeAndRelease(method);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        Assert.That(first.Locals.All(local => !local.IsAlive), Is.True, "released native locals must not stay rooted by the application");
        Assert.That(method.Parameters, Has.Count.EqualTo(3));
        Assert.That(method.RawBytes.Length, Is.GreaterThan(0));
        Assert.That(method.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo("Recovered"));
        Assert.That(method.GetExtraData<string[]>("IlGenerationIssues"), Is.EqualTo(new[] { "retained diagnostic" }));
        Assert.That(method.AnalysisWarnings, Is.EqualTo(new[] { "retained warning" }));
        method.AnalysisWarnings.Clear();
        var second = AnalyzeAndRelease(method);
        Assert.That(second.Instructions, Is.EqualTo(first.Instructions));
        Assert.That(second.Storage, Is.EqualTo(first.Storage), "stack byte extents must be recomputed after release");
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static (WeakReference[] Locals, string[] Instructions, KeyValuePair<string, int>[] Storage) AnalyzeAndRelease(NativeMethod method)
    {
        method.Analyze(allowLargeMethods: true);
        Assert.That(method.AnalysisWarnings, Is.Empty);
        var locals = method.Locals.Select(local => new WeakReference(local)).ToArray();
        Assert.That(locals, Is.Not.Empty);
        var instructions = method.ControlFlowGraph!.Instructions.Select(instruction => instruction.ToString()).ToArray();
        var storage = method.GetExtraData<Dictionary<string, int>>(NativeScalarStackStorage.SizesKey)!.ToArray();
        Assert.That(storage.Select(pair => pair.Value), Does.Contain(12));
        method.PutExtraData("IlRecoveryStatus", "Recovered");
        method.PutExtraData("IlGenerationIssues", new[] { "retained diagnostic" });
        method.AddWarning("retained warning");
        method.ReleaseAnalysisData();
        Assert.That(method.GetExtraData<Dictionary<string, List<StackOffset>>>(StackAnalyzer.StackSlotAccessesKey), Is.Null);
        return (locals, instructions, storage);
    }

    [TestCase("skipped")]
    [TestCase("abstract")]
    [TestCase("fatal")]
    public void BodyFillingReleasesAnalysisOnEveryExit(string exit)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var context = new NativeMethod(app.SystemTypes.SystemObjectType) { FailAddressRead = exit == "fatal" };
        var module = new ModuleDefinition(exit == "skipped" ? "System.dll" : "Release.dll",
            new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var definition = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64));
        if (exit == "abstract") definition.Attributes = A.MethodAttributes.Public | A.MethodAttributes.Virtual | A.MethodAttributes.Abstract;
        owner.Methods.Add(definition);
        var converted = new List<Instruction> { new(0, OpCode.Return, new Immediate(17)) };
        var graph = new ISILControlFlowGraph(converted);
        context.ControlFlowGraph = graph;
        context.DominatorInfo = new DominatorInfo(graph);
        context.Locals.Add(new LocalVariable("temporary", new Register(null, "temporary")));
        context.ParameterLocals.Add(context.Locals[0]);
        context.ParameterOperands.Add(new Immediate(23));
        context.PutExtraData(StackAnalyzer.StackSlotAccessesKey, new Dictionary<string, List<StackOffset>> { ["retained"] = [new StackOffset(8) { WidthBits = 64 }] });
        var output = new Output();
        if (exit == "fatal") Assert.Throws<OutOfMemoryException>(() => output.Fill(definition, context));
        else output.Fill(definition, context);
        Assert.That(context.Locals, Is.Empty);
        Assert.That(context.ParameterLocals, Is.Empty);
        Assert.That(context.ParameterOperands, Is.Empty);
        Assert.That(context.ControlFlowGraph, Is.Null);
        Assert.That(context.DominatorInfo, Is.Null);
        Assert.That(context.GetExtraData<Dictionary<string, List<StackOffset>>>(StackAnalyzer.StackSlotAccessesKey), Is.Null);
        if (exit == "fatal") Assert.That(context.GetExtraData<string>("IlRecoveryStatus"), Is.Null, "resource exhaustion must propagate without producing a recovery stub");
        else Assert.That(context.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo(exit == "skipped" ? "FrameworkStub" : "ExternalOrAbstract"));
    }

    private sealed class NativeMethod(TypeAnalysisContext owner)
        : InjectedMethodAnalysisContext(owner, "Run", owner.AppContext.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static,
            [new PointerTypeAnalysisContext(owner.AppContext.SystemTypes.SystemByteType),
                owner.AppContext.SystemTypes.SystemInt64Type, owner.AppContext.SystemTypes.SystemInt64Type])
    {
        internal bool FailAddressRead;
        public override ulong UnderlyingPointer => FailAddressRead ? throw new OutOfMemoryException("simulated resource exhaustion") : 0x1000UL;
    }

    private sealed class Output : AsmResolverDllOutputFormatIlRecovery
    {
        internal void Fill(MethodDefinition method, MethodAnalysisContext context) => FillMethodBody(method, context);
    }
}
