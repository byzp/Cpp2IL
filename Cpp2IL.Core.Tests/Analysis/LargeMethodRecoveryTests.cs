using System;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class LargeMethodRecoveryTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void FullRecoveryAnalyzesLargeMethodsAndRetriesEarlierSizeSkips(bool previouslySkipped)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var bytes = Enumerable.Repeat((byte)0x90, Math.Max(35000, MethodAnalysisContext.MaxMethodSizeBytes + 1))
            .Append((byte)0xC3).ToArray();
        var method = new NativeFixture(app.SystemTypes.SystemObjectType, bytes);
        if (previouslySkipped)
        {
            method.Analyze();
            Assert.That(method.ConvertedIsil, Is.Empty);
            Assert.That(method.GetExtraData<string>("AnalysisSkippedForSize"), Is.EqualTo("SizeLimit"));
        }
        method.Analyze(allowLargeMethods: true);
        Assert.That(method.ConvertedIsil, Is.Not.Empty);
        Assert.That(method.ControlFlowGraph, Is.Not.Null);
        Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Return), Is.True);
        Assert.That(method.GetExtraData<string>("AnalysisSkippedForSize"), Is.Null);
    }

    private sealed class NativeFixture : InjectedMethodAnalysisContext
    {
        public override ulong UnderlyingPointer => 0x1000;
        public NativeFixture(TypeAnalysisContext owner, byte[] bytes)
            : base(owner, "LargeNative", owner.AppContext.SystemTypes.SystemVoidType,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        {
            RawBytes = new BinarySlice(bytes);
        }
    }
}
