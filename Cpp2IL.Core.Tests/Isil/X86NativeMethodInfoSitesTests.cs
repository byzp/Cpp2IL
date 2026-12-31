using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Isil;

public class X86NativeMethodInfoSitesTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2022Game();

    [TestCase("4989ca41ff5208c3", true)] // Copy the exact entry MethodInfo, then dispatch.
    [TestCase("4889ca488b4200ffd0c3", true)]
    [TestCase("4889ca488b4208ffd0c3", true)]
    [TestCase("4989ca41ff5210c3", false)]
    [TestCase("4989ca4531d241ff5208c3", false)]
    [TestCase("4989ca41b20041ff5208c3", false)] // A partial write invalidates the complete pointer.
    [TestCase("4889ca4892ff5208c3", false)] // XCHG writes both tracked inputs.
    [TestCase("4989cae80000000041ff5208c3", false)]
    [TestCase("4989ca85d274034531d29041ff5208c3", false)]
    [TestCase("4989ca49c742080000000041ff5208c3", false)]
    [TestCase("4989ca4d89d349c742080000000041ff5308c3", false)]
    public void DispatchRequiresAnUnchangedCompleteMethodInfoOnEveryIncomingPath(string program, bool expected)
    {
        // No explicit parameters: Win64's hidden MethodInfo input is RCX.
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Dispatch",
            app.SystemTypes.SystemInt64Type, R.MethodAttributes.Public | R.MethodAttributes.Static, []);
        var body = Decode(program);
        var found = X86NativeMethodInfoSites.Find(body, context);
        Assert.That(found.Count, Is.EqualTo(expected ? 1 : 0));
        if (expected) Assert.That(found.Values.Single(), Is.SameAs(context));
    }

    [Test]
    public void BothBranchesMayRetainTheSameMethodInfo()
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Dispatch",
            app.SystemTypes.SystemInt64Type, R.MethodAttributes.Public | R.MethodAttributes.Static, []);
        var body = Decode("4989ca85d274034989ca41ff5208c3");
        Assert.That(X86NativeMethodInfoSites.Find(body, context).Values.Single(), Is.SameAs(context));
    }

    [Test]
    public void EarlierMetadataLayoutsDoNotTreatAnInvokerPointerAsAMethodEntry()
    {
        var old = TestGameLoader.LoadSimple2019Game();
        var context = new InjectedMethodAnalysisContext(old.SystemTypes.SystemObjectType, "Dispatch",
            old.SystemTypes.SystemInt64Type, R.MethodAttributes.Public | R.MethodAttributes.Static, []);
        Assert.That(X86NativeMethodInfoSites.Find(Decode("4989ca41ff5208c3"), context), Is.Empty);
        Assert.That(X86NativeMethodInfoSites.Find(Decode("4989ca41ff12c3"), context).Values.Single(), Is.SameAs(context));
    }

    [Test]
    public void PackedScalarConversionCanReachAnExactMetadataDispatchWithoutLosingItsSignedInput()
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Dispatch",
            app.SystemTypes.SystemInt64Type, R.MethodAttributes.Public | R.MethodAttributes.Static,
            [app.SystemTypes.SystemInt32Type]);
        // RDX is the hidden MethodInfo. Its method takes an integer in RCX,
        // so the converted XMM0 value is not an argument of this dispatch.
        var body = Decode("4989d2660f6ec10f5bc0f30f2cc041ff5208c3");
        var found = X86NativeMethodInfoSites.Find(body, context);
        Assert.That(found.Values.Single(), Is.SameAs(context));
        Assert.That(X86ScalarFloatResults.CanRepresent(body, 2, context, 32, icallSites: found), Is.True);
        var lifted = new X86InstructionSet().ConvertMethodInstructions(context, body);
        Assert.That(lifted.Any(instruction => instruction.OpCode == Cpp2IL.Core.ISIL.OpCode.NotImplemented), Is.False);
        Assert.That(lifted.Count(instruction => instruction.OpCode == Cpp2IL.Core.ISIL.OpCode.Int32ToFloatSingle), Is.EqualTo(1));
    }

    private static Instruction[] Decode(string hex)
    {
        var bytes = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var body = new List<Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        Assert.That(body.Any(instruction => instruction.IsInvalid), Is.False);
        return body.ToArray();
    }
}
