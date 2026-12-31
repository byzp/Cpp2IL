using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Analysis;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86FrameCloneProofTests
{
    private const string Canonical = "48895c24084883ec28b80700000089442448b809000000894424408b442448334424404883c428488b5c2408c3";
    private const string Clone = "48895c240848895424104883ec28b80700000089442440b809000000894424388b442440334424384883c428488b5c2408c3";

    [TestCase("", true)]
    [TestCase("metadata slot", false)]
    [TestCase("metadata register", false)]
    [TestCase("home map", false)]
    [TestCase("wide read", false)]
    [TestCase("address", false)]
    [TestCase("stack restore", false)]
    [TestCase("effect", false)]
    [TestCase("truncated", false)]
    [TestCase("unused suffix", false)]
    [TestCase("callee cleanup", false)]
    [TestCase("implicit stack", false)]
    public void CompleteFrameMatchingRequiresIndependentHomesAndEveryEffect(string reason, bool expected)
    {
        var original = Canonical; var clone = Clone;
        if (reason == "metadata slot") clone = clone.Replace("4889542410", "4889542418");
        if (reason == "metadata register") clone = clone.Replace("4889542410", "48894c2410");
        if (reason == "home map") clone = clone.Replace("8b442440", "8b44243c");
        if (reason == "wide read") { original = original.Replace("8b442448", "488b442448"); clone = clone.Replace("8b442440", "488b442440"); }
        if (reason == "address") { original = original.Replace("8b442448", "488d442448"); clone = clone.Replace("8b442440", "488d442440"); }
        if (reason == "stack restore") clone = clone.Replace("4883c428", "4883c420");
        if (reason == "effect") clone = clone.Replace("b809000000", "b808000000");
        if (reason == "truncated") clone = clone[..^2];
        if (reason == "unused suffix") clone += "90";
        if (reason == "callee cleanup") { original = original[..^2] + "c21000"; clone = clone[..^2] + "c21000"; }
        if (reason == "implicit stack") { original = original.Replace("4883ec28", "4883ec286a01"); clone = clone.Replace("4883ec28", "4883ec286a01"); }
        var result = X86FrameCloneProof.Match(Decode(clone), Decode(original));
        Assert.That(result != null, Is.EqualTo(expected));
        if (result != null)
        {
            Assert.That(result.Homes.Count, Is.EqualTo(2));
            Assert.That(result.Homes[32], Is.EqualTo(24)); Assert.That(result.Homes[24], Is.EqualTo(16));
            Assert.That(result.MetadataHome, Is.EqualTo(16));
        }
    }

    [Test]
    public void AConsistentRelocationCannotMakeAnIncomingHomeInitialized()
    {
        var original = Canonical.Replace("b80700000089442448", "8b44244889442448");
        var clone = Clone.Replace("b80700000089442440", "8b44244089442440");
        Assert.That(X86FrameCloneProof.Match(Decode(clone), Decode(original)), Is.Null);
    }

    [Test]
    public void UnchangedNativeBodiesAgreeForArbitraryHiddenMetadata()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var prefix = Convert.FromHexString("4883ec28e8050000004883c428c3");
        using var original = new X86PointerMemoryTests.NativeProgram(prefix.Concat(Convert.FromHexString(Canonical)).ToArray());
        using var clone = new X86PointerMemoryTests.NativeProgram(prefix.Concat(Convert.FromHexString(Clone)).ToArray());
        var first = Marshal.GetDelegateForFunctionPointer<Hash>(original.Address);
        var second = Marshal.GetDelegateForFunctionPointer<Hash>(clone.Address);
        foreach (var metadata in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL })
        {
            Assert.That(first(0, metadata), Is.EqualTo(14));
            Assert.That(second(0, metadata), Is.EqualTo(first(0, metadata)));
        }
    }

    [TestCase("", true)]
    [TestCase("read shadow", false)]
    [TestCase("write shadow", false)]
    [TestCase("shadow address", false)]
    [TestCase("passed stack", false)]
    [TestCase("unbalanced", false)]
    [TestCase("published stack", false)]
    [TestCase("pushed stack", false)]
    [TestCase("partial alias", false)]
    [TestCase("stack index", false)]
    public void TheCallerMustLeaveAllOutgoingShadowBytesUnobserved(string reason, bool expected)
    {
        var before = reason switch
        {
            "write shadow" => "89442410",
            "shadow address" or "passed stack" => "488d4c2410",
            "published stack" => "488922",
            "pushed stack" => "544883c408",
            "partial alias" => "89e348891a",
            "stack index" => "4889e38b041a",
            _ => "",
        };
        var after = reason == "read shadow" ? "8b442410" : "";
        var bytes = Convert.FromHexString("48895c24084883ec28" + before + "e800000000" + after
            + (reason == "unbalanced" ? "4883c420" : "4883c428") + "488b5c2408c3");
        var body = Decode(Convert.ToHexString(bytes));
        var call = body.Single(instruction => instruction.FlowControl == FlowControl.Call);
        Assert.That(NativeFramedCloneRecovery.CallerShadowUnused(body, call.NearBranchTarget), Is.EqualTo(expected));
    }

    private static Instruction[] Decode(string hex)
    {
        var bytes = Convert.FromHexString(hex); var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = 0x1000; var result = new List<Instruction>();
        while (decoder.IP < 0x1000 + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int Hash(long receiver, long metadata);
}
