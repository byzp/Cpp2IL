using System;
using System.IO;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeArrayInputContractTests
{
    [TestCase(true, Register.RCX, false, false)]
    [TestCase(true, Register.RDX, false, false)]
    [TestCase(true, Register.R8, false, false)]
    [TestCase(true, Register.R9, false, true)]
    [TestCase(false, Register.RCX, false, false)]
    [TestCase(false, Register.RDX, false, false)]
    [TestCase(false, Register.R8, false, true)]
    [TestCase(false, Register.R9, false, true)]
    [TestCase(true, Register.R9, true, false)]
    [TestCase(false, Register.R8, true, false)]
    public void CheckedAccessContractsKeepTheirInputsAndDoNotGuessAClobber(bool store, Register register, bool readAfterCall, bool ignored)
    {
        var (app, address) = Application(store, readAfterCall);
        Assert.That(X86RegisterInputs.ForApplication(app)!.DoesNotRead(address, register), Is.EqualTo(ignored));
        Assert.That(X86RegisterInputs.ForApplication(app)!.DoesNotRead(address, register), Is.EqualTo(ignored), "cached proof agrees");
    }

    [TestCase("body")]
    [TestCase("exception")]
    public void AnIncompleteAccessOrAnUnprovenBoundsExceptionHasNoInputContract(string mismatch)
    {
        var (app, address) = Application(true, false, mismatch);
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, address - 0x300, Register.R9), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void APreviouslyProvenFreshThrowCutsOffTrapPaddingAndCanStrengthenAShallowNegativeResult(bool earlierNegative)
    {
        var (app, address) = Application(true, false, "throw");
        var target = address - 0x300 + (ulong)NativeArrayHelperTests.StoreReference.Length - 1;
        if (earlierNegative) app.NonReturningFunctionsByAddress[target] = false;
        Assert.That(X86RegisterInputs.ForApplication(app)!.DoesNotRead(address, Register.R9), Is.True);
        Assert.That(app.NonReturningFunctionsByAddress[target], Is.True);
    }

    private static (Cpp2IL.Core.Model.Contexts.ApplicationAnalysisContext App, ulong Address) Application(bool store, bool readAfterCall, string mismatch = "")
    {
        var app = TestGameLoader.LoadSimple2019Game();
        app.GetOrCreateKeyFunctionAddresses();
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var raw = new byte[0x800]; original.GetRawBinaryContent().CopyTo(raw);
        const int section = 0x98 + 240 + 40;
        BitConverter.GetBytes(0x400u).CopyTo(raw, section + 8);
        BitConverter.GetBytes(0x400u).CopyTo(raw, section + 16);
        BitConverter.GetBytes(0x400u).CopyTo(raw, section + 20);
        BitConverter.GetBytes(0x60000020u).CopyTo(raw, section + 36);
        var body = store ? (byte[])NativeArrayHelperTests.StoreReference.Clone()
            : Convert.FromHexString("4883ec283b5118730a488b44d1204883c428c3e800000000cc");
        var helper = NativeArrayHelperRecovery.MatchBody(body, imageBase + 0x2000)!;
        app.ThrowHelperNamesByAddress[helper.BoundsRaiser] = mismatch == "exception" ? "System.ArgumentException" : "System.IndexOutOfRangeException";
        if (mismatch == "body") body[0] ^= 1;
        body.CopyTo(raw, 0x400);
        var caller = readAfterCall ? Convert.FromHexString(store ? "e8000000004c89c8c3" : "e8000000004c89c0c3") : Convert.FromHexString("e800000000c3");
        if (mismatch == "throw") caller[5] = 0xcc;
        BitConverter.GetBytes(-0x305 + (mismatch == "throw" ? body.Length - 1 : 0)).CopyTo(caller, 1);
        caller.CopyTo(raw, 0x700);
        using var stream = new MemoryStream(raw, 0, raw.Length, false, true);
        var pe = new PE(stream);
        typeof(LibCpp2IlContext).GetProperty(nameof(LibCpp2IlContext.Binary))!.SetValue(app.LibCpp2IlContext, pe);
        app.MethodsByAddress.Remove(imageBase + 0x2000);
        return (app, imageBase + 0x2300);
    }
}
