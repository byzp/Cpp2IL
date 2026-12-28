using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Tests.Isil;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeOutlinedHelperRecoveryTests
{
    private const string Floor = "4533c0f20f11442408488b54240848b9ffffffffffffff7f488bc24823c148b90000000000004043"
        + "483bd0410f95c0483bc1721748b9000000000000f07f483bc1766c488bcae900ffffff"
        + "48b9000000000000f03f483bc173194885c074504d85c0740af20f100500000000eb410f57c0eb3c"
        + "488bc2b93300000048c1e8342ac8b80100000048d3e048ffc848f7d04823c24889442408"
        + "f20f104424084d85c0740d483bc27408f20f5c0500000000c3";
    private const string QuietNaN = "48b80000000000000800480bc848894c2408f20f10442408c3";

    [TestCase("", true)]
    [TestCase("branch", false)]
    [TestCase("register", false)]
    [TestCase("mantissa", false)]
    [TestCase("rounding", false)]
    [TestCase("constant", false)]
    [TestCase("nan", false)]
    [TestCase("effect", false)]
    public void FloorRequiresTheWholeAlgorithmAndExactExceptionalPaths(string mismatch, bool expected)
    {
        var bytes = Floor;
        if (mismatch == "branch") bytes = bytes.Replace("483bc17217", "483bc17317");
        if (mismatch == "register") bytes = bytes.Replace("488bc24823c1", "488bc34823c1");
        if (mismatch == "mantissa") bytes = bytes.Replace("48c1e834", "48c1e833");
        if (mismatch == "rounding") bytes = bytes.Replace("f20f5c05", "f20f5805");
        if (mismatch == "effect") bytes = bytes.Substring(0, bytes.Length - 2) + "8901c3";
        var body = Decode(bytes);
        var canonical = Decode(Floor);
        Assert.That(NativeOutlinedHelperRecovery.IsUcrtFloorKernel(body,
            address => address == canonical[23].IPRelativeMemoryAddress ? 0xBFF0000000000000UL
                : address == canonical[42].IPRelativeMemoryAddress && mismatch != "constant" ? 0x3FF0000000000000UL : null,
            _ => Decode(mismatch == "nan" ? QuietNaN.Replace("00000800", "00000400") : QuietNaN)), Is.EqualTo(expected));
    }

    [Test]
    public void ProvenFloorKernelMatchesManagedRoundingForFiniteValuesZerosInfinityAndNaN()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(System.OperatingSystem.IsLinux() || System.OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var bytes = System.Convert.FromHexString(Floor).ToList();
        var body = Decode(Floor);
        var helperOffset = bytes.Count;
        bytes.AddRange(System.Convert.FromHexString(QuietNaN));
        var negativeOneOffset = bytes.Count; bytes.AddRange(System.BitConverter.GetBytes(-1.0));
        var oneOffset = bytes.Count; bytes.AddRange(System.BitConverter.GetBytes(1.0));
        FixDisplacement(body[15], helperOffset);
        FixDisplacement(body[23], negativeOneOffset);
        FixDisplacement(body[42], oneOffset);
        using var cpu = new X86PointerMemoryTests.NativeProgram(System.Convert.FromHexString("4883ec28e8050000004883c428c3").Concat(bytes).ToArray(), floating: true);
        var native = Marshal.GetDelegateForFunctionPointer<RoundDouble>(cpu.Address);
        foreach (var value in new[] { 0.0, -0.0, 0.25, -0.25, 1.0, -1.0, 1.75, -1.75,
            double.Epsilon, -double.Epsilon, 4503599627370495.5, 9007199254740992.0,
            double.MaxValue, double.MinValue, double.PositiveInfinity, double.NegativeInfinity, double.NaN })
        {
            var actual = native(value);
            if (double.IsNaN(value)) Assert.That(double.IsNaN(actual), Is.True);
            else Assert.That(System.BitConverter.DoubleToInt64Bits(actual), Is.EqualTo(System.BitConverter.DoubleToInt64Bits(System.Math.Floor(value))));
        }

        void FixDisplacement(Instruction instruction, int target)
        {
            var replacement = System.BitConverter.GetBytes(target - (int)instruction.NextIP);
            var start = (int)instruction.NextIP - 4;
            for (var i = 0; i < replacement.Length; i++) bytes[start + i] = replacement[i];
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double RoundDouble(double value);

    [TestCase("", true)]
    [TestCase("rounding mode", false)]
    [TestCase("digits", false)]
    [TestCase("value", false)]
    [TestCase("branch", false)]
    [TestCase("target", false)]
    public void RoundDigitsRequiresExactForwardingDefaultModeAndVerifiedExternalTargets(string mismatch, bool expected)
    {
        var bytes = "534883ec30803d00000000008bda0f297424200f28f07518488d0d00000000e800000000"
            + "f0830c2400c6050000000001488b0d0000000083b9e0000000007505e800000000"
            + "4533c94533c08bd30f28c60f287424204883c4305be900000000";
        if (mismatch == "rounding mode") bytes = bytes.Replace("4533c0", "41b801000000");
        if (mismatch == "digits") bytes = bytes.Replace("8bd3", "8bd0");
        if (mismatch == "value") bytes = bytes.Replace("0f28c6", "0f28c7");
        if (mismatch == "branch") bytes = bytes.Replace("7518", "7517");
        Assert.That(NativeOutlinedHelperRecovery.IsRoundDigitsWrapper(Decode(bytes),
            (index, _) => index is 2 or 7 or 8 or 10 or 11 or 14 || index == 22 && mismatch != "target"), Is.EqualTo(expected));
    }

    [TestCase("8b4308f20f100b488d542420", "f20f100b488d5424208b4308", true)]
    [TestCase("4889e90f29442430", "0f294424304889e9", true)]
    [TestCase("0f2807488d542420", "0f1007488d542420", true)]
    [TestCase("b80100000089c1", "89c1b801000000", false)]
    [TestCase("b00189c1", "89c1b001", false)]
    [TestCase("01c183d200", "83d20001c1", false)]
    [TestCase("894424208b4c2424", "8b4c242489442420", true)]
    [TestCase("894424208b4c2422", "8b4c242289442420", false)]
    [TestCase("89018b13", "8b138901", false)]
    [TestCase("4889c48b1424", "8b14244889c4", false)]
    [TestCase("0f3141b801000000", "41b8010000000f31", false)]
    [TestCase("f0830c2400", "830c2400", false)]
    [TestCase("648b01", "8b01", false)]
    public void CloneComparisonPreservesRegisterFlagsMemoryAndPrefixDependencies(string first, string second, bool equal)
    {
        Assert.That(NativeOutlinedHelperRecovery.AreEquivalentNativeBodies(Decode(first + "c3"), Decode(second + "c3")), Is.EqualTo(equal));
        Assert.That(NativeOutlinedHelperRecovery.AreEquivalentNativeBodies(Decode(second + "c3"), Decode(first + "c3")), Is.EqualTo(equal));
    }

    [TestCase("31c07505b801000000c3", "31c07505b802000000c3", false)]
    [TestCase("31c07505b801000000c3", "31c07405b801000000c3", false)]
    [TestCase("31c07505b801000000c3", "31c07500b801000000c3", false)]
    [TestCase("31c07505b801000000c3", "31c07505b801000000c3", true)]
    public void CloneComparisonPreservesControlFlowAndConstants(string first, string second, bool equal)
    {
        Assert.That(NativeOutlinedHelperRecovery.AreEquivalentNativeBodies(Decode(first), Decode(second)), Is.EqualTo(equal));
    }

    private static List<Instruction> Decode(string hex)
    {
        var bytes = System.Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var result = new List<Instruction>();
        while (decoder.IP < (ulong)bytes.Length) result.Add(decoder.Decode());
        return result;
    }
}
