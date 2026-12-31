using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2ILInjected;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeSingleRoundingRecoveryTests
{
    private const string Kernel = "4883ec380f29742420488d5424480f28f00f57c90f2ff10f57c0f30f5ac6724fe813774a00660f2e05b33133077a277525f20f10442448f2480f2cc0660f5ac0a8017471f30f5805083033070f287424204883c438c3f30f5835f22d33070f28c60f287424204883c438e9e9984c00e8c4764a00660f2e05743c33077a277525f20f10442448f2480f2cc0660f5ac0a8017422f30f5c05b92f33070f287424204883c438c3f30f5c35a32d33070f28c6e83b864c000f287424204883c438c3";
    [TestCase("", true)]
    [TestCase("fraction call", false)]
    [TestCase("second fraction call", false)]
    [TestCase("fraction buffer", false)]
    [TestCase("positive half", false)]
    [TestCase("negative half", false)]
    [TestCase("single half", false)]
    [TestCase("single one", false)]
    [TestCase("floor", false)]
    [TestCase("ceiling", false)]
    [TestCase("unordered branch", false)]
    [TestCase("parity", false)]
    [TestCase("precision", false)]
    [TestCase("restore", false)]
    [TestCase("frame", false)]
    [TestCase("truncated", false)]
    public void TheCompleteMidpointAlgorithmAndAllDependenciesMustBeProven(string mismatch, bool expected)
    {
        var body = Decode();
        var constants = new Dictionary<ulong,ulong> { [0x18733B800] = 0x3FE0000000000000, [0x18733C310] = 0xBFE0000000000000,
            [0x18733B674] = 0x3F800000, [0x18733B470] = 0x3F000000 };
        if (mismatch == "positive half") constants[0x18733B800]++;
        if (mismatch == "negative half") constants[0x18733C310]++;
        if (mismatch == "single half") constants[0x18733B470]++;
        if (mismatch == "single one") constants[0x18733B674]++;
        if (mismatch == "truncated") body.RemoveAt(body.Count - 1);
        if (mismatch is "fraction buffer" or "unordered branch" or "parity" or "precision" or "restore" or "frame") {
            var index = mismatch switch { "fraction buffer" => 2, "unordered branch" => 11, "parity" => 16, "precision" => 22, "restore" => 19, _ => 20 };
            var instruction = body[index];
            if (mismatch is "fraction buffer" or "restore") instruction.MemoryDisplacement64++;
            if (mismatch == "unordered branch") instruction.NearBranch64++;
            if (mismatch == "parity") instruction.Immediate8 = 2;
            if (mismatch == "precision") instruction.Code = Code.Addsd_xmm_xmmm64;
            if (mismatch == "frame") instruction.Immediate8 = 0x40;
            body[index] = instruction;
        }
        var modfCalls = 0;
        Assert.That(NativeSingleRoundingRecovery.IsKernel(body,
            (address,width) => constants.TryGetValue(address,out var value) ? value : null,
            (address,operation) => operation switch {
                "ModF" => ++modfCalls != (mismatch == "second fraction call" ? 2 : mismatch == "fraction call" ? 1 : -1) && address == 0x1804AFD58,
                "Floor" => mismatch != "floor" && address == 0x1804D1F78,
                "Ceiling" => mismatch != "ceiling" && address == 0x1804D0D10,
                _ => false }), Is.EqualTo(expected));
    }

    private const string Ceiling = "4533c0f30f114424088b5424088bc20fbaf01f3bd0410f95c03d0000804b720e3d0000807f76658bcae9923bffff3d0000803f732385c074534585c07410c744240800000080f30f10442408eb3ef30f10050ea9e606eb348bc2b996000000c1e8172bc8b801000000d3e0ffc8f7d023c289442408f30f104424084585c0750c3bd07408f30f5805d8a8e606c3";
    [TestCase("", true)]
    [TestCase("constant", false)]
    [TestCase("quiet bit", false)]
    [TestCase("quiet slot", false)]
    [TestCase("quiet tail", false)]
    [TestCase("sign", false)]
    [TestCase("threshold", false)]
    [TestCase("nan classification", false)]
    [TestCase("negative zero", false)]
    [TestCase("branch", false)]
    [TestCase("mask", false)]
    [TestCase("scratch", false)]
    [TestCase("return", false)]
    public void LeafCeilingMustPreserveBitMasksNegativeZeroAndTheQuietNaNTail(string mismatch, bool expected)
    {
        var body = Decode(Ceiling, 0x1804D0D10);
        var quiet = Decode("0fbae916894c2408f30f10442408c3", 0x1804C48D0);
        if (mismatch is "quiet bit" or "quiet slot") {
            var index = mismatch == "quiet bit" ? 0 : 1; var instruction = quiet[index];
            if (index == 0) instruction.Immediate8 = 21; else instruction.MemoryDisplacement64++;
            quiet[index] = instruction;
        }
        var changedIndex = mismatch switch { "quiet tail" => 12, "sign" => 4, "threshold" => 7, "nan classification" => 9,
            "negative zero" => 19, "branch" => 18, "mask" => 25, "scratch" => 33, "return" => 40, _ => -1 };
        if (changedIndex >= 0) {
            var instruction = body[changedIndex];
            if (mismatch is "quiet tail" or "branch") instruction.NearBranch64++;
            else if (mismatch == "sign") instruction.Immediate8 = 30;
            else if (mismatch == "scratch") instruction.MemoryDisplacement64++;
            else if (mismatch == "return") instruction.Code = Code.Int3;
            else instruction.Immediate32++;
            body[changedIndex] = instruction;
        }
        Assert.That(NativeSingleRoundingRecovery.IsCeilingKernel(body,
            address => mismatch != "constant" && address == 0x18733B674 ? 0x3F800000U : null,
            address => address == 0x1804C48D0 ? quiet : null), Is.EqualTo(expected));
    }

    private static List<Instruction> Decode(string hex, ulong address)
    {
        var bytes = Convert.FromHexString(hex); var decoder = Decoder.Create(64,new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) body.Add(decoder.Decode()); return body;
    }

    [TestCase(0.49999997f, 1f)]
    [TestCase(-0.49999997f, -1f)]
    [TestCase(0.5f, 0f)]
    [TestCase(-0.5f, -0.0f)]
    [TestCase(1.5f, 2f)]
    [TestCase(2.5f, 2f)]
    [TestCase(-1.5f, -2f)]
    [TestCase(-2.5f, -2f)]
    public void NativeSinglePrecisionShiftMustRemainBeforeFloorAndCeiling(float value, float expected)
    {
        Assert.That(NativeSingleRounding.Round(value), Is.EqualTo(expected));
    }

    [Test]
    public void NativeZeroPathsPreserveTheirActualSign()
    {
        Assert.That(BitConverter.SingleToInt32Bits(NativeSingleRounding.Round(-0.0f)), Is.Zero);
        Assert.That(BitConverter.SingleToInt32Bits(NativeSingleRounding.Round(-0.5f)), Is.EqualTo(unchecked((int)0x80000000)));
    }

    private static List<Instruction> Decode()
    {
        var bytes = Convert.FromHexString(Kernel); var decoder = Decoder.Create(64,new ByteArrayCodeReader(bytes)); decoder.IP = 0x180008620;
        var body = new List<Instruction>(); while (decoder.IP < 0x180008620UL + (ulong)bytes.Length) body.Add(decoder.Decode()); return body;
    }
}
