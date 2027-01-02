using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeDoubleRoundingRecoveryTests
{
    private const string Kernel = "4883ec380f57c90f29742420660f2fc1488d5424400f28f0724be8d9774a00f20f100d79323307660f2ec17a237521f20f10442440f2480f2cc0a8017469f20f58051a3333070f287424204883c438c3f20f58f10f28c60f287424204883c438e903994c00e88e774a00660f2e053e3d33077a237521f20f10442440f2480f2cc0a8017422f20f5c05d33233070f287424204883c438c3f20f5c35013233070f28c6e889544c000f287424204883c438c3";
    private const string Fraction = "48b9ffffffffffffff7ff20f114424084c8b4424080f28c8498bc04823c148b90000000000004043483bc1723548b9000000000000f07ff20f1102483bc17609f20f58c9e99200000048b800000000000000804c23c04c89442408f20f10442408c348b9000000000000f03f483bc1731e48b800000000000000804c23c04c89442408f20f10442408f20f1102eb4c498bc0b93300000048c1e8342ac8b80100000048d3e048ffc848f7d04923c04889442408f20f10542408660f2ecaf20f11127a1475120f57c0660f2fc17609f20f1005c2c3e806c3f20f5cca0f28c1c3";
    private const string Ceiling = "4533c0f20f11442408488b54240848b9ffffffffffffff7f488bc24823c148b90000000000004043483bd0410f95c0483bc1721748b9000000000000f07f483bc1767e488bcae9d96dffff48b9000000000000f03f483bc1732b4885c074624d85c0741748b800000000000000804889442408f20f10442408eb46f20f1005addde606eb3c488bc2b93300000048c1e8342ac8b80100000048d3e048ffc848f7d04823c24889442408f20f104424084d85c0750d483bc27408f20f58056fdde606c3";
    private const string QuietNaN = "48b80000000000000800480bc848894c2408f20f10442408c3";
    private const string Floor = "4533c0f20f11442408488b54240848b9ffffffffffffff7f488bc24823c148b90000000000004043483bd0410f95c0483bc1721748b9000000000000f07f483bc1766c488bcae9a129ffff48b9000000000000f03f483bc173194885c074504d85c0740af20f1005f4a3e606eb410f57c0eb3c488bc2b93300000048c1e8342ac8b80100000048d3e048ffc848f7d04823c24889442408f20f104424084d85c0740d483bc27408f20f5c054999e606c3";

    private static readonly Dictionary<ulong, ulong> Constants = new()
    {
        [0x18733B800] = 0x3FE0000000000000, [0x18733C310] = 0xBFE0000000000000,
        [0x18733B8C0] = 0x3FF0000000000000, [0x18733C1F0] = 0x8000000000000000,
        [0x18733C328] = 0xBFF0000000000000,
    };

    [TestCase("", true)]
    [TestCase("fraction", false)]
    [TestCase("second fraction", false)]
    [TestCase("floor", false)]
    [TestCase("ceiling", false)]
    [TestCase("half", false)]
    [TestCase("negative half", false)]
    [TestCase("one", false)]
    [TestCase("frame", false)]
    [TestCase("buffer", false)]
    [TestCase("parity", false)]
    [TestCase("unordered", false)]
    [TestCase("precision", false)]
    [TestCase("restore", false)]
    [TestCase("truncated", false)]
    public void EveryMidpointPathAndDependencyMustMatch(string mismatch, bool expected)
    {
        var body = Decode(Kernel, 0x180008560);
        var values = new Dictionary<ulong, ulong>(Constants);
        if (mismatch == "half") values[0x18733B800]++;
        if (mismatch == "negative half") values[0x18733C310]++;
        if (mismatch == "one") values[0x18733B8C0]++;
        if (mismatch == "truncated") body.RemoveAt(body.Count - 1);
        var index = mismatch switch { "frame" => 0, "buffer" => 4, "parity" => 14,
            "unordered" => 10, "precision" => 20, "restore" => 17, _ => -1 };
        if (index >= 0)
        {
            var instruction = body[index];
            if (mismatch is "buffer" or "restore") instruction.MemoryDisplacement64++;
            else if (mismatch == "unordered") instruction.NearBranch64++;
            else if (mismatch == "precision") instruction.Code = Code.Addss_xmm_xmmm32;
            else instruction.Immediate8++;
            body[index] = instruction;
        }
        var fractions = 0;
        Assert.That(NativeDoubleRoundingRecovery.IsKernel(body, address => values.GetValueOrDefault(address),
            (address, operation) => operation switch
            {
                "Fraction" => address == 0x1804AFD58 && ++fractions != (mismatch == "fraction" ? 1 : mismatch == "second fraction" ? 2 : -1),
                "Floor" => address == 0x1804D1EC8 && mismatch != "floor",
                "Ceiling" => address == 0x1804CDA90 && mismatch != "ceiling", _ => false,
            }), Is.EqualTo(expected));
    }

    [TestCase("", true)]
    [TestCase("constant", false)]
    [TestCase("sign", false)]
    [TestCase("nan", false)]
    [TestCase("mantissa", false)]
    [TestCase("output", false)]
    [TestCase("branch", false)]
    [TestCase("truncated", false)]
    public void FractionSplittingPreservesSignedZeroAndEveryOutput(string mismatch, bool expected)
    {
        var body = Decode(Fraction, 0x1804AFD58);
        var index = mismatch switch { "sign" => 0, "nan" => 13, "mantissa" => 31, "output" => 41, "branch" => 46, _ => -1 };
        if (index >= 0)
        {
            var instruction = body[index];
            if (mismatch == "sign") instruction.Immediate64--;
            if (mismatch == "nan") instruction.Code = Code.Subsd_xmm_xmmm64;
            if (mismatch == "mantissa") instruction.Immediate8++;
            if (mismatch == "output") instruction.MemoryDisplacement64++;
            if (mismatch == "branch") instruction.NearBranch64++;
            body[index] = instruction;
        }
        if (mismatch == "truncated") body.RemoveAt(body.Count - 1);
        Assert.That(NativeDoubleRoundingRecovery.IsFractionKernel(body,
            address => mismatch != "constant" && address == 0x18733C1F0 ? 0x8000000000000000UL : null), Is.EqualTo(expected));
    }

    [TestCase("", true)]
    [TestCase("one", false)]
    [TestCase("quiet", false)]
    [TestCase("quiet target", false)]
    [TestCase("negative zero", false)]
    [TestCase("threshold", false)]
    [TestCase("branch", false)]
    [TestCase("rounding", false)]
    public void CeilingPreservesTheExceptionalTailAndNegativeZero(string mismatch, bool expected)
    {
        var body = Decode(Ceiling, 0x1804CDA90); var quiet = Decode(QuietNaN, 0x1804C48B4);
        var index = mismatch switch { "negative zero" => 23, "threshold" => 6, "branch" => 18, "rounding" => 44, "quiet target" => 15, _ => -1 };
        if (index >= 0)
        {
            var instruction = body[index];
            if (mismatch is "negative zero" or "threshold") instruction.Immediate64++;
            if (mismatch is "branch" or "quiet target") instruction.NearBranch64++;
            if (mismatch == "rounding") instruction.Code = Code.Subsd_xmm_xmmm64;
            body[index] = instruction;
        }
        if (mismatch == "quiet") { var instruction = quiet[0]; instruction.Immediate64 >>= 1; quiet[0] = instruction; }
        Assert.That(NativeDoubleRoundingRecovery.IsCeilingKernel(body,
            address => mismatch != "one" && address == 0x18733B8C0 ? 0x3FF0000000000000UL : null,
            address => address == 0x1804C48B4 ? quiet : null), Is.EqualTo(expected));
    }

    [Test]
    public void NativeSerializedAndRecompiledRoundingAgreeAtBoundariesAndOverflow()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        using var cpu = new X86PointerMemoryTests.NativeProgram(NativeCode(), floating: true);
        var nativeDouble = Marshal.GetDelegateForFunctionPointer<RoundDouble>(cpu.CodeAddress);
        var nativeInteger = Marshal.GetDelegateForFunctionPointer<RoundInteger>(cpu.CodeAddress + 32);
        var module = new ModuleDefinition("RoundingFixture.dll", new AssemblyReference(typeof(object).Assembly.GetName().Name!, new Version(10, 0, 0, 0)));
        var assembly = new AssemblyDefinition("RoundingFixture", new Version(1, 0, 0, 0)); assembly.Modules.Add(module);
        NativeSingleRoundingEmitter.Prepare(module);
        var type = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        Add("Double", module.CorLibTypeFactory.Double, module.CorLibTypeFactory.Double, NativeSingleRoundingEmitter.GetPreparedDouble(module));
        Add("Integer", module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Single, NativeSingleRoundingEmitter.GetPreparedInteger(module));
        var original = FrameworkMethodAccessorTests.Image(assembly);
        var directory = Path.Combine(Path.GetTempPath(), "RoundingFixture" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, "RoundingFixture.dll"), original);
            var recompiled = FrameworkMethodAccessorTests.Recompile(directory, "RoundingFixture", []);
            foreach (var image in new[] { original, recompiled })
            {
                var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
                try
                {
                    var calls = loader.LoadFromStream(new MemoryStream(image)).GetType("Tests.Calls")!;
                    var doubles = new List<double> { 0.0, -0.0, double.Epsilon, -double.Epsilon, double.MaxValue, double.MinValue,
                        double.PositiveInfinity, double.NegativeInfinity, double.NaN,
                        BitConverter.Int64BitsToDouble(0x7ff0000000000001), BitConverter.Int64BitsToDouble(unchecked((long)0xfff0000000000001)) };
                    foreach (var midpoint in new[] { -2147483648.5, -16777216.5, -2.5, -1.5, -0.5, 0.5, 1.5, 2.5, 16777216.5, 2147483647.5 })
                        doubles.AddRange([Math.BitDecrement(midpoint), midpoint, Math.BitIncrement(midpoint)]);
                    foreach (var value in doubles)
                        Assert.That(BitConverter.DoubleToInt64Bits((double)calls.GetMethod("Double")!.Invoke(null, [value])!),
                            Is.EqualTo(BitConverter.DoubleToInt64Bits(nativeDouble(value))), $"double {BitConverter.DoubleToInt64Bits(value):X}");
                    foreach (var value in new[] { -0.0f, -0.5f, 0.5f, -1.5f, 1.5f, 2.5f, MathF.BitDecrement(0.5f), MathF.BitIncrement(0.5f),
                        -2147483648f, 2147483648f, float.MaxValue, float.MinValue, float.PositiveInfinity, float.NegativeInfinity, float.NaN })
                        Assert.That(calls.GetMethod("Integer")!.Invoke(null, [value]), Is.EqualTo(nativeInteger(value)));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }

        void Add(string name, TypeSignature result, TypeSignature parameter, MethodDefinition target)
        {
            var method = new MethodDefinition(name, A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(result, [parameter]));
            type.Methods.Add(method); method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); method.CilMethodBody.Instructions.Add(CilOpCodes.Call, target); method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
    }

    private static byte[] NativeCode()
    {
        var code = new byte[1100];
        var blocks = new[] { (Kernel, 0x180008560UL, 96), (Fraction, 0x1804AFD58UL, 288), (Floor, 0x1804D1EC8UL, 528),
            (Ceiling, 0x1804CDA90UL, 720), (QuietNaN, 0x1804C48B4UL, 928) };
        var addresses = blocks.ToDictionary(block => block.Item2, block => block.Item3);
        var constants = Constants.Keys.Select((address, index) => (address, offset: 960 + index * 8)).ToDictionary(pair => pair.address, pair => pair.offset);
        foreach (var pair in constants) BitConverter.GetBytes(Constants[pair.Key]).CopyTo(code, pair.Value);
        foreach (var (hex, address, offset) in blocks)
        {
            var bytes = Convert.FromHexString(hex); bytes.CopyTo(code, offset);
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
            while (decoder.IP < address + (ulong)bytes.Length)
            {
                var instruction = decoder.Decode(); var fields = decoder.GetConstantOffsets(instruction);
                Assert.That(instruction.IsInvalid, Is.False);
                var start = offset + (int)(instruction.IP - address); var next = offset + (int)(instruction.NextIP - address);
                if (instruction.IsIPRelativeMemoryOperand)
                    BitConverter.GetBytes(constants[instruction.IPRelativeMemoryAddress] - next).CopyTo(code, start + fields.DisplacementOffset);
                if (instruction.FlowControl is FlowControl.Call or FlowControl.UnconditionalBranch
                    && (instruction.NearBranchTarget < address || instruction.NearBranchTarget >= address + (ulong)bytes.Length))
                {
                    Assert.That(addresses.ContainsKey(instruction.NearBranchTarget), Is.True, $"unbound native target {instruction.NearBranchTarget:X}");
                    var destination = addresses[instruction.NearBranchTarget];
                    BitConverter.GetBytes(destination - next).CopyTo(code, start + fields.ImmediateOffset);
                }
            }
        }
        Convert.FromHexString("4883ec28e8570000004883c428c3").CopyTo(code, 0);
        Convert.FromHexString("4883ec28f30f5ac0e833000000f20f2cc04883c428c3").CopyTo(code, 32);
        return code;
    }

    private static List<Instruction> Decode(string hex, ulong address)
    {
        var bytes = Convert.FromHexString(hex); var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var instructions = new List<Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) instructions.Add(decoder.Decode()); return instructions;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double RoundDouble(double value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int RoundInteger(float value);
}
