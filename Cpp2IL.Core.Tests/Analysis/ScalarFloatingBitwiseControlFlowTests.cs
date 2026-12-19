using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarFloatingBitwiseControlFlowTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, "choice")]
    [TestCase(true, "choice")]
    [TestCase(false, "merge")]
    [TestCase(true, "merge")]
    [TestCase(false, "loop")]
    [TestCase(true, "loop")]
    public void BranchesMergesAndLoopsPreserveNativeFloatingBitsInRecompiledCSharp(bool wide, string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 Linux or Windows CPU.");
        var bitwise = Convert.FromHexString((wide ? "66" : "") + "0f54c1");
        var program = Convert.FromHexString("4585c0").ToList();
        if (kind == "choice")
        {
            program.AddRange(new byte[] { 0x74, (byte)(bitwise.Length + 1) });
            program.AddRange(bitwise); program.Add(0xc3);
            program.AddRange(Convert.FromHexString((wide ? "66" : "") + "0f56c1c3"));
        }
        else if (kind == "merge")
        {
            program.AddRange(Convert.FromHexString("7406" + (wide ? "f2" : "f3") + "0f10d0eb04" + (wide ? "f2" : "f3") + "0f10d1"));
            program.AddRange(Convert.FromHexString((wide ? "66" : "") + "0f54c2c3"));
        }
        else
        {
            program.AddRange(new byte[] { 0x7e, (byte)(bitwise.Length + 5) });
            program.AddRange(Convert.FromHexString((wide ? "66" : "") + "0f57c1"));
            program.AddRange(Convert.FromHexString("41ffc875")); program.Add(unchecked((byte)-(bitwise.Length + 5))); program.Add(0xc3);
        }
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", scalar,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar, scalar, app.SystemTypes.SystemInt32Type]);
        context.RawBytes = new BinarySlice(program.ToArray());
        NativeReturnBufferMethodTests.Lift(context, program.ToArray());
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.FloatBitwise), Is.EqualTo(kind == "choice" ? 2 : 1));
        var assembly = new AssemblyDefinition("BranchFloatingBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("BranchFloatingBits.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var signature = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(signature, [signature, signature, module.CorLibTypeFactory.Int32])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(Reflection.Assembly.Load).ToArray();
        // The integer is the first SysV GPR argument and the third Windows one.
        using var cpu = new X86PointerMemoryTests.NativeProgram((OperatingSystem.IsWindows() ? Array.Empty<byte>() : Convert.FromHexString("4989f8")).Concat(program).ToArray());
        ulong[] bits = wide ? [0, 0x8000000000000000, 1, 0x3ff0000000000000, 0xbff0000000000000,
                0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0x7ff0123456789abc, 0x7fffffffffffffff]
            : [0, 0x80000000, 1, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 0x7fffffff];
        foreach (var first in bits) foreach (var second in bits) foreach (var condition in new[] { -1, 0, 1, 2, 3 })
        {
            object left = wide ? BitConverter.Int64BitsToDouble(unchecked((long)first)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)first));
            object right = wide ? BitConverter.Int64BitsToDouble(unchecked((long)second)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)second));
            var expected = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits(Marshal.GetDelegateForFunctionPointer<Double>(cpu.Address)((double)left, (double)right, condition)))
                : unchecked((uint)BitConverter.SingleToInt32Bits(Marshal.GetDelegateForFunctionPointer<Single>(cpu.Address)((float)left, (float)right, condition)));
            foreach (var image in images)
            {
                var result = image.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [left, right, condition])!;
                var actual = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result)) : unchecked((uint)BitConverter.SingleToInt32Bits((float)result));
                Assert.That(actual, Is.EqualTo(expected), $"{wide}/{kind}/{first:X16}/{second:X16}/{condition}/{image.GetName().Name}");
            }
        }
    }

    [TestCase("4585c07404f30f10d10f54c2c3")]
    [TestCase("660f54c1f30f10c14585c075f3c3", true)]
    [TestCase("0f54c14585c074030f1101c3")]
    [TestCase("0f54c14585c074060f28d80f1119c3")]
    [TestCase("0f54c1e800000000c3")]
    [TestCase("e8000000000f54c1c3")]
    [TestCase("0f54c14585c074030fae01c3")]
    [TestCase("4585c074010f54c1c3")]
    [TestCase("0f54c1e9ffffff7f")]
    [TestCase("0f54c17400")]
    public void UnknownReachingDefinitionsAndObservedHighLanesKeepDiagnostics(string program, bool wide = false)
    {
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", scalar,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar, scalar, app.SystemTypes.SystemInt32Type]);
        Assert.That(X86ScalarFloatingBitwise.Find(Decode(program), context), Is.Empty);
    }

    [TestCase("0f54c14585c074030f54c1c3", 2)]
    [TestCase("0f54c10f57c0e800000000c3", 1)]
    [TestCase("e800000000f30f1001f30f100a0f54c1c3", 1)]
    [TestCase("4585c07406f30f10d1eb030f57d20f54c2c3", 1)]
    public void KnownDefinitionsAndReplacementBeforeCallsCanUseScalarBitwise(string program, int count)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemSingleType, app.SystemTypes.SystemSingleType]);
        Assert.That(X86ScalarFloatingBitwise.Find(Decode(program), context), Has.Count.EqualTo(count));
    }

    private static Native.Instruction[] Decode(string program)
    {
        var bytes = Convert.FromHexString(program); var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        var result = new List<Native.Instruction>(); while (decoder.IP < (ulong)bytes.Length) result.Add(decoder.Decode()); return result.ToArray();
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float Single(float first, float second, int condition);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double Double(double first, double second, int condition);
}
