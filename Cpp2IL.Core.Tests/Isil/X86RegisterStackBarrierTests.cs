using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.OutputFormats;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86RegisterStackBarrierTests
{
    [TestCase(32)]
    [TestCase(64)]
    public void ImmediateAndRegisterZeroFencesKeepTheirPathsAndNativeReturnBitsThroughCSharp(int width)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var registerFence = width == 32 ? "f0 09 1c 24" : "f0 48 09 1c 24";
        var program = "53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 33 db 48 85 d2 75 "
            + (width == 32 ? "04 " : "05 ") + registerFence + " 4c 89 c0 48 83 c4 20 5b c3";
        Assert.That(X86StackBarrierRecovery.Find(Decode(program)), Has.Count.EqualTo(2));
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var types = X86PointerMemoryTests.Compile(app, [("RegisterStackFence", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("48 83 ec 28 e8 05 00 00 00 48 83 c4 28 c3 " + program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (NativeCall)type.GetMethod("RegisterStackFence")!.CreateDelegate(typeof(NativeCall));
            foreach (var condition in new[] { 0L, 1L, -1L, long.MinValue })
            foreach (var bits in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL })
                Assert.That(recovered(null, condition, bits), Is.EqualTo(native(null, condition, bits)));
        }
    }

    [TestCase("33 db")]
    [TestCase("48 33 db")]
    [TestCase("2b db")]
    [TestCase("bb 00 00 00 00")]
    [TestCase("48 bb 00 00 00 00 00 00 00 00")]
    [TestCase("48 c7 c3 00 00 00 00")]
    [TestCase("83 e3 00")]
    [TestCase("48 85 d2 75 04 33 db eb 05 bb 00 00 00 00")]
    [TestCase("33 c0 8b d8")]
    [TestCase("48 33 c0 48 8b d8")]
    [TestCase("33 db e8 00 10 00 00")]
    public void CompleteZeroDefinitionsAndSavedRegistersEstablishTheFence(string prefix)
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 " + prefix + " f0 09 1c 24 48 83 c4 20 5b c3")), Has.Count.EqualTo(1));

    [TestCase(32)]
    [TestCase(64)]
    public void ABackEdgeRetainsZeroOnlyWhenEveryIterationPreservesIt(int width)
    {
        var fence = width == 32 ? "f0 09 1c 24" : "f0 48 09 1c 24";
        var branch = width == 32 ? "f7" : "f6";
        var body = "53 48 83 ec 20 33 db " + fence + " 48 85 d2 75 " + branch + " 48 83 c4 20 5b c3";
        Assert.That(X86StackBarrierRecovery.Find(Decode(body)), Has.Count.EqualTo(1));
        var changed = "53 48 83 ec 20 33 db " + fence + " ff c3 48 85 d2 75 "
            + (width == 32 ? "f5" : "f4") + " 48 83 c4 20 5b c3";
        Assert.That(X86StackBarrierRecovery.Find(Decode(changed)), Is.Empty, "a later iteration can use a nonzero value");
    }

    [TestCase(0x4000UL)]
    [TestCase(0x5000UL)]
    public void AllRecoveredSwitchEntriesMustEstablishTheRegisterValue(ulong target)
    {
        var body = Decode("53 48 83 ec 20 ff e0", 0x1000)
            .Concat(Decode("33 db e9 00 00 00 00", 0x4000)).Concat(Decode("bb 01 00 00 00 e9 00 00 00 00", 0x5000))
            .Concat(Decode("f0 09 1c 24 48 83 c4 20 5b c3", 0x6000)).ToList();
        var firstJump = body.FindIndex(instruction => instruction.IP == 0x4002);
        var secondJump = body.FindIndex(instruction => instruction.IP == 0x5005);
        var jump = Instruction.CreateBranch(Code.Jmp_rel32_64, 0x6000); jump.IP = 0x4002; body[firstJump] = jump;
        jump = Instruction.CreateBranch(Code.Jmp_rel32_64, 0x6000); jump.IP = 0x5005; body[secondJump] = jump;
        var table = new Dictionary<int, ulong[]> { [2] = target == 0x4000 ? [0x4000] : [0x4000, 0x5000] };
        Assert.That(X86StackBarrierRecovery.FindWithCalls(body, null, switchTargets: table).Count, Is.EqualTo(target == 0x4000 ? 1 : 0));
    }

    [TestCase("48 85 d2 75 02 33 db")]
    [TestCase("bb 01 00 00 00")]
    [TestCase("33 db b3 01")]
    [TestCase("33 db 66 bb 00 00")]
    [TestCase("30 db")]
    [TestCase("33 db 8b d9")]
    [TestCase("33 db 0f 45 d9")]
    [TestCase("")]
    public void BypassPathsUnknownInputsAndPartialWritesKeepTheNativeOperation(string prefix)
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 " + prefix + " f0 09 1c 24 48 83 c4 20 5b c3")), Is.Empty);

    [Test]
    public void AReturningCallInvalidatesTheVolatileZeroRegister()
        => Assert.That(X86StackBarrierRecovery.Find(Decode("48 83 ec 28 33 c0 e8 00 10 00 00 f0 09 04 24 48 83 c4 28 c3")), Is.Empty);

    [Test]
    public void AZeroWrittenAfterTheOperationDoesNotProveItsEarlierInput()
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 f0 09 1c 24 33 db 48 83 c4 20 5b c3")), Is.Empty);

    [TestCase(true, 1)]
    [TestCase(false, 0)]
    public void PreservingTheIndexRegisterDependsOnTheActualCallingConvention(bool windows, int fences)
        => Assert.That(X86StackBarrierRecovery.FindWithCalls(Decode("57 48 83 ec 20 33 ff e8 00 10 00 00 f0 09 3c 24 48 83 c4 20 5f c3"),
            null, windowsAbi: windows).Count, Is.EqualTo(fences));

    [TestCase("0f 94 c0")]
    [TestCase("9f")]
    public void ProvenZeroDoesNotAuthorizeErasingObservedFlags(string use)
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 33 db f0 09 1c 24 " + use + " 48 83 c4 20 5b c3")), Is.Empty);

    [TestCase("8b 04 24")]
    [TestCase("48 8d 0c 24")]
    public void ProvenZeroLeavesObservedStackBytesAndAddressesUnchanged(string use)
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 33 db f0 09 1c 24 " + use + " 48 83 c4 20 5b c3")),
            Has.Count.EqualTo(1));

    private static byte[] Hex(string text) => Convert.FromHexString(text.Replace(" ", ""));
    private static List<Instruction> Decode(string text, ulong address = 0)
    {
        var bytes = Hex(text); var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeCall(byte* ignored, long condition, long bits);
}
