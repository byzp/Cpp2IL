using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeIncrementSliceTests
{
    [TestCase(8, false, false)] [TestCase(8, false, true)]
    [TestCase(8, true, false)] [TestCase(8, true, true)]
    [TestCase(16, false, false)] [TestCase(16, false, true)]
    public void NarrowIncDecReadOnlyDefinedBitsAndPreserveCarry(int width, bool highByte, bool increment)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var write = width == 16 ? "6689d0" : highByte ? "88d4" : "88d0";
        var operation = (width == 16 ? "66" : "") + (width == 8 ? "fe" : "ff")
            + (0xc0 + (increment ? 0 : 8) + (highByte ? 4 : 0)).ToString("x2");
        // CMP supplies a known carry. MOV and INC/DEC must leave it intact.
        // The remainder of RAX is deliberately never initialized or observed.
        var prefix = "4983f801" + write + operation;
        var fixtures = new List<(string Name, string Program)>
        {
            ("Value", prefix + (width == 16 ? "0fb7c0" : highByte ? "0fb6c4" : "0fb6c0") + "c3"),
        };
        for (var condition = 0; condition < 16; condition++)
            fixtures.Add(("Flag" + condition, prefix + $"0f{0x90 + condition:x2}c00fb6c0c3"));
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, foldConstants: true, recoverIntegerSlices: true, analyzeStack: true);
        var values = Enumerable.Range(0, width == 8 ? 256 : 65536).Select(value => (long)value).ToArray();
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Compute)type.GetMethod(name)!.CreateDelegate(typeof(Compute));
                // Exhaust the payload for the result; exercise all flag
                // conditions at both carry values and every byte boundary.
                var inputs = name == "Value" ? values : values.Where(value => width == 8
                    || value is 0 or 1 or 127 or 128 or 255 or 256 or 32767 or 32768 or 65535).ToArray();
                foreach (var input in inputs)
                foreach (var carry in new long[] { 0, 1 })
                {
                    var argument = input | unchecked((long)0xa5a55a5a12340000UL);
                    var expected = native(~argument, argument, carry);
                    Assert.That(recovered(~argument, argument, carry), Is.EqualTo(expected), name);
                    if (name == "Value") Assert.That(expected, Is.EqualTo((input + (increment ? 1 : -1)) & ((1L << width) - 1)));
                    if (name == "Flag2") Assert.That(expected, Is.EqualTo(carry == 0 ? 1 : 0));
                }
            }
        }
    }

    [TestCase(true)] [TestCase(false)]
    public void LoopCarriedByteIncDecNeedNoUnwrittenHighRegisterBits(bool increment)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = "88d085c97406" + (increment ? "fec0" : "fec8") + "ffc975fa0fb6c0c3";
        var types = X86PointerMemoryTests.Compile(app, [("Loop", program)], app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, foldConstants: true, recoverIntegerSlices: true, analyzeStack: true);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (Compute)type.GetMethod("Loop")!.CreateDelegate(typeof(Compute));
            foreach (var input in Enumerable.Range(0, 256))
            foreach (var count in new[] { 0, 1, 2, 127, 128, 255, 256, 257, 513 })
            {
                var expected = native(count, input, ~input);
                Assert.That(recovered(count, input, ~input), Is.EqualTo(expected));
                Assert.That(expected, Is.EqualTo((input + (increment ? count : -count)) & 255));
            }
        }
    }

    [TestCase("88d0fec0c3")]
    [TestCase("88d4feccc3")]
    [TestCase("6689d066ffc8c3")]
    [TestCase("88d0fec085c00f95c00fb6c0c3")]
    public void WiderObserversStillRequireTheUnwrittenNativeBits(string program)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var error = Assert.Throws<DecompilerException>(() => X86PointerMemoryTests.Compile(app, [("Wide", program)],
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type,
            foldConstants: true, recoverIntegerSlices: true, analyzeStack: true));
        Assert.That(error!.Message, Does.Contain("Cannot preserve partial writes"));
    }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Compute(long count, long input, long carry);
}
