using System;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86LogicalFlagTests
{
    private ApplicationAnalysisContext app = null!;
    private static readonly long[] Values = [0, 1, -1, 128, 256, 65536, int.MinValue, int.MaxValue, long.MinValue, long.MaxValue];
    private static readonly int[] Conditions = [0, 1, 2, 3, 4, 5, 8, 9, 10, 11];

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(8, "and")]
    [TestCase(16, "and")]
    [TestCase(32, "and")]
    [TestCase(64, "and")]
    [TestCase(8, "or")]
    [TestCase(16, "or")]
    [TestCase(32, "or")]
    [TestCase(64, "or")]
    [TestCase(8, "xor")]
    [TestCase(16, "xor")]
    [TestCase(32, "xor")]
    [TestCase(64, "xor")]
    public void LogicalResultsAndAllDefinedFlagsReplaceEarlierComparisonState(int width, string operation)
    {
        RequireNative();
        var head = "4839d14889c8" + Opcode(width, operation, "d0");
        var fixtures = new[] { ("Value", head + "c3") }.Concat(Conditions.SelectMany(condition => new[]
        {
            ("Set" + condition, head + "410f" + (0x90 + condition).ToString("x2") + "c0410fb6c0c3"),
            ("Branch" + condition, head + (0x70 + condition).ToString("x2") + "06b801000000c331c0c3"),
        })).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var native = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var first in Values) foreach (var second in Values)
            {
                var expected = native(first, second, 0);
                if (name == "Value") Assert.That(expected, Is.EqualTo(RegisterResult(first, second, width, operation)));
                foreach (var type in types)
                    Assert.That(type.GetMethod(name)!.Invoke(null, [first, second, 0L]), Is.EqualTo(expected), $"{width}/{operation}/{name}/{first:X16}/{second:X16}");
            }
        }
    }

    [TestCase("and")]
    [TestCase("or")]
    [TestCase("xor")]
    public void HighByteWritesAndFlagsUseOnlyTheOriginalHighByte(string operation)
    {
        RequireNative();
        var head = "4839d14889c8" + Opcode(8, operation, "f4");
        var fixtures = new[] { ("Value", head + "c3") }.Concat(Conditions.Select(condition =>
            ("Flag" + condition, head + "410f" + (0x90 + condition).ToString("x2") + "c0410fb6c0c3"))).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var native = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var first in Values) foreach (var second in Values)
            {
                var expected = native(first, second, 0);
                if (name == "Value") Assert.That(expected, Is.EqualTo(unchecked((long)(((ulong)first & ~0xff00UL)
                    | ((Bits((ulong)first >> 8, (ulong)second >> 8, operation) & 0xff) << 8)))));
                foreach (var type in types) Assert.That(type.GetMethod(name)!.Invoke(null, [first, second, 0L]), Is.EqualTo(expected));
            }
        }
    }

    [TestCase(8)]
    [TestCase(16)]
    [TestCase(32)]
    [TestCase(64)]
    public void SelfXorClearsOnlyItsWrittenBitsAndSuppliesFreshFlags(int width)
    {
        RequireNative();
        var head = "4839d14889c8" + Opcode(width, "xor", "c0");
        var fixtures = new[] { ("Value", head + "c3") }.Concat(Conditions.Select(condition =>
            ("Flag" + condition, head + "410f" + (0x90 + condition).ToString("x2") + "c0410fb6c0c3"))).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var native = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var value in Values)
            {
                var expected = native(value, 1, 0);
                if (name == "Value") Assert.That(expected, Is.EqualTo(width >= 32 ? 0 : unchecked((long)((ulong)value & ~Mask(width)))));
                foreach (var type in types) Assert.That(type.GetMethod(name)!.Invoke(null, [value, 1L, 0L]), Is.EqualTo(expected));
            }
        }
    }

    [Test]
    public void AZeroedLoopCounterKeepsItsIntegerTypeInRecompiledCSharp()
    {
        RequireNative(); const string program = "31c94885d27e0883c12048ffca75f889c8c3";
        var types = X86PointerMemoryTests.Compile(app, [("Count", program)], app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
        foreach (var first in Values) foreach (var count in Enumerable.Range(-2, 16))
        {
            var expected = native(first, count, 0); Assert.That(expected, Is.EqualTo(Math.Max(count, 0) * 32L));
            foreach (var type in types) Assert.That(type.GetMethod("Count")!.Invoke(null, [first, (long)count, 0L]), Is.EqualTo(expected));
        }
    }

    [TestCase(8, "and")]
    [TestCase(16, "and")]
    [TestCase(32, "and")]
    [TestCase(64, "and")]
    [TestCase(8, "or")]
    [TestCase(16, "or")]
    [TestCase(32, "or")]
    [TestCase(64, "or")]
    [TestCase(8, "xor")]
    [TestCase(16, "xor")]
    [TestCase(32, "xor")]
    [TestCase(64, "xor")]
    public void MemoryLogicalWritesKeepNeighboringBytesAndUpdateFlagsFromTheStoredResult(int width, string operation)
    {
        RequireNative();
        var head = "4c39c2" + Opcode(width, operation, "11");
        var fixtures = new[] { ("Value", head + "488b01c3") }.Concat(Conditions.Select(condition =>
            ("Flag" + condition, head + "410f" + (0x90 + condition).ToString("x2") + "c0410fb6c0c3"))).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var native = Marshal.GetDelegateForFunctionPointer<Memory>(cpu.Address);
            foreach (var first in Values) foreach (var second in Values) foreach (var type in types)
            {
                var original = first; var recovered = first;
                var expected = native((byte*)&original, second, first);
                var invoke = (Memory)type.GetMethod(name)!.CreateDelegate(typeof(Memory));
                var actual = invoke((byte*)&recovered, second, first);
                var stored = unchecked((long)(((ulong)first & ~Mask(width)) | (Bits((ulong)first, (ulong)second, operation) & Mask(width))));
                Assert.That(original, Is.EqualTo(stored));
                Assert.That(recovered, Is.EqualTo(original));
                Assert.That(actual, Is.EqualTo(expected), $"{width}/{operation}/{name}/{first:X16}/{second:X16}");
            }
        }
    }

    [TestCase("30c0c3")]
    [TestCase("30e4c3")]
    [TestCase("6631c0c3")]
    public void PartialSelfXorCannotInventTheUnwrittenRegisterBits(string program)
    {
        Assert.That(() => X86PointerMemoryTests.Compile(app, [("Unknown", program)], app.SystemTypes.SystemInt64Type,
                app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("unavailable native register"));
    }

    private static string Opcode(int width, string operation, string modrm) => (width == 64 ? "48" : width == 16 ? "66" : "")
        + (operation switch { "and" => width == 8 ? "20" : "21", "or" => width == 8 ? "08" : "09", _ => width == 8 ? "30" : "31" }) + modrm;
    private static ulong Bits(ulong first, ulong second, string operation) => operation switch { "and" => first & second, "or" => first | second, _ => first ^ second };
    private static ulong Mask(int width) => width == 64 ? ulong.MaxValue : (1UL << width) - 1;
    private static long RegisterResult(long first, long second, int width, string operation)
    {
        var result = Bits((ulong)first, (ulong)second, operation) & Mask(width);
        return unchecked((long)(width >= 32 ? result : ((ulong)first & ~Mask(width)) | result));
    }
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Integers(long first, long second, long third);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Memory(byte* value, long operand, long prior);
}
