using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86ShiftTests
{
    [TestCase(8, 4)]
    [TestCase(16, 4)]
    [TestCase(32, 4)]
    [TestCase(64, 4)]
    [TestCase(8, 5)]
    [TestCase(16, 5)]
    [TestCase(32, 5)]
    [TestCase(64, 5)]
    [TestCase(8, 7)]
    [TestCase(16, 7)]
    [TestCase(32, 7)]
    [TestCase(64, 7)]
    public void VariableShiftsPreserveNativeWidthCountAndUpperRegisterBits(int width, int operation)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = "4c 89 c0 48 89 d1 " + Shift(width, operation, false) + " c3";
        var types = X86PointerMemoryTests.Compile(app, [("Shift", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (Operation)type.GetMethod("Shift")!.CreateDelegate(typeof(Operation));
            foreach (var count in Counts())
            foreach (var value in Values())
                Assert.That(recovered(null, count, value), Is.EqualTo(native(null, count, value)),
                    $"width={width}, operation={operation}, count={count}, value={value:X16}, assembly={type.Assembly.GetName().Name}");
        }
    }

    [TestCase(8)]
    [TestCase(16)]
    [TestCase(32)]
    [TestCase(64)]
    public void MemoryShiftReadsAndWritesExactlyItsNativeByteRange(int width)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = "49 89 c9 48 89 d1 " + Shift(width, 7, true) + " 49 8b 01 c3";
        var types = X86PointerMemoryTests.Compile(app, [("Shift", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (Operation)type.GetMethod("Shift")!.CreateDelegate(typeof(Operation));
            foreach (var count in Counts())
            foreach (var value in Values())
            {
                var original = Enumerable.Range(0, 24).Select(index => (byte)(index * 37)).ToArray();
                BitConverter.GetBytes(value).CopyTo(original, 8);
                var output = (byte[])original.Clone();
                fixed (byte* first = original, second = output)
                    Assert.That(recovered(second + 8, count, 0), Is.EqualTo(native(first + 8, count, 0)));
                Assert.That(output, Is.EqualTo(original), "adjacent bytes must stay intact");
            }
            Assert.Throws<NullReferenceException>(() => recovered(null, 0, 0), "a count of zero still accesses native memory");
        }
    }

    [TestCase(8, 4)]
    [TestCase(16, 4)]
    [TestCase(32, 4)]
    [TestCase(64, 4)]
    [TestCase(8, 5)]
    [TestCase(16, 5)]
    [TestCase(32, 5)]
    [TestCase(64, 5)]
    [TestCase(8, 7)]
    [TestCase(16, 7)]
    [TestCase(32, 7)]
    [TestCase(64, 7)]
    public void ZeroCountKeepsIncomingFlagsAndOneBitShiftsSetEveryDefinedFlag(int width, int operation)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new List<(string Name, string Program)>();
        foreach (var count in new[] { 0, 1, width == 64 ? 64 : 32 })
        for (var condition = 0; condition < 16; condition++)
        {
            var variable = Shift(width, operation, false);
            var immediate = variable.Replace(width == 8 ? "d2" : "d3", width == 8 ? "c0" : "c1");
            fixtures.Add(($"Flag{count}_{condition}", "4c 89 c0 4c 39 c2 " + immediate + $" {count:x2} b8 00 00 00 00 0f {0x90 + condition:x2} c0 c3"));
        }
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Operation)type.GetMethod(name)!.CreateDelegate(typeof(Operation));
                foreach (var old in Values())
                foreach (var value in Values())
                    Assert.That(recovered(null, old, value), Is.EqualTo(native(null, old, value)), $"{width} {operation} {name}, {old:X16}, {value:X16}");
            }
        }
    }

    [TestCase(32, 4)]
    [TestCase(64, 4)]
    [TestCase(32, 5)]
    [TestCase(64, 5)]
    [TestCase(32, 7)]
    [TestCase(64, 7)]
    public void VariableCountsPreserveIncomingFlagsAtZeroAndDefinedResultFlags(int width, int operation)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new[] { 2, 3, 4, 5, 6, 7, 8, 9, 10, 11 }.Select(condition =>
            (Name: "Flag" + condition, Program: "4c 89 c0 48 89 d1 4c 39 c2 " + Shift(width, operation, false)
                + $" b8 00 00 00 00 0f {0x90 + condition:x2} c0 c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Operation)type.GetMethod(name)!.CreateDelegate(typeof(Operation));
                foreach (var count in Counts())
                foreach (var value in Values())
                    Assert.That(recovered(null, count, value), Is.EqualTo(native(null, count, value)), $"{width} {operation} {name}, {count}, {value:X16}");
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ByteShiftsRetainHighBytesAndCaptureAnOverlappingCount(bool highByte)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new[] { 4, 5, 7 }.Select(operation =>
            (Name: "Shift" + operation, Program: "4c 89 c0 48 89 d1 d2 " + ((highByte ? 0xc4 : 0xc1) + operation * 8).ToString("x2")
                + (highByte ? " c3" : " 48 89 c8 c3"))).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Operation)type.GetMethod(name)!.CreateDelegate(typeof(Operation));
                foreach (var count in Counts())
                foreach (var value in Values())
                    Assert.That(recovered(null, count, value), Is.EqualTo(native(null, count, value)), $"{highByte} {name}, {count}, {value:X16}");
            }
        }
    }

    [Test]
    public void AnObservedUndefinedOverflowCannotBeReportedAsRecovered()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        Assert.That(() => X86PointerMemoryTests.Compile(app, [("Overflow", "4c 89 c0 48 c1 e0 02 b8 00 00 00 00 0f 90 c0 c3")], app.SystemTypes.SystemInt64Type),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("Undefined integer shift flag OF"));
    }

    private static string Shift(int width, int operation, bool memory)
    {
        var prefix = width == 16 ? "66 " : "";
        if (memory) prefix += width == 64 ? "49 " : "41 ";
        else if (width == 64) prefix += "48 ";
        return prefix + (width == 8 ? "d2 " : "d3 ") + ((memory ? 0x01 : 0xc0) + operation * 8).ToString("x2");
    }

    private static IEnumerable<long> Counts() => Enumerable.Range(0, 260).Select(count => (long)count)
        .Concat([-1L, long.MinValue, long.MaxValue, 0x123456789abcdef0L]);
    private static long[] Values() => [0, 1, -1, long.MinValue, long.MaxValue, 0x0123456789abcdefL,
        unchecked((long)0xfedcba9876543210UL), 0x80, 0x8000, 0x80000000L, 0x55aa55aa55aa55aaL];
    private static byte[] Hex(string program) => Convert.FromHexString(program.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native differential tests require x64 Windows or Linux");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation(byte* pointer, long count, long value);
}
