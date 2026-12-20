using System;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86ArithmeticFlagTests
{
    private ApplicationAnalysisContext app = null!;
    private static readonly long[] Values = [0, 1, -1, 127, 128, 32767, 32768, int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue];
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void ArithmeticResultsAndAllConditionsUseFreshNativeWidthFlags(int width, bool subtract)
    {
        RequireNative();
        var fixtures = Fixtures("4839d14889c8" + Opcode(width, subtract, "d0"));
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var run = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var first in Values) foreach (var second in Values)
            {
                var expected = run(first, second, 0);
                if (name == "Value") Assert.That(expected, Is.EqualTo(Result(first, second, width, subtract)));
                foreach (var type in types) Assert.That(type.GetMethod(name)!.Invoke(null, [first, second, 0L]), Is.EqualTo(expected),
                    $"{width}/{subtract}/{name}/{first:X16}/{second:X16}");
            }
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void HighByteArithmeticPreservesEveryUnwrittenBit(bool subtract)
    {
        RequireNative(); var fixtures = Fixtures("4839d14889c8" + Opcode(8, subtract, "f4"));
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var run = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var first in Values) foreach (var second in Values)
            {
                var expected = run(first, second, 0);
                if (name == "Value") Assert.That(expected, Is.EqualTo(Result(first, second, 8, subtract, 8)));
                foreach (var type in types) Assert.That(type.GetMethod(name)!.Invoke(null, [first, second, 0L]), Is.EqualTo(expected));
            }
        }
    }

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void MemoryArithmeticWritesOnlyItsWidthAndSuppliesFlagsAfterTheStore(int width, bool subtract)
    {
        RequireNative(); var fixtures = Fixtures("4c39c2" + Opcode(width, subtract, "11"), "488b01c3");
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var run = Marshal.GetDelegateForFunctionPointer<Memory>(cpu.Address);
            foreach (var first in Values) foreach (var second in Values) foreach (var type in types)
            {
                var nativeValue = first; var managedValue = first; var expected = run((byte*)&nativeValue, second, first);
                var invoke = (Memory)type.GetMethod(name)!.CreateDelegate(typeof(Memory));
                var actual = invoke((byte*)&managedValue, second, first);
                var bits = unchecked((ulong)(subtract ? first - second : first + second)) & Mask(width);
                Assert.That(nativeValue, Is.EqualTo(unchecked((long)(((ulong)first & ~Mask(width)) | bits))));
                Assert.That(managedValue, Is.EqualTo(nativeValue)); Assert.That(actual, Is.EqualTo(expected));
            }
        }
    }

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void SignedImmediateOperandsAreExtendedBeforeNativeWidthArithmetic(int width, bool subtract)
    {
        RequireNative();
        var operation = (width == 64 ? "48" : width == 16 ? "66" : "") + (width == 8 ? "80" : "83") + (subtract ? "e8" : "c0") + "ff";
        var fixtures = Fixtures("4839d14889c8" + operation);
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var run = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var first in Values)
            {
                var expected = run(first, 1, 0);
                if (name == "Value") Assert.That(expected, Is.EqualTo(Result(first, -1, width, subtract)));
                foreach (var type in types) Assert.That(type.GetMethod(name)!.Invoke(null, [first, 1L, 0L]), Is.EqualTo(expected));
            }
        }
    }

    [TestCase(32, false)] [TestCase(32, true)] [TestCase(64, false)] [TestCase(64, true)]
    public void ArithmeticFlagsDriveEveryBranchAndConditionalMove(int width, bool subtract)
    {
        RequireNative(); var head = "4839d14889c8" + Opcode(width, subtract, "d0");
        var fixtures = Enumerable.Range(0, 16).SelectMany(cc => new[]
        {
            ("Branch" + cc, head + (0x70 + cc).ToString("x2") + "06b801000000c3b800000000c3"),
            ("Move" + cc, head + "b80000000041b801000000490f" + (0x40 + cc).ToString("x2") + "c0c3"),
        }).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var run = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var first in Values) foreach (var second in Values) foreach (var type in types)
                Assert.That(type.GetMethod(name)!.Invoke(null, [first, second, 0L]), Is.EqualTo(run(first, second, 0)));
        }
    }

    [TestCase(8)] [TestCase(16)] [TestCase(32)] [TestCase(64)]
    public void SubtractingARegisterFromItselfHasDefinedResultsAndFlags(int width)
    {
        RequireNative(); var fixtures = Fixtures("4839d14889c8" + Opcode(width, true, "c0"));
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var run = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
            foreach (var first in Values)
            {
                var expected = run(first, 1, 0);
                if (name == "Value") Assert.That(expected, Is.EqualTo(Result(first, first, width, true)));
                foreach (var type in types) Assert.That(type.GetMethod(name)!.Invoke(null, [first, 1L, 0L]), Is.EqualTo(expected));
            }
        }
    }

    [TestCase("28c0c3")] [TestCase("6629c0c3")]
    public void PartialSelfSubtractionCannotInventTheOtherRegisterBits(string hex)
        => Assert.That(() => X86PointerMemoryTests.Compile(app, [("Unknown", hex)], app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true, analyzeStack: true),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("unavailable native register"));

    [TestCase("4883ec280f94c00fb6c04883c428c3")]
    [TestCase("4883ec2819c04883c428c3")]
    public void ObservingAbsoluteStackArithmeticFlagsKeepsAnUnknownValue(string hex)
        => Assert.That(() => X86PointerMemoryTests.Compile(app, [("Unknown", hex)], app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true, analyzeStack: true),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("native stack arithmetic flag"));

    [Test]
    public void AComparisonAfterStackAllocationSuppliesItsOwnFlags()
    {
        RequireNative(); const string hex = "4883ec284839d10f94c00fb6c04883c428c3";
        var types = X86PointerMemoryTests.Compile(app, [("Equal", hex)], app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true, analyzeStack: true);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
        var run = Marshal.GetDelegateForFunctionPointer<Integers>(cpu.Address);
        foreach (var first in Values) foreach (var second in Values) foreach (var type in types)
            Assert.That(type.GetMethod("Equal")!.Invoke(null, [first, second, 0L]), Is.EqualTo(run(first, second, 0)));
    }

    [Test]
    public void AWordLoadClearsHighRegisterBitsBeforeFullWidthAddition()
    {
        RequireNative(); const string hex = "8b014883c001c3";
        var types = X86PointerMemoryTests.Compile(app, [("Next", hex)], app.SystemTypes.SystemInt64Type,
            new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type), recoverIntegerSlices: true);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
        var run = Marshal.GetDelegateForFunctionPointer<Word>(cpu.Address);
        foreach (var initial in new[] { int.MinValue, -1, 0, 1, int.MaxValue }) foreach (var type in types)
        {
            var value = initial; var expected = run(ref value, 0, 0);
            Assert.That(expected, Is.EqualTo((long)(uint)initial + 1));
            var invoke = (Word)type.GetMethod("Next")!.CreateDelegate(typeof(Word));
            Assert.That(invoke(ref value, 0, 0), Is.EqualTo(expected));
        }
    }

    [Test]
    public void ArithmeticCapturesAMemorySourceBeforeChangingItsAddressRegister()
    {
        RequireNative(); var fixtures = Fixtures("4889c8480300");
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type, recoverIntegerSlices: true);
        foreach (var (name, hex) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
            var run = Marshal.GetDelegateForFunctionPointer<Memory>(cpu.Address);
            foreach (var initial in Values) foreach (var type in types)
            {
                var value = initial; var expected = run((byte*)&value, 0, 0);
                var invoke = (Memory)type.GetMethod(name)!.CreateDelegate(typeof(Memory));
                Assert.That(invoke((byte*)&value, 0, 0), Is.EqualTo(expected)); Assert.That(value, Is.EqualTo(initial));
            }
        }
        var load = (Memory)types[0].GetMethod("Value")!.CreateDelegate(typeof(Memory));
        Assert.Throws<NullReferenceException>(() => load(null, 0, 0));
    }

    private static (string Name, string Program)[] Fixtures(string head, string tail = "c3")
        => new[] { ("Value", head + tail) }.Concat(Enumerable.Range(0, 16).Select(cc =>
            ("Flag" + cc, head + "410f" + (0x90 + cc).ToString("x2") + "c0410fb6c0c3"))).ToArray();
    private static string Opcode(int width, bool subtract, string modrm) => (width == 64 ? "48" : width == 16 ? "66" : "")
        + (subtract ? width == 8 ? "28" : "29" : width == 8 ? "00" : "01") + modrm;
    private static ulong Mask(int width) => width == 64 ? ulong.MaxValue : (1UL << width) - 1;
    private static long Result(long first, long second, int width, bool subtract, int offset = 0)
    {
        var a = (ulong)first >> offset; var b = (ulong)second >> offset;
        var value = unchecked(subtract ? a - b : a + b) & Mask(width);
        return unchecked((long)(width >= 32 ? value : ((ulong)first & ~(Mask(width) << offset)) | (value << offset)));
    }
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Integers(long first, long second, long third);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Memory(byte* value, long operand, long prior);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Word(ref int value, long operand, long prior);
}
