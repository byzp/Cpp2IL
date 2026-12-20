using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86UnaryIntegerTests
{
    private static readonly long[] Values = [0, 1, 2, -1, 127, 128, 255, 32767, 32768, 65535,
        int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef];

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void UnaryResultsKeepTheirNativeWidthAndUntouchedRegisterBits(int width, bool negate)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = "4c89c0" + Unary(width, negate, false) + "c3";
        var types = X86PointerMemoryTests.Compile(app, [("Run", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var type in types)
        {
            var run = (Operation)type.GetMethod("Run")!.CreateDelegate(typeof(Operation));
            foreach (var value in Values)
                Assert.That(run(null, 0, value), Is.EqualTo(native(null, 0, value)), $"{width} {negate} {value:X16}");
        }
    }

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void NegateDefinesConditionFlagsAndNotPreservesThem(int width, bool negate)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = Enumerable.Range(0, 16).Select(condition =>
            (Name: "Flag" + condition, Program: "4c89c04c39c2" + Unary(width, negate, false)
                + "b8000000000f" + (0x90 + condition).ToString("x2") + "c0c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
            foreach (var type in types)
            {
                var run = (Operation)type.GetMethod(name)!.CreateDelegate(typeof(Operation));
                foreach (var oldFlagsInput in new[] { 0L, -1L, long.MinValue, long.MaxValue })
                foreach (var value in Values)
                    Assert.That(run(null, oldFlagsInput, value), Is.EqualTo(native(null, oldFlagsInput, value)),
                        $"{width} {negate} {name} {oldFlagsInput:X16} {value:X16}");
            }
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void HighByteUnaryOperationsKeepTheOtherSevenBytes(bool negate)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = "4c89c0f6" + (negate ? "dc" : "d4") + "c3";
        var types = X86PointerMemoryTests.Compile(app, [("Run", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var type in types)
        {
            var run = (Operation)type.GetMethod("Run")!.CreateDelegate(typeof(Operation));
            foreach (var value in Values)
                Assert.That(run(null, 0, value), Is.EqualTo(native(null, 0, value)));
        }
    }

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void MemoryUnaryOperationsTouchOnlyTheirNativeByteRange(int width, bool negate)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = Unary(width, negate, true) + "488b01c3";
        var types = X86PointerMemoryTests.Compile(app, [("Run", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var type in types)
        {
            var run = (Operation)type.GetMethod("Run")!.CreateDelegate(typeof(Operation));
            foreach (var value in Values)
            {
                var expected = Enumerable.Range(0, 24).Select(index => (byte)(index * 37 + 11)).ToArray();
                BitConverter.GetBytes(value).CopyTo(expected, 8);
                var actual = (byte[])expected.Clone();
                fixed (byte* first = expected, second = actual)
                    Assert.That(run(second + 8, 0, 0), Is.EqualTo(native(first + 8, 0, 0)));
                Assert.That(actual, Is.EqualTo(expected));
                for (var index = 0; index < 24; index++)
                    if (index < 8 || index >= 8 + width / 8)
                        Assert.That(actual[index], Is.EqualTo(index is >= 8 and < 16 ? BitConverter.GetBytes(value)[index - 8] : (byte)(index * 37 + 11)));
            }
            Assert.That(() => run(null, 0, 0), Throws.TypeOf<NullReferenceException>());
        }
    }

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void MemoryUnaryFlagsMatchNativeWithoutChangingNeighboringBytes(int width, bool negate)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = Enumerable.Range(0, 16).Select(condition =>
            (Name: "Flag" + condition, Program: "4c39c2" + Unary(width, negate, true)
                + "b8000000000f" + (0x90 + condition).ToString("x2") + "c0c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
            foreach (var type in types)
            {
                var run = (Operation)type.GetMethod(name)!.CreateDelegate(typeof(Operation));
                foreach (var old in new[] { 0L, -1L, long.MinValue, long.MaxValue })
                foreach (var value in Values)
                {
                    var expected = Enumerable.Range(0, 24).Select(index => (byte)(index * 37 + 11)).ToArray();
                    BitConverter.GetBytes(value).CopyTo(expected, 8);
                    var actual = (byte[])expected.Clone();
                    fixed (byte* first = expected, second = actual)
                        Assert.That(run(second + 8, old, value), Is.EqualTo(native(first + 8, old, value)),
                            $"{width} {negate} {name} {old:X16} {value:X16}");
                    Assert.That(actual, Is.EqualTo(expected));
                }
            }
        }
    }

    [TestCase("System.Object")]
    [TestCase("System.String")]
    [TestCase("System.Action")]
    public void ReferenceNegationCarryMasksCompareNullWithoutExposingAddresses(string typeName)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = app.AssembliesByName["mscorlib"].GetTypeByFullName(typeName)!;
        const string program = "4889c848f7d8481bd24889d0c3";
        var types = X86PointerMemoryTests.Compile(app, [("Run", program)], app.SystemTypes.SystemInt64Type, reference);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        object?[] values = typeName switch
        {
            "System.String" => [null, "", "value"],
            "System.Action" => [null, (Action)ActionTarget, new Action(ActionTarget)],
            _ => [null, new object(), "value"],
        };
        foreach (var type in types)
        foreach (var value in values)
        foreach (var address in value == null ? new[] { 0L } : new[] { 1L, -1L, long.MinValue, long.MaxValue })
            Assert.That(type.GetMethod("Run")!.Invoke(null, [value, 0L, 0L]),
                Is.EqualTo(native((byte*)address, 0, 0)));
    }

    [TestCase("48f7d94889c8c3")]
    [TestCase("48f7d14889c8c3")]
    [TestCase("48f7d9b8000000000f90c0c3")]
    public void ObservedReferenceAddressBitsAreRejected(string program)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        Assert.That(() => X86PointerMemoryTests.Compile(app, [("Run", program)],
                app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemObjectType),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("integer extraction"));
    }

    private static void ActionTarget() { }

    private static string Unary(int width, bool negate, bool memory) =>
        (width == 16 ? "66" : width == 64 ? "48" : "") + (width == 8 ? "f6" : "f7")
        + ((memory ? 0x01 : 0xc0) + (negate ? 3 : 2) * 8).ToString("x2");

    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes);
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 Linux or Windows.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation(byte* pointer, long old, long value);
}
