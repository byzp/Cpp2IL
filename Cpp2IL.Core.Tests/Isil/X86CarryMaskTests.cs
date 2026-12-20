using System;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86CarryMaskTests
{
    private static readonly long[] Values = [0, 1, 2, -1, 127, 128, 255, 32767, 32768, 65535,
        int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef];

    [TestCase(8, false)] [TestCase(16, false)] [TestCase(32, false)] [TestCase(64, false)] [TestCase(8, true)]
    public void SelfSbbWritesOnlyItsNativeRegisterBits(int width, bool highByte)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = "4889d04c39c2" + SelfSbb(width, highByte) + "c3";
        var types = X86PointerMemoryTests.Compile(app, [("Run", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var type in types)
        {
            var run = (Operation)type.GetMethod("Run")!.CreateDelegate(typeof(Operation));
            foreach (var old in Values)
            foreach (var comparison in Values)
                Assert.That(run(null, old, comparison), Is.EqualTo(native(null, old, comparison)),
                    $"{width} {highByte} {old:X16} {comparison:X16}");
        }
    }

    [TestCase(8, false)] [TestCase(16, false)] [TestCase(32, false)] [TestCase(64, false)] [TestCase(8, true)]
    public void SelfSbbDefinesFlagsAndPreservesTheIncomingCarry(int width, bool highByte)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = Enumerable.Range(0, 16).Select(condition =>
            (Name: "Flag" + condition, Program: "4889d04c39c2" + SelfSbb(width, highByte)
                + "b8000000000f" + (0x90 + condition).ToString("x2") + "c0c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
            foreach (var type in types)
            {
                var run = (Operation)type.GetMethod(name)!.CreateDelegate(typeof(Operation));
                foreach (var old in Values)
                foreach (var comparison in Values)
                    Assert.That(run(null, old, comparison), Is.EqualTo(native(null, old, comparison)),
                        $"{width} {highByte} {name} {old:X16} {comparison:X16}");
            }
        }
    }

    [TestCase(32, "System.Object")] [TestCase(64, "System.Object")]
    [TestCase(32, "System.String")] [TestCase(64, "System.String")]
    public void AFullRegisterCarryMaskDoesNotReadTheOverwrittenReference(int width, string typeName)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = app.AssembliesByName["mscorlib"].GetTypeByFullName(typeName)!;
        var program = "4889c84c39c2" + SelfSbb(width, false) + "c3";
        var types = X86PointerMemoryTests.Compile(app, [("Run", program)], app.SystemTypes.SystemInt64Type, reference);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        object?[] references = typeName == "System.String" ? [null, "", "value"] : [null, new object(), "value"];
        foreach (var type in types)
        foreach (var value in references)
        foreach (var old in new[] { 0L, 1L, -1L, long.MinValue })
        foreach (var comparison in new[] { 0L, 1L, -1L, long.MinValue })
            Assert.That(type.GetMethod("Run")!.Invoke(null, [value, old, comparison]),
                Is.EqualTo(native(value == null ? null : (byte*)1, old, comparison)));
    }

    [Test]
    public void AnUnavailableIncomingCarryIsRejected()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        Assert.That(() => X86PointerMemoryTests.Compile(app, [("Run", "19c0c3")], app.SystemTypes.SystemInt64Type),
            Throws.TypeOf<DecompilerException>());
    }

    private static string SelfSbb(int width, bool highByte) =>
        (width == 16 ? "66" : width == 64 ? "48" : "") + (width == 8 ? "18" : "19") + (highByte ? "e4" : "c0");

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 Linux or Windows.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation(byte* ignored, long old, long comparison);
}
