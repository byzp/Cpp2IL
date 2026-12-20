using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeFlagSliceTests
{
    [Test]
    public void NarrowFlagOperandsIgnoreOnlyUnobservedRegisterBits()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new List<(string Name, string Program)>();
        foreach (var (name, write, compare, test) in new[]
        {
            ("Low", "88d0", "3ac1", "84c8"),
            ("High", "88d4", "3ae1", "84cc"),
            ("Word", "6689d0", "663bc1", "6685c8"),
        })
        foreach (var op in new[] { ("Compare", compare), ("Test", test) })
        for (var condition = 0; condition < 16; condition++)
            fixtures.Add(($"{name}{op.Item1}{condition}", write + op.Item2 + $"0f{0x90 + condition:x2}c00fb6c0c3"));
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, foldConstants: true, recoverIntegerSlices: true, analyzeStack: true);
        long[] bits = [0, 1, 127, 128, 255, 256, 32767, 32768, 65535, -1, long.MinValue, long.MaxValue];
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Compute)type.GetMethod(name)!.CreateDelegate(typeof(Compute));
                foreach (var left in bits)
                foreach (var right in bits)
                    Assert.That(recovered(left, right, ~left), Is.EqualTo(native(left, right, ~left)), name);
            }
        }
    }

    [Test]
    public void MergedAndLoopCarriedFlagSlicesMatchNativeBranches()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        (string Name, string Program)[] fixtures =
        [
            ("Merge", "85d27404b001eb02b00084c00f95c00fb6c0c3"),
            ("Loop", "88d085d27406b07fffca75fa84c00f9fc00fb6c0c3"),
        ];
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, foldConstants: true, recoverIntegerSlices: true, analyzeStack: true);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Compute)type.GetMethod(name)!.CreateDelegate(typeof(Compute));
                foreach (var input in new long[] { 0, 1, 2, 5, 127, 128, 255 })
                    Assert.That(recovered(~input, input, input << 32), Is.EqualTo(native(~input, input, input << 32)), name);
            }
        }
    }

    [Test]
    public void FlagProjectionKeepsFullRegisterReturnsAndNeighboringMemory()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        (string Name, string Program)[] fixtures =
        [
            ("Low", "4c89c088d03c000f9f01c3"),
            ("High", "4c89c088d480fc000f9f01c3"),
            ("Word", "4c89c06689d06683f8000f9f01c3"),
        ];
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            foldConstants: true, recoverIntegerSlices: true, analyzeStack: true);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<Store>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Store)type.GetMethod(name)!.CreateDelegate(typeof(Store));
                foreach (var input in new long[] { 0, 1, 127, 128, 255, 32767, 32768, 65535, -1 })
                foreach (var old in new long[] { 0, -1, long.MinValue, long.MaxValue, 0x0123456789abcdef })
                {
                    byte[] expected = [11, 37, 83]; byte[] actual = [11, 37, 83];
                    fixed (byte* e = expected) fixed (byte* a = actual)
                        Assert.That(recovered(a + 1, input, old), Is.EqualTo(native(e + 1, input, old)), name);
                    Assert.That(actual, Is.EqualTo(expected));
                }
            }
        }
    }

    [TestCase("88d085c00f95c00fb6c0c3")]
    [TestCase("88d06685c00f95c00fb6c0c3")]
    [TestCase("6689d085c00f95c00fb6c0c3")]
    public void WiderFlagsCannotUseUnavailableUnwrittenBits(string program)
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
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Compute(long left, long right, long old);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Store(byte* destination, long input, long old);
}
