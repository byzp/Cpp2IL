using System;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86IntegerExtensionTests
{
    private static readonly long[] Values = [0, 1, -1, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
        int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x1234567890abcdef, 0x1234567890ab80ff];

    [Test]
    public void RegisterExtensionsPreserveNativeSourceWidthsAndDestinationWrites()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new[]
        {
            ("Zero8To16", "66 0f b6 c1"), ("Zero8To32", "0f b6 c1"), ("Zero8To64", "48 0f b6 c1"),
            ("Zero16To32", "0f b7 c1"), ("Zero16To64", "48 0f b7 c1"),
            ("Sign8To16", "66 0f be c1"), ("Sign8To32", "0f be c1"), ("Sign8To64", "48 0f be c1"),
            ("Sign16To32", "0f bf c1"), ("Sign16To64", "48 0f bf c1"),
            ("Sign32To32", "63 c1"), ("Sign32To64", "48 63 c1"),
            ("HighZero8To16", "66 0f b6 c5"), ("HighZero8To32", "0f b6 c5"),
            ("HighSign8To16", "66 0f be c5"), ("HighSign8To32", "0f be c5"),
            ("AliasZero8To32", "0f b6 c0"), ("AliasSign8To64", "48 0f be c0"),
            ("AliasHighZero8To32", "0f b6 c4"), ("AliasHighSign8To32", "0f be c4"),
            ("HighWriteLowRead", "48 39 d1 0f 92 c4 0f b6 c0"),
        }.Select(fixture => (fixture.Item1, "4c 89 c0 " + fixture.Item2 + " c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<Registers>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Registers)type.GetMethod(name)!.CreateDelegate(typeof(Registers));
                foreach (var source in Values)
                foreach (var oldDestination in Values)
                    Assert.That(recovered(source, 0, oldDestination), Is.EqualTo(native(source, 0, oldDestination)),
                        $"{name} source={source:X} destination={oldDestination:X}");
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void SetConditionThenMovzxDoesNotReadUnavailableUpperRegisterBits(bool highByte)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new[] { ("CF", "92"), ("OF", "90"), ("SF", "98"), ("ZF", "94"), ("PF", "9a") }
            .Select(flag => (flag.Item1, "48 39 d1 0f " + flag.Item2 + (highByte ? " c4 0f b6 c4 c3" : " c0 0f b6 c0 c3"))).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<Registers>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Registers)type.GetMethod(name)!.CreateDelegate(typeof(Registers));
                foreach (var left in Values)
                foreach (var right in Values)
                    Assert.That(recovered(left, right, 0), Is.EqualTo(native(left, right, 0)), $"{name}({left:X},{right:X})");
            }
        }
    }

    [Test]
    public void AnObservableUnavailableRegisterIsRejectedRatherThanDefaulted()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        Assert.That(() => X86PointerMemoryTests.Compile(app, [("Unknown", "0f b6 c0 c3")],
            app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("unavailable native register"));
    }

    [TestCase("pointer")]
    [TestCase("intptr")]
    [TestCase("uintptr")]
    public void UnmanagedAddressExtensionsUseTheActualPointerBits(string kind)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var pointerType = kind switch
        {
            "pointer" => null,
            "intptr" => app.SystemTypes.SystemIntPtrType,
            _ => app.AssembliesByName["mscorlib"].GetTypeByFullName("System.UIntPtr"),
        };
        var fixtures = new[] { ("Zero", "48 0f b6 c1 c3"), ("Sign", "48 0f be c1 c3") };
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type, pointerType);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<Registers>(cpu.Address);
            foreach (var type in types)
            {
                var method = type.GetMethod(name)!;
                Func<long, long> read;
                if (kind == "pointer")
                {
                    var recovered = (Memory)method.CreateDelegate(typeof(Memory));
                    read = value => recovered((byte*)value, 0, 0);
                }
                else if (kind == "intptr")
                {
                    var recovered = (NativeAddress)method.CreateDelegate(typeof(NativeAddress));
                    read = value => recovered((IntPtr)value, 0, 0);
                }
                else
                {
                    var recovered = (UnsignedAddress)method.CreateDelegate(typeof(UnsignedAddress));
                    read = value => recovered((UIntPtr)unchecked((ulong)value), 0, 0);
                }
                foreach (var value in Values)
                    Assert.That(read(value), Is.EqualTo(native(value, 0, 0)), $"{kind} {name} {value:X}");
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MemoryExtensionsIntoAxRetainTheOtherRegisterBits(bool signed)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var bytes = signed ? "4c 89 c0 66 0f be 41 01 c3" : "4c 89 c0 66 0f b6 41 01 c3";
        var types = X86PointerMemoryTests.Compile(app, [("Extend", bytes)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
        var native = Marshal.GetDelegateForFunctionPointer<Memory>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (Memory)type.GetMethod("Extend")!.CreateDelegate(typeof(Memory));
            foreach (var value in new byte[] { 0, 1, 127, 128, 255 })
            foreach (var oldDestination in Values)
            {
                byte[] source = [37, value, 83];
                fixed (byte* pointer = source)
                    Assert.That(recovered(pointer, 0, oldDestination), Is.EqualTo(native(pointer, 0, oldDestination)));
                Assert.That(source, Is.EqualTo(new byte[] { 37, value, 83 }));
            }
        }
    }

    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native extension comparison requires x64 Windows or Linux");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Registers(long source, long unused, long destination);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Memory(byte* source, long unused, long destination);
    private delegate long NativeAddress(IntPtr source, long unused, long destination);
    private delegate long UnsignedAddress(UIntPtr source, long unused, long destination);
}
