using System;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86NarrowReturnTests
{
    private static readonly long[] Values = [0, 1, -1, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
        int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x1234567890ab80ff];

    [TestCase("System.Boolean")]
    [TestCase("System.Byte")]
    [TestCase("System.SByte")]
    [TestCase("System.Int16")]
    [TestCase("System.UInt16")]
    [TestCase("System.Char")]
    [TestCase("System.Int32")]
    [TestCase("System.UInt32")]
    public void ReturnsConsumeOnlyTheDeclaredNativeIntegerBits(string name)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var resultType = app.AssembliesByName["mscorlib"].GetTypeByFullName(name)!;
        var fixtures = name is "System.Boolean" or "System.Byte" or "System.SByte"
            ? new[] { ("Equal", "48 39 d1 0f 94 c0 c3"), ("Less", "48 39 d1 0f 9c c0 c3"),
                ("Carry", "48 39 d1 0f 92 c0 c3"), ("Zero", "48 39 d1 0f 95 c0 c3"), ("ByteBits", "0f b6 c1 c3") }
            : name is "System.Int16" or "System.UInt16" or "System.Char"
                ? new[] { ("UnsignedWord", "66 0f b7 c1 c3"), ("SignByte", "66 0f be c1 c3"), ("UnsignedByte", "66 0f b6 c1 c3") }
                : new[] { ("SignByte", "0f be c1 c3"), ("UnsignedWord", "0f b7 c1 c3"), ("Dword", "8b c1 c3") };
        var types = X86PointerMemoryTests.Compile(app, fixtures, resultType, app.SystemTypes.SystemInt64Type);
        foreach (var (methodName, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<Native>(cpu.Address);
            foreach (var type in types)
            foreach (var left in Values)
            foreach (var right in Values)
            {
                var actual = type.GetMethod(methodName)!.Invoke(null, [left, right, Narrow(0, name)]);
                Assert.That(actual, Is.EqualTo(Narrow(native(left, right, 0), name)), $"{name} {methodName}({left:X},{right:X})");
            }
        }
    }

    [Test]
    public void AWordReturnKeepsTheOriginalLoadBeforeALaterStoreAndStillFaults()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var resultType = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Int16")!;
        const string bytes = "66 0f b6 01 c6 01 07 c3";
        var types = X86PointerMemoryTests.Compile(app, [("ReadByte", bytes)], resultType);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
        var native = Marshal.GetDelegateForFunctionPointer<NativeMemory>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (ManagedMemory)type.GetMethod("ReadByte")!.CreateDelegate(typeof(ManagedMemory));
            Assert.Throws<NullReferenceException>(() => recovered(null, 0, 0));
            foreach (var value in new byte[] { 0, 1, 7, 127, 128, 255 })
            {
                byte original = value, output = value;
                Assert.That(recovered(&output, 0, 0), Is.EqualTo(unchecked((short)native(&original, 0, 0))));
                Assert.That(output, Is.EqualTo(original));
                Assert.That(output, Is.EqualTo(7));
            }
        }
    }

    [Test]
    public void EnumReturnsConsumeTheirUnderlyingIntegerWidth()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var resultType = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.TypeCode")!;
        const string bytes = "48 89 c8 c3";
        var types = X86PointerMemoryTests.Compile(app, [("EnumBits", bytes)], resultType, app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
        var native = Marshal.GetDelegateForFunctionPointer<Native>(cpu.Address);
        foreach (var type in types)
        foreach (var value in Values)
            Assert.That(type.GetMethod("EnumBits")!.Invoke(null, [value, 0L, default(TypeCode)]),
                Is.EqualTo(unchecked((TypeCode)native(value, 0, 0))));
    }

    [TestCase("System.Boolean", "48 39 d1 0f 94 c4 c3")]
    [TestCase("System.Int16", "48 39 d1 0f 94 c0 c3")]
    [TestCase("System.Int32", "48 39 d1 0f 94 c0 c3")]
    [TestCase("System.Int64", "48 39 d1 0f 94 c0 c3")]
    public void UnwrittenObservableBitsAreRejected(string name, string bytes)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var resultType = app.AssembliesByName["mscorlib"].GetTypeByFullName(name)!;
        Assert.That(() => X86PointerMemoryTests.Compile(app, [("Unknown", bytes)], resultType, app.SystemTypes.SystemInt64Type),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("unavailable native register"));
    }

    private static object Narrow(long value, string name) => name switch
    {
        "System.Boolean" => unchecked((byte)value) != 0,
        "System.Byte" => unchecked((byte)value),
        "System.SByte" => unchecked((sbyte)value),
        "System.Int16" => unchecked((short)value),
        "System.UInt16" => unchecked((ushort)value),
        "System.Char" => unchecked((char)value),
        "System.Int32" => unchecked((int)value),
        "System.UInt32" => unchecked((uint)value),
        _ => throw new ArgumentOutOfRangeException(nameof(name)),
    };

    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native return comparisons require x64 Windows or Linux");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Native(long left, long right, long unused);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeMemory(byte* source, long unused, long old);
    private delegate short ManagedMemory(byte* source, long unused, short old);
}
