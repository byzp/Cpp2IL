using System;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Tests.Isil;
using LibCpp2IL;

namespace Cpp2IL.Core.Tests;

public class MetadataUsageDecodingTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2022Game();

    [TestCase(MetadataUsageType.TypeInfo)]
    [TestCase(MetadataUsageType.Type)]
    [TestCase(MetadataUsageType.MethodDef)]
    [TestCase(MetadataUsageType.FieldInfo)]
    [TestCase(MetadataUsageType.StringLiteral)]
    [TestCase(MetadataUsageType.MethodRef)]
    public void OnlyTaggedValuesDecodeAsMetadata(MetadataUsageType kind)
    {
        Assert.That(app.MetadataVersion, Is.GreaterThanOrEqualTo(27));
        const uint index = 13;
        var token = ((uint)kind << 29) | (index << 1) | 1;
        var decoded = MetadataUsage.DecodeMetadataUsage(token, 0x1000, app.LibCpp2IlContext);
        Assert.That(decoded, Is.Not.Null);
        Assert.That(decoded!.Type, Is.EqualTo(kind));
        Assert.That(decoded.RawValue, Is.EqualTo(index));
        Assert.That(decoded.Offset, Is.EqualTo(0x1000));
        Assert.That(MetadataUsage.DecodeMetadataUsage(token & ~1UL, 0x1000, app.LibCpp2IlContext), Is.Null);
    }

    [TestCase(0x180002B40UL)]
    [TestCase(0x1800037C0UL)]
    [TestCase(0x20000000UL)]
    [TestCase(0x40000000UL)]
    [TestCase(0x80000000UL)]
    [TestCase(0xA0000000UL)]
    [TestCase(0xC0000000UL)]
    public void AlignedRuntimePointersNeverBecomeMetadataUsages(ulong pointer)
    {
        Assert.That(MetadataUsage.DecodeMetadataUsage(pointer, 0x1000, app.LibCpp2IlContext), Is.Null);
    }

    [Test]
    public void TokenPredicateMatchesTheNativeInitializer()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        // The original initializer distinguishes pointers from tokens using
        // the low bit before decoding the 32-bit kind and index.
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("F6C1017406B801000000C333C0C3"));
        var native = Marshal.GetDelegateForFunctionPointer<Predicate>(cpu.Address);
        foreach (var kind in new[] { MetadataUsageType.TypeInfo, MetadataUsageType.Type, MetadataUsageType.MethodDef, MetadataUsageType.FieldInfo,
                     MetadataUsageType.StringLiteral, MetadataUsageType.MethodRef })
        foreach (var index in new uint[] { 0, 1, 13 })
        foreach (var tagged in new[] { false, true })
        {
            var bits = ((ulong)kind << 29) | ((ulong)index << 1) | (tagged ? 1UL : 0);
            var decoded = MetadataUsage.DecodeMetadataUsage(bits, 0x1000, app.LibCpp2IlContext);
            Assert.That(decoded != null, Is.EqualTo(native(bits, 0, 0) != 0));
        }
    }

    [Test]
    public void LegacyIndicesDoNotHaveAPointerTag()
    {
        var legacy = TestGameLoader.LoadSimple2019Game();
        Assert.That(legacy.MetadataVersion, Is.LessThan(27));
        var token = ((uint)MetadataUsageType.TypeInfo << 29) | 12;
        Assert.That(MetadataUsage.DecodeMetadataUsage(token, 0x1000, legacy.LibCpp2IlContext)!.RawValue, Is.EqualTo(12));
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int Predicate(ulong bits, long unused, long other);
}
