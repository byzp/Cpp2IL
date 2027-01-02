using System;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeScalarMemoryStoreTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("color", 8)]
    [TestCase("color", 16)]
    [TestCase("color", 32)]
    [TestCase("pair", 8)]
    [TestCase("pair", 16)]
    [TestCase("pair", 32)]
    [TestCase("pair", 64)]
    [TestCase("nested", 16)]
    [TestCase("long", 64)]
    [TestCase("padding", 8)]
    [TestCase("auto", 8)]
    [TestCase("auto", 16)]
    [TestCase("auto", 32)]
    [TestCase("auto", 64)]
    [TestCase("auto-padding", 8)]
    public void ScalarStoresPreserveOnlyTheWrittenRegisterBytes(string kind, int width)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64 execution.");
        foreach (var indexed in new[] { false, true })
        {
            var fixture = BuildModel(kind);
            var program = Program(width, indexed);
            NativeScalarRegisterValueTests.Compile(app, fixture.Assembly, fixture.Module, fixture.Value,
                app.SystemTypes.SystemInt64Type, program);
            var cil = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
            var source = NativeScalarStackStorageTests.Recompile(cil);
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<NativeWrite>(cpu.Address);
            foreach (var image in new[] { cil, source })
            {
                var run = Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
                var type = run.GetParameters()[1].ParameterType;
                var create = typeof(NativeScalarMemoryStoreTests).GetMethod(nameof(CreateBits), BindingFlags.NonPublic | BindingFlags.Static)!
                    .MakeGenericMethod(type).CreateDelegate<Func<ulong, object>>();
                var read = typeof(NativeScalarMemoryStoreTests).GetMethod(nameof(ReadBits), BindingFlags.NonPublic | BindingFlags.Static)!
                    .MakeGenericMethod(type).CreateDelegate<Func<object, ulong>>();
                foreach (var bits in new ulong[] { 0, 1, ulong.MaxValue, 0x80000000, 0x8000000000000000,
                    0x7fffffffffffffff, 0x7f81234580000000, 0xffc12345bf800000, 0x123456789abcdef })
                foreach (var index in indexed ? new ulong[] { 0, 1, 3, unchecked((ulong)-4L), 0x8000000000000000 } : [0UL])
                {
                    var value = create(bits); var originalBits = read(value);
                    var expected = Enumerable.Range(0, 128).Select(offset => (byte)(offset * 37 + 11)).ToArray();
                    var actual = (byte[])expected.Clone();
                    fixed (byte* first = expected, second = actual)
                    {
                        var result = native(first + 64, bits, index);
                        Assert.That(run.Invoke(null, [Pointer.Box(second + 64, typeof(byte*)), value, index]), Is.EqualTo(result));
                    }
                    Assert.That(actual, Is.EqualTo(expected), $"{kind} {width} {indexed} {bits:X16} {index:X16}");
                    Assert.That(read(value), Is.EqualTo(originalBits));
                }
            }
        }
    }

    [TestCase("reference", 64)]
    [TestCase("padding", 16)]
    [TestCase("byte", 16)]
    [TestCase("color", 64)]
    [TestCase("large", 8)]
    [TestCase("auto-padding", 16)]
    [TestCase("auto-padding", 64)]
    public void StoresCannotReadReferencesPaddingOrUndefinedRegisterBytes(string kind, int width)
    {
        var fixture = BuildModel(kind);
        Assert.That(() => NativeScalarRegisterValueTests.Compile(app, fixture.Assembly, fixture.Module, fixture.Value,
            app.SystemTypes.SystemInt64Type, Program(width, false)), Throws.TypeOf<DecompilerException>());
    }

    private (AssemblyDefinition Assembly, ModuleDefinition Module, TypeAnalysisContext Value, TypeDefinition Model) BuildModel(string kind)
    {
        if (!kind.StartsWith("auto", StringComparison.Ordinal)) return NativeScalarRegisterValueTests.BuildModel(app, kind);
        var fixture = NativeScalarRegisterValueTests.BuildModel(app, "singlepair");
        var value = new InjectedTypeAnalysisContext(fixture.Value.DeclaringAssembly, "Tests", "Value", fixture.Value.BaseType,
            TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.AutoLayout);
        fixture.Model.Attributes = (fixture.Model.Attributes & ~A.TypeAttributes.LayoutMask) | A.TypeAttributes.AutoLayout;
        for (var index = 0; index < 2; index++)
        {
            var type = index == 0 && kind == "auto-padding" ? app.SystemTypes.SystemByteType : app.SystemTypes.SystemUInt32Type;
            fixture.Model.Fields[index].Signature!.FieldType = type.ToTypeSignature();
            var field = new InjectedFieldAnalysisContext(fixture.Model.Fields[index].Name!, type, FieldAttributes.Public, value, index * 4);
            field.PutExtraData("AsmResolverField", fixture.Model.Fields[index]);
            value.Fields.Add(field);
        }
        value.PutExtraData("AsmResolverType", fixture.Model);
        return (fixture.Assembly, fixture.Module, value, fixture.Model);
    }

    private static string Program(int width, bool indexed)
    {
        var prefix = width == 16 ? "66" : "";
        var rex = width == 64 ? indexed ? "4a" : "48" : indexed ? "42" : "";
        var store = width == 8 ? "88" : "89";
        return prefix + rex + store + (indexed ? "54410b" : "510b") + "b807000000c3";
    }

    private static object CreateBits<T>(ulong bits) where T : struct
    {
        var value = default(T);
        if (typeof(T).IsAutoLayout)
        {
            object boxed = value;
            var fields = typeof(T).GetFields().OrderBy(field => field.MetadataToken).ToArray();
            fields[0].SetValue(boxed, fields[0].FieldType == typeof(byte) ? (object)(byte)bits : (uint)bits);
            fields[1].SetValue(boxed, (uint)(bits >> 32));
            return boxed;
        }
        for (var index = 0; index < Math.Min(Unsafe.SizeOf<T>(), 8); index++)
            Unsafe.Add(ref Unsafe.As<T, byte>(ref value), index) = (byte)(bits >> (index * 8));
        return value;
    }

    private static ulong ReadBits<T>(object box) where T : struct
    {
        if (typeof(T).IsAutoLayout)
        {
            var fields = typeof(T).GetFields().OrderBy(field => field.MetadataToken).ToArray();
            return Convert.ToUInt64(fields[0].GetValue(box)) | (ulong)(uint)fields[1].GetValue(box)! << 32;
        }
        ref var value = ref Unsafe.Unbox<T>(box); ulong bits = 0;
        for (var index = 0; index < Math.Min(Unsafe.SizeOf<T>(), 8); index++)
            bits |= (ulong)Unsafe.Add(ref Unsafe.As<T, byte>(ref value), index) << (index * 8);
        return bits;
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate long NativeWrite(byte* destination, ulong bits, ulong index);
}
