using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using System.IO;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeScalarStackStorageTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("48 89 54 24 08 8b 44 24 0c", "high")]
    [TestCase("4c 89 44 24 08 89 54 24 0c 48 8b 44 24 08", "upper-write")]
    [TestCase("4c 89 44 24 08 66 89 54 24 09 48 8b 44 24 08", "word-write")]
    [TestCase("4c 89 44 24 08 88 54 24 09 48 8b 44 24 08", "byte-write")]
    [TestCase("4c 89 44 24 08 89 54 24 0a 48 8b 44 24 08", "unaligned-write")]
    [TestCase("4c 89 44 24 08 48 89 54 24 0c 48 8b 44 24 08", "twelve-bytes")]
    public void PartialOverlappingWritesAndReadsKeepEveryNativeByteInUnchangedCSharp(string operations, string kind)
    {
        RequireNative();
        var program = "48 83 ec 28 " + operations + " 48 83 c4 28 c3";
        var runs = Compile(program, app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<IntegerCall>(cpu.Address);
        long[] values = [0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdefL];
        foreach (var x in values) foreach (var y in values)
        {
            var mask = kind switch { "word-write" => 0xffffUL << 8, "byte-write" => 0xffUL << 8,
                "unaligned-write" => 0xffffffffUL << 16, _ => 0xffffffffUL << 32 };
            var inserted = kind switch { "word-write" => ((ulong)x & 0xffff) << 8, "byte-write" => ((ulong)x & 0xff) << 8,
                "unaligned-write" => ((ulong)x & 0xffffffff) << 16, _ => ((ulong)x & 0xffffffff) << 32 };
            var expected = kind == "high" ? (long)((ulong)x >> 32) : unchecked((long)(((ulong)y & ~mask) | inserted));
            Assert.That(native(null, x, y), Is.EqualTo(expected));
            foreach (var run in runs)
                Assert.That(((IntegerCall)run.CreateDelegate(typeof(IntegerCall)))(null, x, y), Is.EqualTo(expected));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void IntegerStackBitsAreReinterpretedAsTheOriginalFloatOrDouble(bool single)
    {
        RequireNative();
        var program = "48 83 ec 28 48 89 54 24 08 " + (single ? "f3 0f 10 44 24 0c" : "f2 0f 10 44 24 08") + " 48 83 c4 28 c3";
        var type = single ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType;
        var runs = Compile(program, type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program), floating: true);
        ulong[] bits = single ? [0, 1, 0x80000000, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc12345, 0xffc12345, 0x12345678]
            : [0, 1, 0x8000000000000000, 0x3ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0xfff8123456789abc];
        foreach (var value in bits)
        {
            var packed = unchecked((long)(single ? value << 32 | 0xabcdef : value));
            if (single)
            {
                var native = Marshal.GetDelegateForFunctionPointer<SingleCall>(cpu.Address);
                Assert.That((uint)BitConverter.SingleToInt32Bits(native(null, packed, 0)), Is.EqualTo((uint)value));
                foreach (var run in runs)
                    Assert.That((uint)BitConverter.SingleToInt32Bits(((SingleCall)run.CreateDelegate(typeof(SingleCall)))(null, packed, 0)), Is.EqualTo((uint)value));
            }
            else
            {
                var native = Marshal.GetDelegateForFunctionPointer<DoubleCall>(cpu.Address);
                Assert.That((ulong)BitConverter.DoubleToInt64Bits(native(null, packed, 0)), Is.EqualTo(value));
                foreach (var run in runs)
                    Assert.That((ulong)BitConverter.DoubleToInt64Bits(((DoubleCall)run.CreateDelegate(typeof(DoubleCall)))(null, packed, 0)), Is.EqualTo(value));
            }
        }
    }

    [Test]
    public void ReadingUnwrittenBytesCannotUseManagedLocalInitialization()
        => Assert.That(() => Compile("48 83 ec 28 89 54 24 08 48 8b 44 24 08 48 83 c4 28 c3", app.SystemTypes.SystemInt64Type),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized byte"));

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void AtomicOrPreservesInitializedStackBytesAndItsObservedZeroFlag(bool wide, bool flags)
    {
        RequireNative();
        var program = "48 83 ec 28 48 89 54 24 08 "
            + (wide ? "f0 4c 09 44 24 08 " : "f0 44 09 44 24 08 ")
            + (flags ? "0f 94 c0 0f b6 c0 8b 4c 24 0c " : "8b 4c 24 0c 48 8b 44 24 08 ")
            + "48 83 c4 28 c3";
        var runs = Compile(program, app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<IntegerCall>(cpu.Address);
        long[] values = [0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdefL];
        foreach (var initial in values) foreach (var mask in values)
        {
            var updated = wide ? initial | mask : unchecked((long)((ulong)initial & 0xffffffff00000000UL | (uint)(initial | mask)));
            var expected = flags ? (wide ? updated == 0 : (uint)updated == 0) ? 1L : 0L : updated;
            Assert.That(native(null, initial, mask), Is.EqualTo(expected));
            foreach (var run in runs)
                Assert.That(((IntegerCall)run.CreateDelegate(typeof(IntegerCall)))(null, initial, mask), Is.EqualTo(expected));
        }
    }

    [Test]
    public void AtomicReadModifyWriteCannotInventUninitializedHighStackBytes()
        => Assert.That(() => Compile("48 83 ec 28 89 54 24 08 f0 4c 09 44 24 08 48 8b 44 24 08 48 83 c4 28 c3", app.SystemTypes.SystemInt64Type),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized byte"));

    [TestCase(false)]
    [TestCase(true)]
    public void CapturedIntegerStackBitsSurviveLaterOverlappingWrites(bool wide)
    {
        RequireNative();
        var program = "48 83 ec 28 48 89 54 24 08 "
            + (wide ? "48 8b 44 24 08 44 89 44 24 08" : "8b 44 24 08 4c 89 44 24 08")
            + " 48 83 c4 28 c3";
        var runs = Compile(program, app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<IntegerCall>(cpu.Address);
        long[] values = [0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdefL];
        foreach (var value in values) foreach (var replacement in values)
        {
            var expected = native(null, value, replacement);
            Assert.That(expected, Is.EqualTo(wide ? value : unchecked((long)(uint)value)));
            foreach (var run in runs)
                Assert.That(((IntegerCall)run.CreateDelegate(typeof(IntegerCall)))(null, value, replacement), Is.EqualTo(expected));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CapturedFloatingStackBitsSurviveLaterOverlappingWrites(bool single)
    {
        RequireNative();
        var program = "48 83 ec 28 48 89 54 24 08 "
            + (single ? "f3 0f 10 44 24 08 4c 89 44 24 08" : "f2 0f 10 44 24 08 44 89 44 24 08")
            + " 48 83 c4 28 c3";
        var runs = Compile(program, single ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType, app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program));
        ulong[] bits = single ? [0, 1, 0x80000000, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345]
            : [0, 1, 0x8000000000000000, 0x3ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0x7ff0123456789abc];
        foreach (var value in bits) foreach (var replacement in bits)
        {
            if (single)
            {
                var native = Marshal.GetDelegateForFunctionPointer<CapturedSingleCall>(cpu.Address);
                var expected = unchecked((uint)BitConverter.SingleToInt32Bits(native(null, unchecked((long)value), unchecked((long)replacement))));
                Assert.That(expected, Is.EqualTo((uint)value));
                foreach (var run in runs)
                    Assert.That(unchecked((uint)BitConverter.SingleToInt32Bits(((CapturedSingleCall)run.CreateDelegate(typeof(CapturedSingleCall)))(null,
                        unchecked((long)value), unchecked((long)replacement)))), Is.EqualTo(expected));
            }
            else
            {
                var native = Marshal.GetDelegateForFunctionPointer<CapturedDoubleCall>(cpu.Address);
                var expected = unchecked((ulong)BitConverter.DoubleToInt64Bits(native(null, unchecked((long)value), unchecked((long)replacement))));
                Assert.That(expected, Is.EqualTo(value));
                foreach (var run in runs)
                    Assert.That(unchecked((ulong)BitConverter.DoubleToInt64Bits(((CapturedDoubleCall)run.CreateDelegate(typeof(CapturedDoubleCall)))(null,
                        unchecked((long)value), unchecked((long)replacement)))), Is.EqualTo(expected));
            }
        }
    }

    [Test]
    public void AnOpaqueCalleeCannotTreatABoundedByteRegionAsTheWholeNativeFrame()
        => Assert.That(() => Compile("48 83 ec 28 48 89 54 24 08 8b 44 24 0c 48 8d 4c 24 08 e8 00 10 00 00 48 83 c4 28 c3", app.SystemTypes.SystemInt64Type),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("bounded native scalar stack address escape"));

    [Test]
    public void FloatingPointStoresKeepTheirRawBitsAndUnwrittenNeighboringBytes()
    {
        RequireNative();
        var program = "48 83 ec 28 48 89 54 24 08 f3 0f 11 54 24 0c 48 8b 44 24 08 48 83 c4 28 c3";
        var runs = Compile(program, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemSingleType);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(program), floating: true);
        var native = Marshal.GetDelegateForFunctionPointer<MixedCall>(cpu.Address);
        foreach (var x in new[] { 0L, -1L, long.MinValue, 0x123456789abcdefL })
        foreach (var bits in new[] { 0, 1, int.MinValue, 0x3f800000, 0x7f800000, 0x7fc12345, unchecked((int)0xffc12345) })
        {
            var y = BitConverter.Int32BitsToSingle(bits);
            var expected = unchecked((long)((ulong)x & 0xffffffff | (ulong)(uint)bits << 32));
            Assert.That(native(null, x, y), Is.EqualTo(expected));
            foreach (var run in runs)
                Assert.That(((MixedCall)run.CreateDelegate(typeof(MixedCall)))(null, x, y), Is.EqualTo(expected));
        }
    }

    private Reflection.MethodInfo[] Compile(string program, TypeAnalysisContext returnType, TypeAnalysisContext? inputType = null)
    {
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var parameters = new[] { pointer, app.SystemTypes.SystemInt64Type, inputType ?? returnType };
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", returnType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, parameters);
        var bytes = Hex(program); var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var assembly = new AssemblyDefinition("ScalarStack" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ScalarStack.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(returnType.ToTypeSignature(), parameters.Select(p => p.ToTypeSignature()).ToArray())); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = Recompile(image);
        return new[] { image, rebuilt }.Select(b => Reflection.Assembly.Load(b).GetType("Tests.Calls")!.GetMethod("Run")!).ToArray();
    }

    internal static byte[] Recompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ScalarStack.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("ScalarStack.dll", new MemoryStream(image));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ScalarStackSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + Environment.NewLine + source);
        return output.ToArray();
    }

    private static byte[] Hex(string value) => Convert.FromHexString(value.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long IntegerCall(byte* pointer, long x, long y);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float SingleCall(byte* pointer, long x, float y);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double DoubleCall(byte* pointer, long x, double y);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long MixedCall(byte* pointer, long x, float y);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float CapturedSingleCall(byte* pointer, long x, long y);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double CapturedDoubleCall(byte* pointer, long x, long y);
}
