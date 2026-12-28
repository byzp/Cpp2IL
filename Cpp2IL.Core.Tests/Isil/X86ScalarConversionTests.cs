using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Reflection = System.Reflection;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86ScalarConversionTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [Test]
    public void SignedInstructionWidthAndRoundingMatchCpuAndUnchangedCSharp(
        [Values(32, 64)] int width, [Values(32, 64)] int precision,
        [Values] bool avx, [Values] bool memory, [Values] bool unsigned)
    {
        RequireCpu(avx);
        var prefix = avx
            ? width == 64 ? new byte[] { 0xc4, 0xe1, (byte)(precision == 32 ? 0xf2 : 0xf3) }
                : new byte[] { 0xc5, (byte)(precision == 32 ? 0xf2 : 0xf3) }
            : width == 64 ? new byte[] { (byte)(precision == 32 ? 0xf3 : 0xf2), 0x48, 0x0f }
                : new byte[] { (byte)(precision == 32 ? 0xf3 : 0xf2), 0x0f };
        var code = prefix.Concat(new byte[] { 0x2a, (byte)(memory ? 0x01 : 0xc1), 0xc3 }).ToArray();
        TypeAnalysisContext input = unsigned ? app.SystemTypes.SystemUInt64Type : app.SystemTypes.SystemInt64Type;
        if (memory) input = new PointerTypeAnalysisContext(input);
        var methods = Compile(code, input, precision);
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var single = precision == 32 ? Marshal.GetDelegateForFunctionPointer<IntegerSingle>(cpu.Address) : null;
        var wide = precision == 64 ? Marshal.GetDelegateForFunctionPointer<IntegerDouble>(cpu.Address) : null;
        var random = new Random(872);
        var values = new long[] { 0, 1, -1, int.MinValue, int.MaxValue, long.MinValue, long.MaxValue,
            0x1234567887654321, 16777217, 16777219, -16777217, 9007199254740993, 9007199254740995, -9007199254740993 }
            .Concat(Enumerable.Range(0, 128).Select(_ => random.NextInt64(long.MinValue, long.MaxValue)));
        foreach (var value in values)
        {
            var bits = value;
            var nativeInput = memory ? (long)(&bits) : value;
            var expected = precision == 32 ? BitConverter.SingleToInt32Bits(single!(nativeInput))
                : BitConverter.DoubleToInt64Bits(wide!(nativeInput));
            foreach (var method in methods)
            {
                object argument = memory ? Reflection.Pointer.Box(&bits, method.GetParameters()[0].ParameterType)
                    : unsigned ? (object)unchecked((ulong)value) : value;
                Assert.That(Bits(method.Invoke(null, [argument])!), Is.EqualTo(expected), $"{width}/{precision} {value:X16}");
            }
        }
    }

    [Test]
    public void ScalarPrecisionChangesMatchCpuIncludingNanPayloadsAndSubnormals(
        [Values(32, 64)] int inputPrecision, [Values] bool avx, [Values] bool memory, [Values] bool integerView)
    {
        RequireCpu(avx);
        var prefix = avx ? new byte[] { 0xc5, (byte)(inputPrecision == 32 ? 0xf2 : 0xf3) }
            : new byte[] { (byte)(inputPrecision == 32 ? 0xf3 : 0xf2), 0x0f };
        var move = integerView && !memory ? Convert.FromHexString("66480f6ec1") : Array.Empty<byte>();
        var code = move.Concat(prefix).Concat(new byte[] { 0x5a, (byte)(memory ? 0x01 : 0xc0), 0xc3 }).ToArray();
        TypeAnalysisContext input = integerView ? app.SystemTypes.SystemUInt64Type
            : inputPrecision == 32 ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType;
        if (memory) input = new PointerTypeAnalysisContext(input);
        var methods = Compile(code, input, inputPrecision == 32 ? 64 : 32);
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var fromSingle = Marshal.GetDelegateForFunctionPointer<SingleDouble>(cpu.Address);
        var fromDouble = Marshal.GetDelegateForFunctionPointer<DoubleSingle>(cpu.Address);
        var fromBitsSingle = Marshal.GetDelegateForFunctionPointer<IntegerSingle>(cpu.Address);
        var fromBitsDouble = Marshal.GetDelegateForFunctionPointer<IntegerDouble>(cpu.Address);
        var random = new Random(873);
        ulong[] samples = inputPrecision == 32
            ? [0, 0x80000000, 1, 0x80000001, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 0xff812345, 0x3f800000]
            : [0, 0x8000000000000000, 1, 0x8000000000000001, 0x7fefffffffffffff, 0xffefffffffffffff,
                0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0x7ff0123456789abc, 0xfff0123456789abc,
                0x3ff0000010000000, 0x36a0000000000000, 0x47effffff0000000];
        foreach (var value in samples.Concat(Enumerable.Range(0, 512).Select(_ => unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue)))))
        {
            var bits = unchecked((long)value);
            var nativeInput = memory ? (long)(&bits) : bits;
            object scalar = inputPrecision == 32 ? (object)BitConverter.Int32BitsToSingle(unchecked((int)value)) : BitConverter.Int64BitsToDouble(bits);
            var expected = inputPrecision == 32
                ? BitConverter.DoubleToInt64Bits(memory || integerView ? fromBitsDouble(nativeInput) : fromSingle((float)scalar))
                : BitConverter.SingleToInt32Bits(memory || integerView ? fromBitsSingle(nativeInput) : fromDouble((double)scalar));
            foreach (var method in methods)
            {
                object argument = memory ? Reflection.Pointer.Box(&bits, method.GetParameters()[0].ParameterType) : integerView ? value : scalar;
                Assert.That(Bits(method.Invoke(null, [argument])!), Is.EqualTo(expected), $"{inputPrecision} {value:X16}");
            }
        }
    }

    [TestCase("f30f2ac10f1102c3")]
    [TestCase("f30f2ac1f20f1102c3")]
    [TestCase("f30f5ac00f1102c3")]
    [TestCase("f30f2ac10f28c8c3", true)]
    [TestCase("f30f2ac1ff10c3")]
    [TestCase("f30f2ac1740590eb01c30f1102c3")]
    [TestCase("f2480f2ac1f30f58c1c3")]
    [TestCase("f2480f2ac1f30f10c8c3")]
    [TestCase("f30f2ac10fae02c3")]
    [TestCase("f20f59c10f1102c3")]
    public void ScalarConversionRequiresProvenSurvivingLaneUses(string program, bool scalarOnly = false)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type]);
        var isil = new X86InstructionSet().ConvertMethodInstructions(context, Decode(Convert.FromHexString(program)));
        Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.EqualTo(!scalarOnly));
        if (scalarOnly) Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.IntegerToFloat), Is.True);
    }

    [Test]
    public void BranchesThatOnlyObserveTheDefinedLaneAreRecovered()
    {
        var code = Convert.FromHexString("f30f2ac14885c97404f30f5900c3");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type]);
        var isil = new X86InstructionSet().ConvertMethodInstructions(context, Decode(code));
        Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.IntegerToFloat), Is.True);
        Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.False);
    }

    [Test]
    public void ACompleteZeroOverwriteEndsTheUpperBitDependency()
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type]);
        var isil = new X86InstructionSet().ConvertMethodInstructions(context, Decode(Convert.FromHexString("f30f2ac10f57c00f1102c3")));
        Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.IntegerToFloat), Is.True);
        Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.False);
    }

    [Test]
    public void DoubleArithmeticMatchesCpuAndUnchangedCSharp([Values(0x58, 0x5c, 0x59, 0x5e)] int operation, [Values] bool avx)
    {
        RequireCpu(avx);
        var prefix = avx ? new byte[] { 0xc5, 0xfb } : new byte[] { 0xf2, 0x0f };
        var code = prefix.Concat(new byte[] { (byte)operation, 0xc1, 0xc3 }).ToArray();
        var methods = Compile(code, [app.SystemTypes.SystemDoubleType, app.SystemTypes.SystemDoubleType], 64);
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var native = Marshal.GetDelegateForFunctionPointer<DoubleArithmetic>(cpu.Address);
        var random = new Random(874);
        double[] samples = [0, -0d, 1, -1, double.Epsilon, -double.Epsilon, double.MaxValue, double.MinValue,
            double.PositiveInfinity, double.NegativeInfinity, double.NaN, BitConverter.Int64BitsToDouble(0x7ff0123456789abc),
            1.0000000000000002, 1e300, 1e-300];
        var pairs = samples.SelectMany(left => samples.Select(right => (left, right)))
            .Concat(Enumerable.Range(0, 512).Select(_ => (BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue)),
                BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue)))));
        foreach (var (left, right) in pairs)
        {
            var expected = BitConverter.DoubleToInt64Bits(native(left, right));
            foreach (var method in methods)
                Assert.That(Bits(method.Invoke(null, [left, right])!), Is.EqualTo(expected), $"{operation:X}/{avx} {left:R}/{right:R}");
        }
    }

    private Reflection.MethodInfo[] Compile(byte[] code, TypeAnalysisContext input, int precision) => Compile(code, [input], precision);

    private Reflection.MethodInfo[] Compile(byte[] code, TypeAnalysisContext[] inputs, int precision)
    {
        var result = precision == 32 ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", result,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, inputs);
        var set = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(set.ConvertMethodInstructions(context, Decode(code)));
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.False);
        context.ParameterOperands = set.GetParameterOperandsFromMethod(context); StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        var assembly = new AssemblyDefinition("ScalarConversion" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ScalarConversion.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Convert", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var definition = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(result.ToTypeSignature(), inputs.Select(input => input.ToTypeSignature()).ToArray())); type.Methods.Add(definition);
        IlGenerator.GenerateIl(context, definition);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var image = stream.ToArray();
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ScalarConversion.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("ScalarConversion.dll", new MemoryStream(image));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ScalarConversionSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(root, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var rebuilt = new MemoryStream(); var emit = compilation.Emit(rebuilt);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        return new[] { image, rebuilt.ToArray() }.Select(bytes => Reflection.Assembly.Load(bytes).GetType("Tests.Convert")!.GetMethod("Run")!).ToArray();
    }

    private static long Bits(object value) => value is float single ? BitConverter.SingleToInt32Bits(single) : BitConverter.DoubleToInt64Bits((double)value);
    private static N.Instruction[] Decode(byte[] bytes)
    {
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); var body = new List<N.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode()); return body.ToArray();
    }
    private static void RequireCpu(bool avx)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires x64 native execution");
        if (avx && !System.Runtime.Intrinsics.X86.Avx.IsSupported) Assert.Ignore("Requires an AVX CPU");
    }
    private delegate float IntegerSingle(long value);
    private delegate double IntegerDouble(long value);
    private delegate double SingleDouble(float value);
    private delegate float DoubleSingle(double value);
    private delegate double DoubleArithmetic(double left, double right);
}
