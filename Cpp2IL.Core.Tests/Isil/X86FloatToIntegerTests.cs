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
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests.Isil;

public class X86FloatToIntegerTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(32, 32, false)]
    [TestCase(32, 64, false)]
    [TestCase(64, 32, false)]
    [TestCase(64, 64, false)]
    [TestCase(32, 32, true)]
    [TestCase(32, 64, true)]
    [TestCase(64, 32, true)]
    [TestCase(64, 64, true)]
    public void TruncationIndefiniteAndUpperRegisterBitsMatchCpuAndUnchangedCSharp(int precision, int width, bool avx)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 Linux or Windows CPU");
        if (avx && !System.Runtime.Intrinsics.X86.Avx.IsSupported) Assert.Ignore("AVX CPU fixture");
        var prefix = avx ? width == 64 ? new byte[] { 0xc4, 0xe1, (byte)(precision == 32 ? 0xfa : 0xfb) }
                : new byte[] { 0xc5, (byte)(precision == 32 ? 0xfa : 0xfb) }
            : width == 64 ? new byte[] { (byte)(precision == 32 ? 0xf3 : 0xf2), 0x48, 0x0f }
                : new byte[] { (byte)(precision == 32 ? 0xf3 : 0xf2), 0x0f };
        var bytes = prefix.Concat(new byte[] { 0x2c, 0xc0, 0xc3 }).ToArray();
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = decoder.Decode();
        Assert.That(native.IsInvalid, Is.False);
        var instructions = new X86InstructionSet().GetIsilFromInstruction(native);
        Assert.That(instructions, Has.Count.EqualTo(1));
        Assert.That(instructions[0].OpCode, Is.EqualTo(OpCode.FloatToInteger));
        var context = Context(precision, instructions);
        using var cpu = new NativeCode(bytes);
        if (precision == 32)
        {
            var original = Marshal.GetDelegateForFunctionPointer<SingleConversion>(cpu.Address);
            var methods = Compile(context, precision).Select(m => (Func<float, long>)m.CreateDelegate(typeof(Func<float, long>))).ToArray();
            var random = new Random(819);
            var values = Samples().Select(x => (float)x).Concat(Enumerable.Range(0, 1024)
                .Select(_ => BitConverter.Int32BitsToSingle(random.Next(int.MinValue, int.MaxValue))));
            foreach (var value in values)
                foreach (var method in methods) Assert.That(method(value), Is.EqualTo(original(value)), $"{precision}/{width} bits {BitConverter.SingleToInt32Bits(value):X8}");
        }
        else
        {
            var original = Marshal.GetDelegateForFunctionPointer<DoubleConversion>(cpu.Address);
            var methods = Compile(context, precision).Select(m => (Func<double, long>)m.CreateDelegate(typeof(Func<double, long>))).ToArray();
            var random = new Random(820);
            var values = Samples().Concat(Enumerable.Range(0, 1024)
                .Select(_ => BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue))));
            foreach (var value in values)
                foreach (var method in methods) Assert.That(method(value), Is.EqualTo(original(value)), $"{precision}/{width} bits {BitConverter.DoubleToInt64Bits(value):X16}");
        }
    }

    [TestCase(32)]
    [TestCase(64)]
    public void PropagatedIntegerConstantsAreFloatingBitPatterns(int precision)
    {
        var value = precision == 32 ? (IOperand)new Immediate(BitConverter.SingleToInt32Bits(-123.75f))
            : new Immediate(BitConverter.DoubleToInt64Bits(-123.75));
        var instructions = new List<Instruction> { new(0, OpCode.FloatToInteger, new Register(null, "rax"), value, new Immediate(precision), new Immediate(64)) };
        foreach (var method in Compile(Context(precision, instructions), precision))
            Assert.That(method.Invoke(null, [precision == 32 ? (object)0f : 0d]), Is.EqualTo(-123L));
    }

    [Test]
    public void IncompatibleDynamicSourceDoesNotBecomeANumericCast()
    {
        var instructions = new List<Instruction> { new(0, OpCode.FloatToInteger, new Register(null, "rax"), new Register(null, "xmm0"), new Immediate(32), new Immediate(64)) };
        var context = Context(32, instructions);
        context.ParameterLocals[0].Type = app.SystemTypes.SystemInt32Type;
        Assert.That(() => Compile(context, 32), Throws.TypeOf<DecompilerException>().With.Message.Contains("incompatible type"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OnlyReadOnlyPeFloatingDataCanBecomeAConstant(bool writable)
    {
        using var pe = new System.Reflection.PortableExecutable.PEReader(new MemoryStream(app.Binary.GetRawBinaryContent().ToArray()));
        var section = pe.PEHeaders.SectionHeaders.First(s => s.SizeOfRawData >= 8
            && (s.SectionCharacteristics & System.Reflection.PortableExecutable.SectionCharacteristics.MemRead) != 0
            && ((s.SectionCharacteristics & System.Reflection.PortableExecutable.SectionCharacteristics.MemWrite) != 0) == writable);
        var address = pe.PEHeaders.PEHeader!.ImageBase + (ulong)section.VirtualAddress;
        var native = Iced.Intel.Instruction.Create(Iced.Intel.Code.Cvttsd2si_r64_xmmm64, Iced.Intel.Register.RAX,
            new Iced.Intel.MemoryOperand(Iced.Intel.Register.RIP, Iced.Intel.Register.None, 1, (long)address, 8));
        native.IP = address - 32;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "ReadData", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, []);
        var lifted = new X86InstructionSet().ConvertMethodInstructions(context, [native]);
        var source = lifted.Single(i => i.OpCode == OpCode.FloatToInteger).Operands[1];
        if (writable)
        {
            Assert.That(source, Is.TypeOf<MemoryOperand>());
            Assert.That(((MemoryOperand)source).WidthBits, Is.EqualTo(64));
            Assert.That(((MemoryOperand)source).IsFloatingPoint, Is.True);
        }
        else
        {
            Assert.That(source, Is.TypeOf<DoubleLiteral>());
            var bytes = app.Binary.GetRawBinaryContent().Slice(section.PointerToRawData, 8).ToArray();
            Assert.That(BitConverter.DoubleToInt64Bits(((DoubleLiteral)source).Value), Is.EqualTo(BitConverter.ToInt64(bytes)));
        }
    }

    private MethodAnalysisContext Context(int precision, List<Instruction> instructions)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Convert", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [precision == 32 ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType]);
        instructions.Add(new Instruction(instructions.Count, OpCode.Return, new Register(null, "rax")));
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        context.ParameterOperands = [new Register(null, "xmm0")];
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        return context;
    }

    private static double[] Samples()
    {
        var bounds = new[] { 2147483648d, -2147483648d, 9223372036854775808d, -9223372036854775808d };
        return new[] { 0d, -0d, 0.25, -0.25, 1.75, -1.75, 123.999, -123.999, double.NaN,
            double.PositiveInfinity, double.NegativeInfinity, double.Epsilon, -double.Epsilon, float.Epsilon, -float.Epsilon,
            double.MaxValue, double.MinValue, -2147483648.75 }
            .Concat(bounds.SelectMany(x => new[] { x, Math.BitDecrement(x), Math.BitIncrement(x) })).ToArray();
    }

    private static System.Reflection.MethodInfo[] Compile(MethodAnalysisContext context, int precision)
    {
        var assembly = new AssemblyDefinition("FloatConvert" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FloatConvert.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "FloatConvert", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [precision == 32 ? module.CorLibTypeFactory.Single : module.CorLibTypeFactory.Double])); type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        var direct = System.Reflection.Assembly.Load(bytes).GetType("Tests.FloatConvert")!.GetMethod("Run")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("FloatConvert.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("FloatConvert.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("FloatConvertSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var compiled = new MemoryStream(); var emit = compilation.Emit(compiled);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        return [direct, System.Reflection.Assembly.Load(compiled.ToArray()).GetType("Tests.FloatConvert")!.GetMethod("Run")!];
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long SingleConversion(float value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long DoubleConversion(double value);
    private sealed class NativeCode : IDisposable
    {
        public IntPtr Address { get; }
        public NativeCode(byte[] bytes)
        {
            Address = OperatingSystem.IsWindows() ? VirtualAlloc(IntPtr.Zero, 4096, 0x3000, 4) : mmap(IntPtr.Zero, 4096, 3, 0x22, -1, IntPtr.Zero);
            if (Address == IntPtr.Zero || Address == (IntPtr)(-1)) throw new InvalidOperationException("native mapping failed");
            Marshal.Copy(bytes, 0, Address, bytes.Length);
            if (!(OperatingSystem.IsWindows() ? VirtualProtect(Address, 4096, 0x20, out _) : mprotect(Address, 4096, 5) == 0)) throw new InvalidOperationException("native protection failed");
        }
        public void Dispose() { if (OperatingSystem.IsWindows()) VirtualFree(Address, 0, 0x8000); else munmap(Address, 4096); }
        [DllImport("libc")] private static extern IntPtr mmap(IntPtr address, nuint size, int protection, int flags, int fd, IntPtr offset);
        [DllImport("libc")] private static extern int mprotect(IntPtr address, nuint size, int protection);
        [DllImport("libc")] private static extern int munmap(IntPtr address, nuint size);
        [DllImport("kernel32.dll")] private static extern IntPtr VirtualAlloc(IntPtr address, nuint size, uint allocation, uint protection);
        [DllImport("kernel32.dll")] private static extern bool VirtualProtect(IntPtr address, nuint size, uint protection, out uint previous);
        [DllImport("kernel32.dll")] private static extern bool VirtualFree(IntPtr address, uint size, uint operation);
    }
}
