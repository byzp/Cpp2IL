using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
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

public unsafe class X86WideDivisionTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(8, false)] [TestCase(8, true)]
    [TestCase(16, false)] [TestCase(16, true)]
    [TestCase(32, false)] [TestCase(32, true)]
    [TestCase(64, false)] [TestCase(64, true)]
    public void DoubleWidthQuotientsAndFaultsMatchAnIndependentBigIntegerOracle(int width, bool signed)
    {
        foreach (var (low, high, divisor) in Samples(width))
        {
            var expected = Oracle(low, high, divisor, width, signed);
            ulong Run() => signed ? Cpp2ILInjected.IntegerDivision.DivideSigned(low, high, divisor, width)
                : Cpp2ILInjected.IntegerDivision.DivideUnsigned(low, high, divisor, width);
            if (expected.Fault != null) Assert.That(() => Run(), Throws.TypeOf(expected.Fault));
            else Assert.That(Run(), Is.EqualTo(expected.Quotient), $"{low:X}:{high:X}/{divisor:X}");
        }
    }

    [TestCase(8, false, "r8")] [TestCase(8, true, "r8")]
    [TestCase(16, false, "r8")] [TestCase(16, true, "r8")]
    [TestCase(32, false, "r8")] [TestCase(32, true, "r8")]
    [TestCase(64, false, "r8")] [TestCase(64, true, "r8")]
    [TestCase(8, false, "rax")] [TestCase(8, true, "rax")]
    [TestCase(16, false, "rax")] [TestCase(16, true, "rax")]
    [TestCase(32, false, "rax")] [TestCase(32, true, "rax")]
    [TestCase(64, false, "rax")] [TestCase(64, true, "rax")]
    [TestCase(16, false, "rdx")] [TestCase(16, true, "rdx")]
    [TestCase(32, false, "rdx")] [TestCase(32, true, "rdx")]
    [TestCase(64, false, "rdx")] [TestCase(64, true, "rdx")]
    [TestCase(8, false, "ah")] [TestCase(8, true, "ah")]
    [TestCase(8, false, "dh")] [TestCase(8, true, "dh")]
    [TestCase(8, false, "memory")] [TestCase(8, true, "memory")]
    [TestCase(16, false, "memory")] [TestCase(16, true, "memory")]
    [TestCase(32, false, "memory")] [TestCase(32, true, "memory")]
    [TestCase(64, false, "memory")] [TestCase(64, true, "memory")]
    [TestCase(8, true, "r8", true)] [TestCase(16, true, "r8", true)]
    [TestCase(32, true, "r8", true)] [TestCase(64, true, "r8", true)]
    public void OriginalDivAndIdivRegistersMatchRecoveredCilAndUnchangedCSharp(int width, bool signed, string source, bool signExtended = false)
    {
        RequireNativeHost();
        var instruction = (signExtended ? Hex(width switch { 8 => "66 98", 16 => "66 99", 32 => "99", _ => "48 99" }) : []).Concat(MachineInstruction(width, signed, source)).ToArray();
        var types = Compile(instruction);
        var prefix = OperatingSystem.IsWindows() ? "48 89 c8" : "49 89 c9 48 89 f8 49 89 d0 48 89 f2";
        var suffix = "49 89 01 49 89 51 08 c3";
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(prefix).Concat(instruction).Concat(Hex(suffix)).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<NativeDivide>(cpu.CodeAddress);
        var buffer = stackalloc byte[24];
        var actual = types.Select(type => new[]
        {
            (ReadDivide)type.GetMethod("Read_rax")!.CreateDelegate(typeof(ReadDivide)),
            (ReadDivide)type.GetMethod("Read_rdx")!.CreateDelegate(typeof(ReadDivide)),
        }).ToArray();
        var valid = 0;
        foreach (var (low, high, externalDivisor) in Samples(width))
        {
            ulong divisor = source switch
            {
                "rax" => low, "rdx" => high, "ah" => low >> 8, "dh" => high >> 8, _ => externalDivisor,
            };
            ulong dividendLow = low, dividendHigh = width == 8 ? low >> 8 : high;
            if (signExtended) dividendHigh = (low & (1UL << (width - 1))) == 0 ? 0 : Mask(width);
            var expected = Oracle(dividendLow, dividendHigh, divisor, width, signed);
            *(ulong*)(buffer + 16) = externalDivisor;
            var description = $"{width} {(signed ? "idiv" : "div")} {source}: {high:X}:{low:X}/{divisor:X}";
            if (expected.Fault != null)
            {
                // Do not execute #DE in this process. Both generated versions
                // must retain its reason, even if the output register is unused.
                foreach (var methods in actual)
                foreach (var method in methods)
                {
                    Type? fault = null;
                    try { method(unchecked((long)low), unchecked((long)high), unchecked((long)externalDivisor), buffer); }
                    catch (Exception error) { fault = error.GetType(); }
                    Assert.That(fault, Is.EqualTo(expected.Fault), description);
                }
                continue;
            }
            native(unchecked((long)low), unchecked((long)high), unchecked((long)externalDivisor), buffer);
            var nativeLow = *(ulong*)buffer;
            var nativeHigh = *(ulong*)(buffer + 8);
            ulong mask = Mask(width);
            var expectedLow = width == 8 ? (low & ~0xffffUL) | expected.Quotient | (expected.Remainder << 8)
                : width == 16 ? (low & ~mask) | expected.Quotient : expected.Quotient;
            var expectedHigh = width == 8 ? high : width == 16 ? (high & ~mask) | expected.Remainder : expected.Remainder;
            Assert.That(nativeLow, Is.EqualTo(expectedLow), description + " CPU quotient register");
            Assert.That(nativeHigh, Is.EqualTo(expectedHigh), description + " CPU remainder register");
            foreach (var methods in actual)
            {
                Assert.That(unchecked((ulong)methods[0](unchecked((long)low), unchecked((long)high), unchecked((long)externalDivisor), buffer)),
                    Is.EqualTo(nativeLow), description + " recovered quotient register");
                Assert.That(unchecked((ulong)methods[1](unchecked((long)low), unchecked((long)high), unchecked((long)externalDivisor), buffer)),
                    Is.EqualTo(nativeHigh), description + " recovered remainder register");
            }
            valid++;
        }
        Assert.That(valid, !signed && source is "rdx" or "ah" ? Is.Zero : Is.GreaterThan(20),
            "Unsigned division by the dividend's high word necessarily overflows; other forms must exercise successful CPU division");
    }

    [Test]
    public void DeadDivisionStillFaultsAndLiveUndefinedFlagsCannotClaimRecovery()
    {
        var undefined = new X86InstructionSet().GetIsilFromInstruction(Decode(MachineInstruction(64, false, "r8"))).ToList();
        Assert.That(undefined.Where(instruction => instruction.OpCode == OpCode.UnknownValue).Select(instruction => ((Register)instruction.Destination!).Name),
            Is.EquivalentTo(new[] { "CF", "OF", "SF", "ZF", "AF", "PF" }));
        var context = Context(MachineInstruction(64, false, "r8"), "ZF");
        Assert.That(context.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.UnknownValue), Is.True);
        var (assembly, type) = NewAssembly();
        var method = Method(type, "ZF");
        Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>().With.Message.Contains("Undefined integer division flag"));
        var dead = Context(MachineInstruction(64, false, "r8"), "constant");
        Assert.That(dead.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.DivideWideUnsigned), Is.True,
            "An unused quotient does not remove the original division fault");
    }

    [TestCase("66 98", 8, 16, false)]
    [TestCase("98", 16, 32, false)]
    [TestCase("48 98", 32, 64, false)]
    [TestCase("66 99", 16, 16, true)]
    [TestCase("99", 32, 32, true)]
    [TestCase("48 99", 64, 64, true)]
    public void ImplicitSignExtensionPreservesRegisterWidthsAndComparisonFlags(string program, int sourceWidth, int destinationWidth, bool highHalf)
    {
        RequireNativeHost();
        var bytes = Hex("4d 39 c0").Concat(Hex(program)).ToArray(); // CMP r8,r8: ZF=1 and CF=0.
        var types = Compile(bytes, ["rax", "rdx", "CF", "ZF"]);
        var prefix = OperatingSystem.IsWindows() ? "48 89 c8" : "49 89 c9 48 89 f8 49 89 d0 48 89 f2";
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(prefix).Concat(bytes)
            .Concat(Hex("49 89 01 49 89 51 08 41 0f 92 41 10 41 0f 94 41 11 c3")).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<NativeDivide>(cpu.CodeAddress);
        var buffer = stackalloc byte[24];
        var values = new ulong[] { 0, 1, 127, 128, 255, 32767, 32768, 65535, int.MaxValue, 0x80000000, uint.MaxValue,
            1UL << 63, long.MaxValue, ulong.MaxValue, 0xABCD123487654321 };
        foreach (var low in values)
        foreach (var high in values)
        {
            long extended = sourceWidth switch { 8 => unchecked((sbyte)low), 16 => unchecked((short)low), 32 => unchecked((int)low), _ => unchecked((long)low) };
            ulong value = highHalf ? extended < 0 ? ulong.MaxValue : 0 : unchecked((ulong)extended);
            var expectedLow = highHalf ? low : destinationWidth < 32 ? (low & ~Mask(destinationWidth)) | (value & Mask(destinationWidth)) : value & Mask(destinationWidth);
            var expectedHigh = !highHalf ? high : destinationWidth < 32 ? (high & ~Mask(destinationWidth)) | (value & Mask(destinationWidth)) : value & Mask(destinationWidth);
            native(unchecked((long)low), unchecked((long)high), 7, buffer);
            Assert.That(*(ulong*)buffer, Is.EqualTo(expectedLow), program);
            Assert.That(*(ulong*)(buffer + 8), Is.EqualTo(expectedHigh), program);
            Assert.That(buffer[16], Is.Zero); Assert.That(buffer[17], Is.EqualTo(1));
            foreach (var type in types)
            {
                var readLow = (ReadDivide)type.GetMethod("Read_rax")!.CreateDelegate(typeof(ReadDivide));
                var readHigh = (ReadDivide)type.GetMethod("Read_rdx")!.CreateDelegate(typeof(ReadDivide));
                var carry = (ReadFlag)type.GetMethod("Read_CF")!.CreateDelegate(typeof(ReadFlag));
                var zero = (ReadFlag)type.GetMethod("Read_ZF")!.CreateDelegate(typeof(ReadFlag));
                Assert.That(unchecked((ulong)readLow(unchecked((long)low), unchecked((long)high), 7, buffer)), Is.EqualTo(expectedLow), program);
                Assert.That(unchecked((ulong)readHigh(unchecked((long)low), unchecked((long)high), 7, buffer)), Is.EqualTo(expectedHigh), program);
                Assert.That(carry(unchecked((long)low), unchecked((long)high), 7, buffer), Is.False);
                Assert.That(zero(unchecked((long)low), unchecked((long)high), 7, buffer), Is.True);
            }
        }
    }

    private MethodAnalysisContext Context(byte[] bytes, string result)
    {
        var pointer = new PointerTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Read_" + result,
            result is "CF" or "ZF" ? app.SystemTypes.SystemBooleanType : app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, pointer]);
        var program = new List<Instruction> { new(0, OpCode.Move, Reg("rax"), Reg("rcx")) };
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        while (decoder.IP < (ulong)bytes.Length) program.AddRange(new X86InstructionSet().GetIsilFromInstruction(decoder.Decode()));
        program.Add(new Instruction(program.Count, OpCode.Return, result == "constant" ? new Immediate(7) : Reg(result)));
        for (var index = 0; index < program.Count; index++) program[index].Index = index;
        context.ControlFlowGraph = new ISILControlFlowGraph(program);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        context.ParameterOperands = [Reg("rcx"), Reg("rdx"), Reg("r8"), Reg("r9")];
        SsaForm.Build(context); LocalVariables.CreateAll(context); LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        return context;
    }

    private Type[] Compile(byte[] bytes, string[]? results = null)
    {
        var (assembly, type) = NewAssembly();
        foreach (var result in results ?? ["rax", "rdx"])
        {
            var context = Context(bytes, result);
            IlGenerator.GenerateIl(context, Method(type, result));
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        Assert.That(assembly.ManifestModule!.AssemblyReferences.Select(reference => reference.Name!.ToString()),
            Does.Not.Contain("Cpp2IL.Runtime").And.Not.Contain("netstandard"), "The copied helper must use the game's own corlib");
        using var binary = new MemoryStream(); assembly.WriteManifest(binary); var raw = binary.ToArray();
        var direct = System.Reflection.Assembly.Load(raw).GetType("Tests.Division")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Division.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Division.dll", new MemoryStream(raw));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("DivisionSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(root, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var recompiled = new MemoryStream(); var emit = compilation.Emit(recompiled);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        return [direct, System.Reflection.Assembly.Load(recompiled.ToArray()).GetType("Tests.Division")!];
    }

    private static (AssemblyDefinition Assembly, TypeDefinition Type) NewAssembly()
    {
        var assembly = new AssemblyDefinition("Division" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Division.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Division", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        return (assembly, type);
    }

    private static MethodDefinition Method(TypeDefinition type, string result)
    {
        var factory = type.DeclaringModule!.CorLibTypeFactory;
        var method = new MethodDefinition("Read_" + result, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(result is "CF" or "ZF" ? factory.Boolean : factory.Int64,
                [factory.Int64, factory.Int64, factory.Int64, factory.Byte.MakePointerType()]));
        type.Methods.Add(method);
        return method;
    }

    private static (ulong Quotient, ulong Remainder, Type? Fault) Oracle(ulong low, ulong high, ulong divisor, int width, bool signed)
    {
        ulong mask = Mask(width); low &= mask; high &= mask; divisor &= mask;
        if (divisor == 0) return (0, 0, typeof(DivideByZeroException));
        var numerator = ((BigInteger)high << width) | low;
        var denominator = new BigInteger(divisor);
        if (signed)
        {
            if ((high & (1UL << (width - 1))) != 0) numerator -= BigInteger.One << (2 * width);
            if ((divisor & (1UL << (width - 1))) != 0) denominator -= BigInteger.One << width;
        }
        var quotient = BigInteger.DivRem(numerator, denominator, out var remainder);
        var min = signed ? -(BigInteger.One << (width - 1)) : BigInteger.Zero;
        var max = signed ? (BigInteger.One << (width - 1)) - 1 : mask;
        return quotient < min || quotient > max ? (0, 0, typeof(OverflowException))
            : ((ulong)(quotient & mask), (ulong)(remainder & mask), null);
    }

    private static IEnumerable<(ulong Low, ulong High, ulong Divisor)> Samples(int width)
    {
        var values = new ulong[] { 0, 1, 2, 3, 127, 128, 255, 256, 257, 32767, 32768, 65535, 65536,
            int.MaxValue, 0x80000000, uint.MaxValue, 1UL << 63, long.MaxValue, ulong.MaxValue, Mask(width), 1UL << (width - 1), 0xABCD123487654321 };
        foreach (var low in values)
        foreach (var high in values)
        foreach (var divisor in values) yield return (low, high, divisor);
        var random = new Random(77031);
        for (var trial = 0; trial < 256; trial++)
        {
            var low = unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue));
            var divisor = unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue)) | 1;
            var high = (unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue)) & Mask(width)) % (divisor & Mask(width));
            yield return (low, high, divisor);
            yield return (low, (ulong.MaxValue - high) & Mask(width), divisor);
        }
    }

    private static byte[] MachineInstruction(int width, bool signed, string source)
    {
        var prefix = new List<byte>();
        if (width == 16) prefix.Add(0x66);
        bool extended = source is "r8" or "memory";
        if (width == 64 || extended) prefix.Add((byte)((width == 64 ? 0x48 : 0x40) | (extended ? 1 : 0)));
        prefix.Add(width == 8 ? (byte)0xf6 : (byte)0xf7);
        int register = source switch { "rax" => 0, "rdx" => 2, "ah" => 4, "dh" => 6, "memory" => 1, _ => 0 };
        prefix.Add((byte)((source == "memory" ? 0x40 : 0xc0) | ((signed ? 7 : 6) << 3) | register));
        if (source == "memory") prefix.Add(16);
        return prefix.ToArray();
    }
    private static ulong Mask(int width) => width == 64 ? ulong.MaxValue : (1UL << width) - 1;
    private static Register Reg(string name) => new(null, name);
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static Iced.Intel.Instruction Decode(byte[] bytes) => Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes)).Decode();
    private static void RequireNativeHost()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host");
    }
    private delegate long ReadDivide(long low, long high, long divisor, byte* buffer);
    private delegate bool ReadFlag(long low, long high, long divisor, byte* buffer);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeDivide(long low, long high, long divisor, byte* buffer);
}
