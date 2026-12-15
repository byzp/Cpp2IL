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

public class X86WideMultiplyTests
{
    private ApplicationAnalysisContext _app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(_app);
    }

    [TestCase(8, true)]
    [TestCase(16, true)]
    [TestCase(32, true)]
    [TestCase(64, true)]
    [TestCase(8, false)]
    [TestCase(16, false)]
    [TestCase(32, false)]
    [TestCase(64, false)]
    [TestCase(64, true, "rax")]
    [TestCase(64, true, "rdx")]
    [TestCase(32, false, "rdx")]
    [TestCase(16, true, "rax")]
    public void RecoveredMultiplyMatchesOriginalMachineInstruction(int width, bool signed, string sourceRegister = "rsi")
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64
            || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("The original instruction comparison requires an x64 Linux or Windows host.");

        var opcode = width == 8 ? (byte)0xf6 : (byte)0xf7;
        var registerEncoding = sourceRegister switch { "rax" => 0, "rdx" => 2, _ => 6 };
        var operand = (byte)(0xc0 | ((signed ? 5 : 4) << 3) | registerEncoding);
        var bytes = width switch
        {
            8 => new byte[] { 0x40, opcode, operand },
            16 => new byte[] { 0x66, opcode, operand },
            32 => new byte[] { opcode, operand },
            _ => new byte[] { 0x48, opcode, operand },
        };
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        decoder.Decode(out var nativeInstruction);
        var owner = new InjectedTypeAnalysisContext(_app.AssembliesByName["mscorlib"], "Tests", "WideMultiply",
            _app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var assembly = new AssemblyDefinition("WideMultiplyTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "WideMultiply", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);

        foreach (var result in new[] { "rax", "rdx", "CF", "OF" })
        {
            var flags = result is "CF" or "OF";
            var name = "Read_" + result;
            var context = new InjectedMethodAnalysisContext(owner, name,
                flags ? _app.SystemTypes.SystemBooleanType : _app.SystemTypes.SystemInt64Type,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
                [_app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type]);
            var instructions = new List<Instruction>
            {
                new(0, OpCode.Move, Reg("rax"), Reg("rcx")),
                new(1, OpCode.Move, Reg("rsi"), Reg("rdx")),
                new(2, OpCode.Move, Reg("rdx"), Reg("r8")),
            };
            instructions.AddRange(new X86InstructionSet().GetIsilFromInstruction(nativeInstruction));
            instructions.Add(new Instruction(instructions.Count, OpCode.Return, Reg(result)));
            for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
            context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
            context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            context.ParameterOperands = [Reg("rcx"), Reg("rdx"), Reg("r8"), Reg("r9")];
            SsaForm.Build(context);
            LocalVariables.CreateAll(context);
            LocalVariables.ResolveTypesAndFields(context);
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(flags ? module.CorLibTypeFactory.Boolean : module.CorLibTypeFactory.Int64,
                    [module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64]));
            type.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
        }
        using var managed = new MemoryStream();
        assembly.WriteManifest(managed);
        var managedBytes = managed.ToArray();
        var loaded = System.Reflection.Assembly.Load(managedBytes).GetType("Tests.WideMultiply")!;
        var low = (Func<long, long, long, long>)loaded.GetMethod("Read_rax")!.CreateDelegate(typeof(Func<long, long, long, long>));
        var high = (Func<long, long, long, long>)loaded.GetMethod("Read_rdx")!.CreateDelegate(typeof(Func<long, long, long, long>));
        var carry = (Func<long, long, long, bool>)loaded.GetMethod("Read_CF")!.CreateDelegate(typeof(Func<long, long, long, bool>));
        var overflow = (Func<long, long, long, bool>)loaded.GetMethod("Read_OF")!.CreateDelegate(typeof(Func<long, long, long, bool>));

        // Check the C# stage as well: decompile the generated CIL, compile that
        // source with Roslyn, and compare its executable methods to the same CPU.
        var runtimeRoot = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtimeRoot);
        using var pe = new PEFile("Test.dll", new MemoryStream(managedBytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var syntax = CSharpSyntaxTree.ParseText(source);
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(p => MetadataReference.CreateFromFile(Path.Combine(runtimeRoot, p)));
        var compilation = CSharpCompilation.Create("WideMultiplySource" + Guid.NewGuid().ToString("N"), [syntax], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var recompiled = new MemoryStream();
        var emit = compilation.Emit(recompiled);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics));
        var sourceType = System.Reflection.Assembly.Load(recompiled.ToArray()).GetType("Tests.WideMultiply")!;
        var sourceLow = (Func<long, long, long, long>)sourceType.GetMethod("Read_rax")!.CreateDelegate(typeof(Func<long, long, long, long>));
        var sourceHigh = (Func<long, long, long, long>)sourceType.GetMethod("Read_rdx")!.CreateDelegate(typeof(Func<long, long, long, long>));
        var sourceCarry = (Func<long, long, long, bool>)sourceType.GetMethod("Read_CF")!.CreateDelegate(typeof(Func<long, long, long, bool>));
        var sourceOverflow = (Func<long, long, long, bool>)sourceType.GetMethod("Read_OF")!.CreateDelegate(typeof(Func<long, long, long, bool>));

        var prefix = OperatingSystem.IsWindows()
            // Save RSI; left=RCX, right=RDX, original high=R8, output=R9.
            ? new byte[] { 0x56, 0x48, 0x89, 0xc8, 0x48, 0x89, 0xd6, 0x4c, 0x89, 0xc2 }
            // left=RDI, right=RSI, original high=RDX, output=RCX -> R9.
            : new byte[] { 0x49, 0x89, 0xc9, 0x48, 0x89, 0xf8 };
        var suffix = new byte[] {
            0x49, 0x89, 0x01,             // mov [r9], rax
            0x49, 0x89, 0x51, 0x08,       // mov [r9+8], rdx
            0x41, 0x0f, 0x92, 0x41, 0x10, // setc [r9+16]
            0x41, 0x0f, 0x90, 0x41, 0x11, // seto [r9+17]
        };
        var code = prefix.Concat(bytes).Concat(suffix)
            .Concat(OperatingSystem.IsWindows() ? new byte[] { 0x5e, 0xc3 } : new byte[] { 0xc3 }).ToArray();
        using var native = new NativeMultiply(code);
        var values = new long[] { 0, 1, -1, 2, -2, 127, 128, 255, 256, 32767, 32768, 65535,
            int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x2aaaaaaaaaaaaaabL };
        var random = new Random(12345);
        var samples = values.SelectMany(a => values.Select(b => (a, b)))
            .Concat(Enumerable.Range(0, 128).Select(_ => (random.NextInt64(long.MinValue, long.MaxValue), random.NextInt64(long.MinValue, long.MaxValue))));
        const long oldHigh = unchecked((long)0xFEDCBA9876543210UL);
        foreach (var (a, b) in samples)
        {
            var expected = native.Run(a, b, oldHigh);
            var description = $"{(signed ? "imul" : "mul")} {width} bits, a={a:X16}, b={b:X16}";
            Assert.That(low(a, b, oldHigh), Is.EqualTo(expected.Low), description + ": low product");
            Assert.That(high(a, b, oldHigh), Is.EqualTo(expected.High), description + ": high product");
            Assert.That(carry(a, b, oldHigh), Is.EqualTo(expected.Carry), description + ": carry flag");
            Assert.That(overflow(a, b, oldHigh), Is.EqualTo(expected.Overflow), description + ": overflow flag");
            Assert.That(sourceLow(a, b, oldHigh), Is.EqualTo(expected.Low), description + ": C# low product");
            Assert.That(sourceHigh(a, b, oldHigh), Is.EqualTo(expected.High), description + ": C# high product");
            Assert.That(sourceCarry(a, b, oldHigh), Is.EqualTo(expected.Carry), description + ": C# carry flag");
            Assert.That(sourceOverflow(a, b, oldHigh), Is.EqualTo(expected.Overflow), description + ": C# overflow flag");
        }
    }

    private static Register Reg(string name) => new(null, name);

    private sealed class NativeMultiply : IDisposable
    {
        private readonly IntPtr _code;
        private readonly IntPtr _result = Marshal.AllocHGlobal(24);
        private readonly Multiply _multiply;
        private static readonly UIntPtr PageSize = (UIntPtr)4096;

        [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
        private delegate void Multiply(long a, long b, long oldHigh, IntPtr result);

        public NativeMultiply(byte[] code)
        {
            _code = OperatingSystem.IsWindows() ? VirtualAlloc(IntPtr.Zero, PageSize, 0x3000, 0x04)
                : mmap(IntPtr.Zero, PageSize, 3, 0x22, -1, IntPtr.Zero);
            if (_code == IntPtr.Zero || _code == (IntPtr)(-1)) throw new InvalidOperationException("Cannot allocate native instruction test memory");
            Marshal.Copy(code, 0, _code, code.Length);
            var executable = OperatingSystem.IsWindows() ? VirtualProtect(_code, PageSize, 0x20, out _) : mprotect(_code, PageSize, 5) == 0;
            if (!executable) throw new InvalidOperationException("Cannot execute original multiplication instruction");
            _multiply = Marshal.GetDelegateForFunctionPointer<Multiply>(_code);
        }
        public (long Low, long High, bool Carry, bool Overflow) Run(long a, long b, long oldHigh)
        {
            _multiply(a, b, oldHigh, _result);
            return (Marshal.ReadInt64(_result), Marshal.ReadInt64(_result, 8), Marshal.ReadByte(_result, 16) != 0, Marshal.ReadByte(_result, 17) != 0);
        }
        public void Dispose()
        {
            Marshal.FreeHGlobal(_result);
            if (OperatingSystem.IsWindows()) VirtualFree(_code, UIntPtr.Zero, 0x8000);
            else munmap(_code, PageSize);
        }
        [DllImport("libc")] private static extern IntPtr mmap(IntPtr address, UIntPtr length, int protection, int flags, int descriptor, IntPtr offset);
        [DllImport("libc")] private static extern int mprotect(IntPtr address, UIntPtr length, int protection);
        [DllImport("libc")] private static extern int munmap(IntPtr address, UIntPtr length);
        [DllImport("kernel32.dll")] private static extern IntPtr VirtualAlloc(IntPtr address, UIntPtr length, uint allocation, uint protection);
        [DllImport("kernel32.dll")] private static extern bool VirtualProtect(IntPtr address, UIntPtr length, uint protection, out uint oldProtection);
        [DllImport("kernel32.dll")] private static extern bool VirtualFree(IntPtr address, UIntPtr length, uint freeType);
    }
}
