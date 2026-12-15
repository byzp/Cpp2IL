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
using NativeInstruction = Iced.Intel.Instruction;

namespace Cpp2IL.Core.Tests.Isil;

public class X86StackFrameTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("original", false)]
    [TestCase("copy", false)]
    [TestCase("self-load", false)]
    [TestCase("direct-lea", false)]
    [TestCase("dead-data", false)]
    [TestCase("original", true)]
    [TestCase("copy", true)]
    [TestCase("direct-lea", true)]
    public void ParameterCopiesLocalStorageStackRestorationAndFlagsMatchCpuAndUnchangedCSharp(string kind, bool flag)
    {
        RequireNativeHost();
        var prefix = kind == "copy" ? "488BC44C8BD849894B08488BC2" : kind == "self-load" ? "488BC448894808488B4008" : "488BC448894808";
        var local = kind == "self-load" ? "4C8BDC498953084D8B5B084903C3" : "4889542408488B4424084803442430";
        var restore = kind == "direct-lea" ? "488D642420" : "4C8D5C2420498BE3";
        var bytes = Convert.FromHexString(prefix + "534883EC20" + local + (flag ? "483BCA" : "") + restore + "5B" + (flag ? "0F92C00FB6C0" : "") + "C3" + (kind == "dead-data" ? "C9" : ""));
        using var cpu = new NativeCode(bytes);
        var native = Decode(bytes, (ulong)cpu.BodyAddress.ToInt64());
        var normalized = X86StackFrameRecovery.Normalize(native, [], []);
        Assert.That(normalized.StackAssignments.Values, Does.Contain(0x20L));
        Assert.That(normalized.Native[1].MemoryBase, Is.EqualTo(kind == "copy" ? Iced.Intel.Register.None : Iced.Intel.Register.RSP));
        Assert.That(normalized.Native.Select(i => i.IP), Is.EqualTo(native.Select(i => i.IP)));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            flag ? app.SystemTypes.SystemBooleanType : app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type])
        {
            ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(
                new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Native", flag ? app.SystemTypes.SystemBooleanType : app.SystemTypes.SystemInt64Type,
                    System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, []), native)),
            ParameterOperands = [new Register(null, "rcx"), new Register(null, "rdx")],
        };
        StackAnalyzer.Analyze(context);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph!);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var methods = Compile(context, flag);
        var original = Marshal.GetDelegateForFunctionPointer<Binary>(cpu.Address);
        var values = new long[] { 0, 1, -1, 123, -456, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue };
        foreach (var x in values)
        foreach (var y in values)
        {
            var expected = original(x, y);
            Assert.That(expected, Is.EqualTo(flag ? (ulong)x < (ulong)y ? 1L : 0L : unchecked(x + y)), "native fixture behavior");
            foreach (var method in methods)
                Assert.That(method.Invoke(null, [x, y]), Is.EqualTo(flag ? (object)(expected != 0) : expected), $"{kind} x={x:X} y={y:X}");
        }
    }

    [TestCase("clobber")]
    [TestCase("conditional-clobber")]
    [TestCase("alternate-entry")]
    [TestCase("indirect-entry")]
    [TestCase("table-entry")]
    [TestCase("alignment")]
    public void UnprovenStackAssignmentsPreserveTheOriginalNativeSequence(string mismatch)
    {
        var native = Decode(Convert.FromHexString("4883EC204C8D5C2420498BE34883C420C3"), 0x1000);
        var restore = native[2];
        if (mismatch == "clobber") native.Insert(2, NativeInstruction.Create(Iced.Intel.Code.Mov_r64_rm64, Iced.Intel.Register.R11, Iced.Intel.Register.RDX));
        if (mismatch == "conditional-clobber") native.Insert(2, NativeInstruction.Create(Iced.Intel.Code.Cmovne_r64_rm64, Iced.Intel.Register.R11, Iced.Intel.Register.RDX));
        if (mismatch == "alternate-entry") native.Insert(0, NativeInstruction.CreateBranch(Iced.Intel.Code.Je_rel32_64, restore.IP));
        if (mismatch == "indirect-entry") native.Insert(native.Count - 1, NativeInstruction.Create(Iced.Intel.Code.Jmp_rm64, Iced.Intel.Register.RAX));
        if (mismatch == "alignment") native.Insert(0, NativeInstruction.Create(Iced.Intel.Code.And_rm64_imm8, Iced.Intel.Register.RSP, -16));
        var normalized = X86StackFrameRecovery.Normalize(native, mismatch == "table-entry" ? [restore.IP] : [], []);
        Assert.That(normalized.StackAssignments, Is.Empty);
        Assert.That(normalized.Native, Is.EqualTo(native));
    }

    [Test]
    public void AnImplicitAccumulatorWriteEndsTheAliasLifetime()
    {
        var native = Decode(Convert.FromHexString("488BC44889480848F7E148895008C3"), 0x1000);
        var normalized = X86StackFrameRecovery.Normalize(native, [], []);
        Assert.That(normalized.Native[1].MemoryBase, Is.EqualTo(Iced.Intel.Register.RSP));
        Assert.That(normalized.Native[3].MemoryBase, Is.EqualTo(Iced.Intel.Register.RAX), "MUL replaces RAX even though its explicit operand is RCX");
    }

    [Test]
    public void ASegmentBaseCannotBeMistakenForOrdinaryStackStorage()
    {
        var native = Decode(Convert.FromHexString("488BC46548894808C3"), 0x1000);
        var normalized = X86StackFrameRecovery.Normalize(native, [], []);
        Assert.That(normalized.Native, Is.EqualTo(native));
        Assert.That(normalized.Native[1].SegmentPrefix, Is.EqualTo(Iced.Intel.Register.GS));
        Assert.That(normalized.Native[1].MemoryBase, Is.EqualTo(Iced.Intel.Register.RAX));
    }

    private static void RequireNativeHost()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 Linux or Windows CPU");
    }
    private static List<NativeInstruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<NativeInstruction>(); while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode()); return result;
    }
    private static System.Reflection.MethodInfo[] Compile(MethodAnalysisContext context, bool flag)
    {
        var assembly = new AssemblyDefinition("Frame" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Frame.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Frame", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(flag ? module.CorLibTypeFactory.Boolean : module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64])); type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        var direct = System.Reflection.Assembly.Load(bytes).GetType("Tests.Frame")!.GetMethod("Run")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Frame.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Frame.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("FrameSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        return [direct, System.Reflection.Assembly.Load(output.ToArray()).GetType("Tests.Frame")!.GetMethod("Run")!];
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Binary(long x, long y);
    private sealed class NativeCode : IDisposable
    {
        public IntPtr Address { get; }
        public IntPtr BodyAddress => Address + 32;
        public NativeCode(byte[] body)
        {
            Address = OperatingSystem.IsWindows() ? VirtualAlloc(IntPtr.Zero, 4096, 0x3000, 4) : mmap(IntPtr.Zero, 4096, 3, 0x22, -1, IntPtr.Zero);
            if (Address == IntPtr.Zero || Address == (IntPtr)(-1)) throw new InvalidOperationException("native mapping failed");
            var prefix = Convert.FromHexString(OperatingSystem.IsWindows() ? "4883EC28" : "4883EC284889F94889F2").ToList();
            prefix.Add(0xE8); prefix.AddRange(BitConverter.GetBytes(32 - (prefix.Count + 4))); prefix.AddRange(Convert.FromHexString("4883C428C3"));
            while (prefix.Count < 32) prefix.Add(0xCC);
            var bytes = prefix.Concat(body).ToArray(); Marshal.Copy(bytes, 0, Address, bytes.Length);
            if (!(OperatingSystem.IsWindows() ? VirtualProtect(Address, 4096, 0x20, out _) : mprotect(Address, 4096, 5) == 0)) throw new InvalidOperationException("native protection failed");
        }
        public void Dispose() { if (OperatingSystem.IsWindows()) VirtualFree(Address, 0, 0x8000); else munmap(Address, 4096); }
        [DllImport("libc")] private static extern IntPtr mmap(IntPtr address, nuint size, int protection, int flags, int fd, IntPtr offset);
        [DllImport("libc")] private static extern int mprotect(IntPtr address, nuint size, int protection);
        [DllImport("libc")] private static extern int munmap(IntPtr address, nuint size);
        [DllImport("kernel32.dll")] private static extern IntPtr VirtualAlloc(IntPtr address, uint size, uint allocation, uint protection);
        [DllImport("kernel32.dll")] private static extern bool VirtualProtect(IntPtr address, uint size, uint protection, out uint previous);
        [DllImport("kernel32.dll")] private static extern bool VirtualFree(IntPtr address, uint size, uint operation);
    }
}
