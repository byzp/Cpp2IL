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

    [TestCase("rbp")]
    [TestCase("rbx")]
    [TestCase("r12")]
    [TestCase("rsi")]
    [TestCase("rdi")]
    public void ACallPreservesSavedFrameAddressesAndTheAllocatedStack(string register)
    {
        RequireNativeHost();
        var (push, alias, store, load, restore, pop, clobber) = register switch
        {
            "rbp" => ("55", "4889e5", "48894d10", "488b4510", "4889ec", "5d", "48bd"),
            "rbx" => ("53", "4889e3", "48894b10", "488b4310", "4889dc", "5b", "48bb"),
            "rsi" => ("56", "4889e6", "48894e10", "488b4610", "4889f4", "5e", "48be"),
            "rdi" => ("57", "4889e7", "48894f10", "488b4710", "4889fc", "5f", "48bf"),
            _ => ("4154", "4989e4", "49894c2410", "498b442410", "4c89e4", "415c", "49bc"),
        };
        var bytes = Convert.FromHexString(push + alias + "4883ec20" + store + "e800000000" + load + "4801d0" + restore + pop + "c3");
        var call = Convert.FromHexString(push + alias + "4883ec20" + store).Length;
        BitConverter.GetBytes(64 - call - 5).CopyTo(bytes, call + 1);
        var targetBytes = Convert.FromHexString(push + clobber + "8877665544332211" + pop + "c3");
        using var cpu = new NativeCode(bytes.Concat(Enumerable.Repeat((byte)0x90, 64 - bytes.Length)).Concat(targetBytes).ToArray());
        var original = Marshal.GetDelegateForFunctionPointer<Binary>(cpu.Address);
        Assert.That(original(11, 31), Is.EqualTo(42), "the native callee saves and restores the caller's frame register");
        var address = (ulong)cpu.BodyAddress.ToInt64();
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, []);
        Lift(target, Decode(targetBytes, address + 64));
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
        app.MethodsByAddress[address + 64] = [target];
        try { Lift(caller, Decode(bytes, address)); }
        finally { app.MethodsByAddress.Remove(address + 64); }
        Assert.That(caller.AnalysisWarnings, Is.Empty);
        var methods = Compile(caller, false, target);
        foreach (var x in new[] { 0L, -1, 17, long.MinValue, long.MaxValue })
        foreach (var y in new[] { 0L, -1, -31, long.MinValue, long.MaxValue })
        foreach (var method in methods)
            Assert.That(method.Invoke(null, [x, y]), Is.EqualTo(original(x, y)));
    }

    [TestCase(Iced.Intel.Register.RAX)]
    [TestCase(Iced.Intel.Register.RCX)]
    [TestCase(Iced.Intel.Register.R10)]
    [TestCase(Iced.Intel.Register.R11)]
    public void ACallEndsAVolatileFrameAlias(Iced.Intel.Register register)
    {
        var alias = NativeInstruction.Create(Iced.Intel.Code.Mov_r64_rm64, register, Iced.Intel.Register.RSP); alias.IP = 0x1000;
        var call = NativeInstruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x2000); call.IP = 0x1003;
        var read = NativeInstruction.Create(Iced.Intel.Code.Mov_r64_rm64, Iced.Intel.Register.RAX, new Iced.Intel.MemoryOperand(register)); read.IP = 0x1008;
        var ret = NativeInstruction.Create(Iced.Intel.Code.Retnq); ret.IP = 0x100b;
        var native = new List<NativeInstruction> { alias, call, read, ret };
        var normalized = X86StackFrameRecovery.Normalize(native, [], []);
        Assert.That(normalized.Native[2].MemoryBase, Is.EqualTo(register));
    }

    [TestCase(Iced.Intel.Register.RSI)]
    [TestCase(Iced.Intel.Register.RDI)]
    public void SysVCallsDoNotPreserveWindowsOnlySavedRegisters(Iced.Intel.Register register)
    {
        var alias = NativeInstruction.Create(Iced.Intel.Code.Mov_r64_rm64, register, Iced.Intel.Register.RSP); alias.IP = 0x1000;
        var call = NativeInstruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x2000); call.IP = 0x1003;
        var read = NativeInstruction.Create(Iced.Intel.Code.Mov_r64_rm64, Iced.Intel.Register.RAX, new Iced.Intel.MemoryOperand(register)); read.IP = 0x1008;
        var ret = NativeInstruction.Create(Iced.Intel.Code.Retnq); ret.IP = 0x100b;
        var native = new List<NativeInstruction> { alias, call, read, ret };
        Assert.That(X86StackFrameRecovery.Normalize(native, [], [], windowsAbi: false).Native[2].MemoryBase, Is.EqualTo(register));
        Assert.That(X86StackFrameRecovery.Normalize(native, [], [], windowsAbi: true).Native[2].MemoryBase, Is.EqualTo(Iced.Intel.Register.RSP));
    }

    private static void Lift(MethodAnalysisContext context, List<NativeInstruction> native)
    {
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, native));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        CallResultRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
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
    private static System.Reflection.MethodInfo[] Compile(MethodAnalysisContext context, bool flag, MethodAnalysisContext? target = null)
    {
        var assembly = new AssemblyDefinition("Frame" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Frame.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Frame", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        if (target != null)
        {
            var definition = new MethodDefinition("Target", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            type.Methods.Add(definition); target.PutExtraData("AsmResolverMethod", definition);
            IlGenerator.GenerateIl(target, definition); Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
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
