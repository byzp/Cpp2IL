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
using Instruction = Iced.Intel.Instruction;

namespace Cpp2IL.Core.Tests.Isil;

public class X86JumpTableTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void EveryCaseDefaultDuplicateAndLiveDispatchStateMatchCpuAndUnchangedCSharp(bool readFlag)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("x64 CPU fixture");
        using var fixture = new Fixture(readFlag);
        var native = Decode(fixture.Code, (ulong)fixture.CodeAddress.ToInt64());
        var dispatches = X86JumpTableRecovery.Find(native, fixture.Read);
        Assert.That(dispatches, Has.Count.EqualTo(1));
        Assert.That(dispatches[0].Targets, Has.Length.EqualTo(4));
        Assert.That(dispatches[0].Targets[0], Is.EqualTo(dispatches[0].Targets[2]), "two entries may share a real case");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Dispatch", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type]);
        var isil = new X86InstructionSet().ConvertMethodInstructions(context, native, fixture.Read);
        Assert.That(isil.Any(i => i.OpCode == OpCode.IndirectJump), Is.False);
        context.ControlFlowGraph = new ISILControlFlowGraph(isil);
        context.ControlFlowGraph.RemoveUnreachableBlocks();
        var returnedCases = context.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.Return);
        Assert.That(returnedCases, Is.EqualTo(4), "all three case bodies and the default remain reachable");
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        context.ParameterOperands = [new Register(null, "rcx")];
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var methods = Compile(context);
        var cpu = Marshal.GetDelegateForFunctionPointer<DispatchFunction>(fixture.Address);
        foreach (var value in new long[] { -1, 0, 1, 2, 3, 4, int.MinValue, uint.MaxValue, 0x100000000, 0x100000001, 0x7FFFFFFF00000003 })
            foreach (var method in methods)
                Assert.That(method(value), Is.EqualTo(cpu(value)), $"index {value:X}");
    }

    [TestCase("no-normalization")]
    [TestCase("signed-guard")]
    [TestCase("invalid-target")]
    [TestCase("alternate-entry")]
    [TestCase("writable-table")]
    public void UnprovenDispatchRemainsAnIndirectJump(string mismatch)
    {
        using var fixture = new Fixture(false);
        var native = Decode(fixture.Code, (ulong)fixture.CodeAddress.ToInt64());
        if (mismatch == "no-normalization") native[0] = Instruction.Create(Iced.Intel.Code.Mov_r64_rm64, Iced.Intel.Register.RAX, Iced.Intel.Register.RCX);
        if (mismatch == "signed-guard") native[2] = Instruction.CreateBranch(Iced.Intel.Code.Jg_rel32_64, native[2].NearBranchTarget);
        if (mismatch == "alternate-entry")
        {
            var entry = Instruction.CreateBranch(Iced.Intel.Code.Jmp_rel32_64, native[3].IP); entry.IP = native[0].IP - 5; native.Insert(0, entry);
        }
        bool Read(ulong address, int length, out byte[] bytes)
        {
            if (mismatch == "writable-table") { bytes = []; return false; }
            var ok = fixture.Read(address, length, out bytes);
            if (mismatch == "invalid-target" && ok) BitConverter.GetBytes(35U).CopyTo(bytes, 0); // middle of SUB's encoding
            return ok;
        }
        Assert.That(X86JumpTableRecovery.Find(native, Read), Is.Empty);
    }

    private static List<Instruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result;
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long DispatchFunction(long value);

    private static DispatchFunction[] Compile(MethodAnalysisContext context)
    {
        var assembly = new AssemblyDefinition("Dispatch" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Dispatch.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Dispatch", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Int64])); type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        var direct = System.Reflection.Assembly.Load(bytes).GetType("Tests.Dispatch")!.GetMethod("Run")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Dispatch.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Dispatch.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("DispatchSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var compiled = new MemoryStream(); var emit = compilation.Emit(compiled);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        var recompiled = System.Reflection.Assembly.Load(compiled.ToArray()).GetType("Tests.Dispatch")!.GetMethod("Run")!;
        return [(DispatchFunction)direct.CreateDelegate(typeof(DispatchFunction)), (DispatchFunction)recompiled.CreateDelegate(typeof(DispatchFunction))];
    }

    private sealed class Fixture : IDisposable
    {
        public readonly IntPtr Address;
        public readonly IntPtr CodeAddress;
        public readonly byte[] Code;
        private readonly byte[] table;
        public Fixture(bool flags)
        {
            Address = OperatingSystem.IsWindows() ? VirtualAlloc(IntPtr.Zero, 4096, 0x3000, 4) : mmap(IntPtr.Zero, 4096, 3, 0x22, -1, IntPtr.Zero);
            if (Address == IntPtr.Zero || Address == (IntPtr)(-1)) throw new InvalidOperationException("native mapping failed");
            var prefix = OperatingSystem.IsWindows() ? Array.Empty<byte>() : Convert.FromHexString("4889F9");
            CodeAddress = Address + prefix.Length;
            Code = Convert.FromHexString("89C883F8030F8700000000488D15EEFFFFFF8B8C82400000004803CAFFE1");
            var code = Code.ToList();
            var caseCode = Convert.FromHexString(flags ? "0F9AC00FB6C0C3" : "4889C84829D0C3");
            code.AddRange(caseCode); code.AddRange(caseCode); code.AddRange(caseCode);
            var defaultOffset = code.Count;
            code.AddRange(Convert.FromHexString("48C7C0FFFFFFFFC3"));
            while (code.Count < 64) code.Add(0xCC);
            Code = code.ToArray(); BitConverter.GetBytes(defaultOffset - 11).CopyTo(Code, 7);
            table = new uint[] { 30, 37, 30, 44 }.SelectMany(BitConverter.GetBytes).ToArray();
            Marshal.Copy(prefix.Concat(Code).Concat(table).ToArray(), 0, Address, prefix.Length + Code.Length + table.Length);
            if (!(OperatingSystem.IsWindows() ? VirtualProtect(Address, 4096, 0x20, out _) : mprotect(Address, 4096, 5) == 0)) throw new InvalidOperationException("native protection failed");
        }
        public bool Read(ulong address, int length, out byte[] bytes)
        {
            bytes = [];
            if (address != (ulong)CodeAddress.ToInt64() + 64 || length != table.Length) return false;
            bytes = (byte[])table.Clone(); return true;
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
