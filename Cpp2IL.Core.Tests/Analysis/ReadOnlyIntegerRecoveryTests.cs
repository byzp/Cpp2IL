using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class ReadOnlyIntegerRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(8, false, false, "48 0f b6 01 c3")]
    [TestCase(8, true, false, "48 0f be 01 c3")]
    [TestCase(8, true, true, "0f be 01 c3")]
    [TestCase(16, false, false, "48 0f b7 01 c3")]
    [TestCase(16, true, false, "48 0f bf 01 c3")]
    [TestCase(16, true, true, "0f bf 01 c3")]
    [TestCase(32, false, true, "8b 01 c3")]
    [TestCase(32, true, false, "48 63 01 c3")]
    [TestCase(64, false, false, "48 8b 01 c3")]
    public void ImmutableReadsKeepNativeWidthAndSignInCilAndUnchangedCSharp(int width, bool signed, bool clearUpper32, string program)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var (image, imageBase) = PeImageMemoryTests.Image(false);
        var (context, move) = Method(new MemoryOperand(addend: (long)(imageBase + 0x2000))
            { WidthBits = width, SignExtend = signed, ClearUpper32 = clearUpper32 });
        ReadOnlyIntegerRecovery.Run(context, image);
        Assert.That(move.Operands[1], Is.TypeOf<Immediate>());
        var outputs = Compile(context);
        var bytes = Enumerable.Repeat((byte)0xa5, 8).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program.Replace(" ", "")));
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        fixed (byte* pointer = bytes)
            foreach (var output in outputs)
                Assert.That(output(), Is.EqualTo(native(pointer, 0, 0)));
    }

    [TestCase("writable")]
    [TestCase("unknown width")]
    [TestCase("floating point")]
    [TestCase("indexed")]
    [TestCase("relative")]
    [TestCase("pointer type")]
    [TestCase("reference type")]
    public void UnprovenImageReadsRemainAtTheirOriginalPosition(string kind)
    {
        var (image, imageBase) = PeImageMemoryTests.Image(false);
        var memory = new MemoryOperand(addend: (long)(imageBase + (kind == "writable" ? 0x1000UL : 0x2000UL)))
            { WidthBits = kind == "unknown width" ? 0 : 64, IsFloatingPoint = kind == "floating point" };
        if (kind == "indexed") memory.Index = new LocalVariable("index", new Register(null, "index"), app.SystemTypes.SystemInt64Type);
        if (kind == "relative") memory.Base = new LocalVariable("pointer", new Register(null, "pointer"), app.SystemTypes.SystemIntPtrType);
        var (context, move) = Method(memory);
        if (kind == "pointer type") ((LocalVariable)move.Operands[0]).Type = app.SystemTypes.SystemIntPtrType;
        if (kind == "reference type") ((LocalVariable)move.Operands[0]).Type = app.SystemTypes.SystemObjectType;
        var before = context.ControlFlowGraph!.Instructions.ToArray();
        ReadOnlyIntegerRecovery.Run(context, image);
        Assert.That(context.ControlFlowGraph.Instructions, Is.EqualTo(before));
        Assert.That(move.Operands[1], Is.EqualTo(memory));
    }

    [Test]
    public void ImmutableIntegersDoNotBecomeTypeTokensJustBecauseTheirLowBitsLookLikeMetadata()
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var raw = original.GetRawBinaryContent().ToArray();
        BitConverter.GetBytes(0x20000001UL).CopyTo(raw, 0x220);
        using var stream = new MemoryStream(raw.Length); stream.Write(raw); stream.Position = 0;
        var image = new LibCpp2IL.PE.PE(stream);
        var (context, move) = Method(new MemoryOperand(addend: (long)(imageBase + 0x2000)) { WidthBits = 64 });
        ReadOnlyIntegerRecovery.Run(context, image);
        MetadataResolver.ResolveAll(context);
        Assert.That(((Immediate)move.Operands[1]).Value, Is.EqualTo(0x20000001));
        foreach (var output in Compile(context)) Assert.That(output(), Is.EqualTo(0x20000001));
    }

    private (MethodAnalysisContext Context, Instruction Move) Method(MemoryOperand memory)
    {
        var type = app.SystemTypes.SystemObjectType;
        var value = new LocalVariable("value", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var move = new Instruction(0, OpCode.Move, value, memory);
        var context = new InjectedMethodAnalysisContext(type, "Read", app.SystemTypes.SystemInt64Type, System.Reflection.MethodAttributes.Static, [])
        { Locals = [value], ControlFlowGraph = new ISILControlFlowGraph([move, new Instruction(1, OpCode.Return, value)]) };
        return (context, move);
    }

    private static Func<long>[] Compile(MethodAnalysisContext context)
    {
        var assembly = new AssemblyDefinition("ImageInteger" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ImageInteger.dll"); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "ImageInteger", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.Abstract | IlAttributes.TypeAttributes.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Read", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var managed = new MemoryStream(); assembly.WriteManifest(managed);
        var binary = managed.ToArray();
        var direct = (Func<long>)System.Reflection.Assembly.Load(binary).GetType(type.FullName)!.GetMethod("Read")!.CreateDelegate(typeof(Func<long>));
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ImageInteger.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("ImageInteger.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ImageIntegerSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(root, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + Environment.NewLine + source);
        var recompiled = (Func<long>)System.Reflection.Assembly.Load(output.ToArray()).GetType(type.FullName)!.GetMethod("Read")!.CreateDelegate(typeof(Func<long>));
        return [direct, recompiled];
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeRead(byte* pointer, long unused, long other);
}
