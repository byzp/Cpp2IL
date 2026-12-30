using System;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Threading;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using LibCpp2IL;
using LibCpp2IL.PE;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeMemoryFillTests
{
    [Test]
    public void AllFillBranchesPreserveEveryNativeByteThroughIlAndUnmodifiedCSharp()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var (pe, entry, raw, imageBase) = Image();
        Assert.That(NativeMemoryFillProof.TryProve(pe, entry), Is.True);
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var originalBinary = app.Binary;
        var byteFields = app.SystemTypes.SystemByteType.Fields.Select(field => (Field: field, Previous: field.OverrideFieldType)).ToArray();
        foreach (var field in byteFields) field.Field.OverrideFieldType = field.Field.FieldType;
        try
        {
            typeof(LibCpp2IlContext).GetProperty(nameof(LibCpp2IlContext.Binary))!.SetValue(app.LibCpp2IlContext, pe);
            var images = Compile(app, entry);
            var virtualImage = new byte[0x3000];
            raw.AsSpan(0, 0x200).CopyTo(virtualImage);
            raw.AsSpan(0x200, 0x20).CopyTo(virtualImage.AsSpan(0x1000));
            raw.AsSpan(0x400, 0x1000).CopyTo(virtualImage.AsSpan(0x2000));
            var adapter = OperatingSystem.IsWindows() ? Array.Empty<byte>() : Hex("4989d04889f94889f2");
            adapter.CopyTo(virtualImage, 0x2420); virtualImage[0x2420 + adapter.Length] = 0xe9;
            BitConverter.GetBytes(checked((int)(entry - imageBase) - (0x2420 + adapter.Length + 5))).CopyTo(virtualImage, 0x2421 + adapter.Length);
            using var cpu = new X86PointerMemoryTests.NativeProgram(virtualImage, writableDataSize: 0x3000);
            if (OperatingSystem.IsWindows()) Assert.That(VirtualProtect(cpu.Address + 0x2000, 0x1000, 0x20, out _), Is.True);
            else Assert.That(mprotect(cpu.Address + 0x2000, 0x1000, 5), Is.Zero);
            var native = Marshal.GetDelegateForFunctionPointer<NativeFill>(cpu.CodeAddress + 0x2420);
            foreach (var image in images)
            {
                var run = (Fill)System.Reflection.Assembly.Load(image).GetType("Tests.Fills")!.GetMethod("Run")!.CreateDelegate(typeof(Fill));
                foreach (var mode in new[] { 0, 1, 2 })
                {
                    Marshal.WriteByte(cpu.CodeAddress + 0x1000, (byte)(mode == 2 ? 2 : 0));
                    Marshal.WriteInt64(cpu.CodeAddress + 0x1008, mode == 0 ? 10000 : 0);
                    foreach (var count in Enumerable.Range(0, 17).Concat(new[] { 17, 31, 32, 63, 64, 127, 128, 129, 255, 256, 511, 512, 4096 }))
                    foreach (var alignment in new[] { 0, 1, 15 })
                    foreach (var value in new long[] { 0, -1, 0x80, 0x123456789abcdef })
                    {
                        var before = Enumerable.Range(0, 8192).Select(index => (byte)(index * 37 + 11)).ToArray();
                        var output = (byte[])before.Clone(); var expected = (byte[])before.Clone();
                        var memory = Marshal.AllocHGlobal(before.Length);
                        try
                        {
                            Marshal.Copy(before, 0, memory, before.Length);
                            var origin = memory + 32; var offset = (int)((16 - (origin.ToInt64() & 15)) & 15) + alignment;
                            Assert.That(native(origin + offset, value, (ulong)count), Is.EqualTo(unchecked((ulong)(origin + offset).ToInt64())));
                            Marshal.Copy(memory, expected, 0, expected.Length);
                            run(ref output[32 + offset], value, (ulong)count);
                            Assert.That(output, Is.EqualTo(expected), $"mode={mode}, count={count}, alignment={alignment}, value={value:X}");
                        }
                        finally { Marshal.FreeHGlobal(memory); }
                    }
                }
                Assert.That(native(IntPtr.Zero, 0x1234, 0), Is.Zero);
                run(ref System.Runtime.CompilerServices.Unsafe.NullRef<byte>(), 0x1234, 0);
                var moving = new byte[(1 << 22) + 32];
                using var start = new ManualResetEventSlim();
                var collector = new Thread(() =>
                {
                    start.Wait();
                    for (var iteration = 0; iteration < 16; iteration++) GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
                });
                collector.Start(); start.Set();
                try { run(ref moving[16], 0xa5, 1 << 22); }
                finally { collector.Join(); }
                Assert.That(moving.Take(16).Concat(moving.Skip(moving.Length - 16)), Is.All.Zero);
                Assert.That(moving.Skip(16).Take(1 << 22), Is.All.EqualTo(0xa5));
            }
        }
        finally
        {
            typeof(LibCpp2IlContext).GetProperty(nameof(LibCpp2IlContext.Binary))!.SetValue(app.LibCpp2IlContext, originalBinary);
            foreach (var field in byteFields) field.Field.OverrideFieldType = field.Previous;
        }
    }

    [TestCase("value")]
    [TestCase("rep")]
    [TestCase("gap")]
    [TestCase("overrun")]
    [TestCase("wrong-byte")]
    [TestCase("mutable-table")]
    [TestCase("relocated-table")]
    [TestCase("handler")]
    [TestCase("global")]
    [TestCase("image-base")]
    public void IncompleteOrChangedNativeFillImplementationsSupplyNoContract(string variant)
    {
        var (pe, entry, _, _) = Image(variant);
        Assert.That(NativeMemoryFillProof.TryProve(pe, entry), Is.False);
        Assert.That(NativeMemoryFillProof.TryProve(pe, entry), Is.False, "a failed cached proof cannot become a guessed fill operation");
    }

    private static byte[][] Compile(ApplicationAnalysisContext app, ulong entry)
    {
        var assembly = new AssemblyDefinition("NativeFills" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("NativeFills.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        NativeMemoryFillEmitter.Prepare(module);
        var type = new TypeDefinition("Tests", "Fills", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [reference, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemUInt64Type]);
        var address = new LocalVariable("address", new Register(null, "address"), reference) { ParameterIndex = 0 };
        var value = new LocalVariable("value", new Register(null, "value"), app.SystemTypes.SystemInt64Type) { ParameterIndex = 1 };
        var count = new LocalVariable("count", new Register(null, "count"), app.SystemTypes.SystemUInt64Type) { ParameterIndex = 2 };
        context.Locals = [address, value, count]; context.ParameterLocals = [address, value, count];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.CallVoid, new Immediate(unchecked((long)entry)), address, value, count), new Instruction(1, OpCode.Return),
        ]);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Byte.MakeByReferenceType(),
                module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.UInt64])); type.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var binary = new MemoryStream(); assembly.WriteManifest(binary);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("NativeFills.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("NativeFills.dll", new MemoryStream(binary.ToArray()));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredNativeIntegerOffsets()); decompiler.AstTransforms.Add(new RecoveredRefLocalInitializers());
        var source = decompiler.DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("NativeFillsSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var rebuilt = new MemoryStream(); var emit = compilation.Emit(rebuilt);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        return [binary.ToArray(), rebuilt.ToArray()];
    }

    internal static (PE Pe, ulong Entry, byte[] Raw, ulong Base) Image(string variant = "")
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var raw = new byte[0x1400]; original.GetRawBinaryContent().CopyTo(raw);
        const int section = 0x98 + 240 + 40;
        BitConverter.GetBytes(0x1000u).CopyTo(raw, section + 8);
        BitConverter.GetBytes(0x1000u).CopyTo(raw, section + 16);
        BitConverter.GetBytes(0x400u).CopyTo(raw, section + 20);
        BitConverter.GetBytes(0x60000020u).CopyTo(raw, section + 36);
        const int root = 0x2020;
        var main = NativeMemoryFillProof.MainTemplate();
        BitConverter.GetBytes((variant == "global" ? 0x6000 : 0x1000) - (root + 0x47)).CopyTo(main, 0x42);
        BitConverter.GetBytes(0x1008 - (root + 0x6a)).CopyTo(main, 0x66);
        BitConverter.GetBytes((variant == "image-base" ? 1 : 0) - (root + 0x11a)).CopyTo(main, 0x116);
        BitConverter.GetBytes(variant == "mutable-table" ? 0x1000 : 0x2c00).CopyTo(main, 0x11e);
        if (variant == "value") main[5] ^= 1;
        main.CopyTo(raw, 0x420);
        var rep = NativeMemoryFillProof.RepTemplate(); if (variant == "rep") rep[2] ^= 1; rep.CopyTo(raw, 0x400);
        using var leaves = new MemoryStream();
        var targets = new uint[17];
        foreach (var length in new[] { 15, 14, 13, 12, 11, 10, 9, 16 })
        {
            var remaining = length;
            foreach (var width in new[] { 8, 4, 2, 1 })
            {
                while (remaining >= width)
                {
                    if (targets[remaining] == 0) targets[remaining] = (uint)(root + 0x130 + leaves.Length);
                    var store = Hex(width switch { 8 => "488951", 4 => "8951", 2 => "668951", _ => "8851" });
                    leaves.Write(store); leaves.WriteByte(unchecked((byte)-remaining)); remaining -= width;
                }
            }
            targets[0] = (uint)(root + 0x130 + leaves.Length); leaves.WriteByte(0xc3);
        }
        Assert.That(leaves.Length, Is.LessThanOrEqualTo(0x60));
        var leafBytes = leaves.ToArray();
        if (variant == "wrong-byte") leafBytes[(int)(targets[1] - root - 0x130) + 1] ^= 8;
        leafBytes.CopyTo(raw, 0x550);
        if (variant == "gap") targets[5] = targets[4]; if (variant == "overrun") targets[3] = targets[4];
        for (var index = 0; index < targets.Length; index++) BitConverter.GetBytes(targets[index]).CopyTo(raw, 0x1000 + index * 4);
        if (variant == "relocated-table")
        {
            BitConverter.GetBytes(0x2d00u).CopyTo(raw, 0x98 + 112 + 5 * 8); BitConverter.GetBytes(12u).CopyTo(raw, 0x98 + 112 + 5 * 8 + 4);
            BitConverter.GetBytes(0x2000u).CopyTo(raw, 0x1100); BitConverter.GetBytes(12u).CopyTo(raw, 0x1104);
            BitConverter.GetBytes((ushort)0xac00).CopyTo(raw, 0x1108);
        }
        if (variant == "handler")
        {
            BitConverter.GetBytes(0x2e00u).CopyTo(raw, 0x98 + 112 + 3 * 8); BitConverter.GetBytes(12u).CopyTo(raw, 0x98 + 112 + 3 * 8 + 4);
            BitConverter.GetBytes((uint)root).CopyTo(raw, 0x1200); BitConverter.GetBytes((uint)(root + 0x190)).CopyTo(raw, 0x1204);
            BitConverter.GetBytes(0x2e80u).CopyTo(raw, 0x1208); raw[0x1280] = 9;
        }
        using var stream = new MemoryStream(raw, 0, raw.Length, false, true);
        return (new PE(stream), imageBase + root, raw, imageBase);
    }

    private static byte[] Hex(string value) => Convert.FromHexString(value);
    private delegate void Fill(ref byte address, long value, ulong count);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeFill(IntPtr address, long value, ulong count);
    [DllImport("libc")] private static extern int mprotect(IntPtr address, nuint size, int protection);
    [DllImport("kernel32", SetLastError = true)] private static extern bool VirtualProtect(IntPtr address, nuint size, uint protection, out uint oldProtection);
}
