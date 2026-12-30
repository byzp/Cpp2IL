using System;
using System.IO;
using System.Linq;
using System.Reflection;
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
using LibCpp2IL;
using LibCpp2IL.PE;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeSpanClearTests
{
    [Test]
    public void EveryNativeClearBranchAndWideCountTailMatchesCilAndUnmodifiedSource()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64.");
        var (pe, entry, raw, imageBase) = Image();
        Assert.That(NativeSpanClearProof.TryProve(pe, entry), Is.True);
        var app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = app.Binary;
        try
        {
            typeof(LibCpp2IlContext).GetProperty(nameof(LibCpp2IlContext.Binary))!.SetValue(app.LibCpp2IlContext, pe);
            var target = new NativeClear(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.SpanHelpers")!, entry);
            Assert.That(NativeSpanClearProof.TryProve(target), Is.True);
            var images = Compile(app, target);
            var virtualImage = new byte[0x3000]; raw.AsSpan(0, 0x200).CopyTo(virtualImage);
            raw.AsSpan(0x200, 0x20).CopyTo(virtualImage.AsSpan(0x1000));
            raw.AsSpan(0x400, 0x1000).CopyTo(virtualImage.AsSpan(0x2000));
            var adapter = OperatingSystem.IsWindows() ? Array.Empty<byte>() : Convert.FromHexString("4889f94889f2");
            adapter.CopyTo(virtualImage, 0x2b00); virtualImage[0x2b00 + adapter.Length] = 0xe9;
            BitConverter.GetBytes(checked((int)(entry - imageBase) - (0x2b00 + adapter.Length + 5))).CopyTo(virtualImage, 0x2b01 + adapter.Length);
            using var cpu = new X86PointerMemoryTests.NativeProgram(virtualImage, writableDataSize: 0x3000);
            if (OperatingSystem.IsWindows()) Assert.That(VirtualProtect(cpu.Address + 0x2000, 0x1000, 0x20, out _), Is.True);
            else Assert.That(mprotect(cpu.Address + 0x2000, 0x1000, 5), Is.Zero);
            var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.CodeAddress + 0x2b00);
            var memory = Marshal.AllocHGlobal(8192);
            try
            {
                foreach (var image in images)
                {
                    var run = Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate<Clear>();
                    foreach (var mode in new[] { 0, 1, 2 })
                    {
                        Marshal.WriteByte(cpu.CodeAddress + 0x1000, (byte)(mode == 2 ? 2 : 0));
                        Marshal.WriteInt64(cpu.CodeAddress + 0x1008, mode == 0 ? 10000 : 0);
                        foreach (var count in Enumerable.Range(0, 24).Select(value => (ulong)value)
                            .Concat(new ulong[] { 31, 32, 63, 64, 127, 128, 255, 256, 511, 512, 513, 1024, 4096,
                                (1UL << 32), (1UL << 32) + 1, (1UL << 32) + 22, (1UL << 32) + 23,
                                (1UL << 32) + 511, (1UL << 32) + 512, (1UL << 32) + 1024 }))
                        foreach (var alignment in new[] { 0, 1, 15 }) Check(count, alignment, 11);
                        // The medium-count prefix branches depend on the
                        // leading byte's contents, not just pointer alignment.
                        foreach (var first in Enumerable.Range(0, 256)) Check(43, 1, (byte)first);
                        native(0, 0); run(ref System.Runtime.CompilerServices.Unsafe.NullRef<byte>(), 0);
                        native(0, 1UL << 32); run(ref System.Runtime.CompilerServices.Unsafe.NullRef<byte>(), 1UL << 32);
                    }
                    var moving = Enumerable.Repeat((byte)0x73, (1 << 20) + 32).ToArray();
                    var collector = new System.Threading.Thread(() =>
                    { for (var index = 0; index < 16; index++) GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true); });
                    collector.Start();
                    try { run(ref moving[16], 1 << 20); } finally { collector.Join(); }
                    Assert.That(moving.Take(16).Concat(moving.Skip(moving.Length - 16)), Is.All.EqualTo(0x73));
                    Assert.That(moving.Skip(16).Take(1 << 20), Is.All.Zero);

                    void Check(ulong count, int alignment, byte first)
                    {
                        var before = Enumerable.Range(0, 8192).Select(index => (byte)(index * 37 + 11)).ToArray();
                        var offset = 32 + alignment; before[offset] = first;
                        var expected = (byte[])before.Clone(); var output = (byte[])before.Clone();
                        Marshal.Copy(before, 0, memory, before.Length); native(memory + offset, count);
                        Marshal.Copy(memory, expected, 0, expected.Length); run(ref output[offset], count);
                        Assert.That(output, Is.EqualTo(expected), $"count={count}, alignment={alignment}, first={first}");
                    }
                }
            }
            finally { Marshal.FreeHGlobal(memory); }
        }
        finally { typeof(LibCpp2IlContext).GetProperty(nameof(LibCpp2IlContext.Binary))!.SetValue(app.LibCpp2IlContext, original); }
    }

    [TestCase("small store")]
    [TestCase("wide count")]
    [TestCase("gap")]
    [TestCase("overrun")]
    [TestCase("image base")]
    [TestCase("unknown terminal")]
    [TestCase("mutable table")]
    [TestCase("mutable code")]
    [TestCase("relocated table")]
    [TestCase("handler")]
    public void AnUnprovedClearImplementationHasNoReplacementContract(string variant)
    {
        var (pe, entry, _, _) = Image(variant);
        Assert.That(NativeSpanClearProof.TryProve(pe, entry), Is.False);
        Assert.That(NativeSpanClearProof.TryProve(pe, entry), Is.False);
    }

    private static byte[][] Compile(ApplicationAnalysisContext app, MethodAnalysisContext target)
    {
        var assembly = new AssemblyDefinition("SpanClear" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("SpanClear.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        NativeMemoryFillEmitter.Prepare(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [reference, app.SystemTypes.SystemUInt64Type]);
        var address = new LocalVariable("address", new Register(null, "address"), reference) { ParameterIndex = 0 };
        var count = new LocalVariable("count", new Register(null, "count"), app.SystemTypes.SystemUInt64Type) { ParameterIndex = 1 };
        context.ParameterLocals = [address, count]; context.Locals = [address, count];
        context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.CallVoid, target, address, count), new Instruction(1, OpCode.Return)]);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Byte.MakeByReferenceType(), module.CorLibTypeFactory.UInt64])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        return [image, NativeScalarStackStorageTests.Recompile(image)];
    }

    private static (PE Pe, ulong Entry, byte[] Raw, ulong Base) Image(string variant = "")
    {
        var (_, terminal, raw, imageBase) = NativeMemoryFillTests.Image();
        const int root = 0x2500; const int table = 0x2a00;
        var bytes = NativeSpanClearProof.Template();
        BitConverter.GetBytes((variant == "image base" ? 1 : 0) - (root + 0x2d)).CopyTo(bytes, 0x29);
        BitConverter.GetBytes(variant == "mutable table" ? 0x1000 : table).CopyTo(bytes, 0x32);
        BitConverter.GetBytes((variant == "unknown terminal" ? root : checked((int)(terminal - imageBase))) - (root + 0x163)).CopyTo(bytes, 0x15f);
        if (variant == "small store") bytes[0x3e] = 1;
        if (variant == "wide count") bytes[0x156] |= 8;
        bytes.CopyTo(raw, root - 0x1c00);
        var leaves = NativeSpanClearProof.LeafOffsets();
        if (variant == "gap") leaves[2] = leaves[1];
        if (variant == "overrun") leaves[2] = leaves[3];
        for (var index = 0; index < leaves.Length; index++) BitConverter.GetBytes((uint)(root + leaves[index])).CopyTo(raw, table - 0x1c00 + index * 4);
        if (variant == "mutable code") BitConverter.GetBytes(0xe0000020u).CopyTo(raw, 0x98 + 240 + 40 + 36);
        if (variant == "relocated table")
        {
            BitConverter.GetBytes(0x2d00u).CopyTo(raw, 0x98 + 112 + 5 * 8); BitConverter.GetBytes(12u).CopyTo(raw, 0x98 + 112 + 5 * 8 + 4);
            BitConverter.GetBytes(0x2000u).CopyTo(raw, 0x1100); BitConverter.GetBytes(12u).CopyTo(raw, 0x1104);
            BitConverter.GetBytes((ushort)0xaa00).CopyTo(raw, 0x1108);
        }
        if (variant == "handler")
        {
            BitConverter.GetBytes(0x2e00u).CopyTo(raw, 0x98 + 112 + 3 * 8); BitConverter.GetBytes(12u).CopyTo(raw, 0x98 + 112 + 3 * 8 + 4);
            BitConverter.GetBytes((uint)root).CopyTo(raw, 0x1200); BitConverter.GetBytes((uint)(root + bytes.Length)).CopyTo(raw, 0x1204);
            BitConverter.GetBytes(0x2e80u).CopyTo(raw, 0x1208); raw[0x1280] = 9;
        }
        using var stream = new MemoryStream(raw, 0, raw.Length, false, true);
        return (new PE(stream), imageBase + root, raw, imageBase);
    }

    private sealed class NativeClear(TypeAnalysisContext owner, ulong address) : InjectedMethodAnalysisContext(owner, "ClearWithoutReferences",
        owner.AppContext.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
        [new ByRefTypeAnalysisContext(owner.AppContext.SystemTypes.SystemByteType), owner.AppContext.SystemTypes.SystemUInt64Type])
    { public override ulong UnderlyingPointer => address; }
    private delegate void Clear(ref byte address, ulong count);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeCall(nint address, ulong count);
    [DllImport("libc")] private static extern int mprotect(IntPtr address, nuint size, int protection);
    [DllImport("kernel32", SetLastError = true)] private static extern bool VirtualProtect(IntPtr address, nuint size, uint protection, out uint oldProtection);
}
