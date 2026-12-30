using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeCopiedPublicationTests
{
    private const ulong Flag = 0x1000, Slot = 0x2000, Initializer = 0x3000;

    [Test]
    public void ScalarCopyRetainsOverlapFaultsAndLatePublicationThroughCilAndUnchangedSource()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64.");
        var bytes = Body();
        var publication = MetadataInitializationFlagRecovery.FindCopiedPublication(NativeRegisteredExceptionRecovery.Decode(bytes), Initializer);
        Assert.That(publication, Is.Not.Null); Assert.That(publication!.Value.Flag, Is.EqualTo(Flag));
        Assert.That(publication.Value.Slots, Is.EquivalentTo(new[] { Slot }));
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("CopiedPublication" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var target = owner.InjectMethodContext("Copy", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, reference, reference);
        var initialize = new NativeInitializer(owner); owner.Methods.Add(initialize);
        app.MethodsByAddress[Initializer] = [initialize];
        MetadataInitializationFlagRecovery.Install(app, [publication.Value.Flag]);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var stub = initialize.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        stub.CilMethodBody = new CilMethodBody();
        var module = stub.DeclaringModule!;
        stub.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Thread")
            .CreateMemberReference("MemoryBarrier", AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)));
        stub.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        NativeReturnBufferMethodTests.Lift(target, bytes);
        IlGenerator.GenerateIl(target, target.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(target.AnalysisWarnings, Is.Empty);
        var definitions = new[]
        {
            app.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!,
            assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!,
        };
        var images = definitions.Select(MetadataInitializationFlagRecoveryTests.Serialize).ToArray();
        var source = MetadataInitializationFlagRecoveryTests.Recompile(definitions, images);
        var nativeBytes = new byte[0x301]; bytes.CopyTo(nativeBytes, 0); nativeBytes[0x300] = 0xc3;
        Patch(nativeBytes, 7, 0x1008, true); Patch(nativeBytes, 8, 0x300, false);
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes, writableDataSize: 512);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCopy>(cpu.Address);
        foreach (var binaries in new[] { images, source })
        {
            var loader = new AssemblyLoadContext("CopiedPublication" + Guid.NewGuid().ToString("N"), true);
            try
            {
                var flags = loader.LoadFromStream(new MemoryStream(binaries[0]));
                loader.Resolving += (_, name) => name.Name == flags.GetName().Name ? flags : null;
                var calls = loader.LoadFromStream(new MemoryStream(binaries[1])).GetType("Tests.Calls")!;
                var recovered = calls.GetMethod("Copy")!.CreateDelegate<ManagedCopy>();
                var flag = flags.GetTypes().SelectMany(type => type.GetFields()).Single();
                foreach (var initial in new byte[] { 0, 1, 255 })
                foreach (var offset in Enumerable.Range(16, 8))
                foreach (var displacement in new[] { -7, -1, 0, 1, 7, 16 })
                {
                    var original = Enumerable.Range(0, 64).Select(index => (byte)(index * 37 + offset)).ToArray();
                    var output = (byte[])original.Clone();
                    Marshal.WriteByte(cpu.CodeAddress + (int)Flag, initial); flag.SetValue(null, initial);
                    fixed (byte* pointer = original) native(pointer + offset, pointer + offset + displacement);
                    recovered(ref output[offset], ref output[offset + displacement]);
                    Assert.That(output, Is.EqualTo(original));
                    Assert.That(flag.GetValue(null), Is.EqualTo(Marshal.ReadByte(cpu.CodeAddress + (int)Flag)));
                }
                foreach (var initial in new byte[] { 0, 1, 255 })
                {
                    flag.SetValue(null, initial);
                    var seed = Enumerable.Range(0, 16).Select(index => (byte)(index + 3)).ToArray();
                    Assert.Throws<NullReferenceException>(() => recovered(ref Unsafe.NullRef<byte>(), ref seed[0]));
                    Assert.That(flag.GetValue(null), Is.EqualTo(initial));
                    Assert.That(seed, Is.EqualTo(Enumerable.Range(0, 16).Select(index => (byte)(index + 3)).ToArray()));
                    Assert.Throws<NullReferenceException>(() => recovered(ref seed[0], ref Unsafe.NullRef<byte>()));
                    Assert.That(flag.GetValue(null), Is.EqualTo(initial));
                }
            }
            finally { loader.Unload(); }
        }
    }

    [TestCase("different initializer")]
    [TestCase("different flag")]
    [TestCase("unaligned slot")]
    [TestCase("changed branch")]
    [TestCase("missing fence")]
    [TestCase("narrow load")]
    [TestCase("narrow store")]
    [TestCase("different value")]
    [TestCase("partial body")]
    [TestCase("extra entry effect")]
    public void AnUnprovedCopiedPublicationDoesNotCreateSharedStorage(string variant)
    {
        var bytes = Body();
        Assert.That(MetadataInitializationFlagRecovery.FindCopiedPublication(NativeRegisteredExceptionRecovery.Decode(bytes), Initializer), Is.Not.Null);
        if (variant == "different initializer") Patch(bytes, 8, Initializer + 1, false);
        if (variant == "different flag") Patch(bytes, 12, Flag + 1, true);
        if (variant == "unaligned slot") Patch(bytes, 7, Slot + 1, true);
        if (variant == "changed branch") bytes[23]++;
        if (variant == "missing fence") bytes[37] = 0x90;
        if (variant == "narrow load") bytes[42] = 0x40;
        if (variant == "narrow store") bytes[45] = 0x40;
        if (variant == "different value") bytes[54] = 2;
        if (variant == "partial body") bytes = bytes[..^1];
        if (variant == "extra entry effect") bytes = new byte[] { 0x90 }.Concat(bytes).ToArray();
        Assert.That(MetadataInitializationFlagRecovery.FindCopiedPublication(NativeRegisteredExceptionRecovery.Decode(bytes), Initializer), Is.Null);
    }

    private static byte[] Body()
    {
        var bytes = MetadataInitializationFlagRecovery.CopiedPublicationTemplate();
        Patch(bytes, 3, Flag, true); Patch(bytes, 12, Flag, true); Patch(bytes, 7, Slot, true); Patch(bytes, 8, Initializer, false);
        return bytes;
    }

    private static void Patch(byte[] bytes, int index, ulong target, bool memory)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); Iced.Intel.Instruction instruction = default;
        for (var i = 0; i <= index; i++) instruction = decoder.Decode();
        var offsets = decoder.GetConstantOffsets(instruction);
        BitConverter.GetBytes(checked((int)((long)target - (long)instruction.NextIP))).CopyTo(bytes,
            (int)instruction.IP + (memory ? offsets.DisplacementOffset : offsets.ImmediateOffset));
    }

    private sealed class NativeInitializer(TypeAnalysisContext owner) : InjectedMethodAnalysisContext(owner,
        "Initialize", owner.AppContext.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
        [owner.AppContext.SystemTypes.SystemUInt64Type]) { public override ulong UnderlyingPointer => Initializer; }
    private delegate void ManagedCopy(ref byte source, ref byte destination);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeCopy(byte* source, byte* destination);
}
