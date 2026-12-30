using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Cloning;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeArraySpanGetterTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void CompleteArraySpanGettersPreserveNativeGuardsArraysAndBothReturnInterfaces(bool readOnly)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64.");
        var f = new Fixture(readOnly); var plan = f.Find(); Assert.That(plan, Is.Not.Null);
        Assert.That(NativeArraySpanGetterRecovery.Fill(f.Target, f.Method, plan!), Is.True);
        var nativeMethod = NativeReturnBufferMethods.GetDefinition(f.Target);
        Assert.That(nativeMethod.CilMethodBody, Is.Not.Null, "native callers must not receive an unfilled wrapper");
        var module = f.Method.DeclaringModule!;
        var signature = f.Method.Signature!.ReturnType;
        foreach (var directBody in new[] { false, true }) foreach (var buffer in new[] { false, true })
        {
            var target = buffer ? nativeMethod : f.Method;
            if (directBody)
            {
                // A decompiled instance call inserts a callvirt null check.
                // Copy the exact getter body into a static test entry point
                // to check the body's own fault and publication sequence.
                var cloner = new MemberCloner(module); cloner.Include(target);
                target = cloner.Clone().GetClonedMember(target);
                target.Name = buffer ? "BufferBody" : "ReadBody";
                target.Attributes = A.MethodAttributes.Public | A.MethodAttributes.Static;
                target.Signature = MethodSignature.CreateStatic(target.Signature!.ReturnType,
                    new[] { f.Method.DeclaringType!.ToTypeSignature() }.Concat(target.Signature.ParameterTypes).ToArray());
                f.Method.DeclaringType.Methods.Add(target);
            }
            var bridge = new MethodDefinition((directBody ? "Body" : "") + (buffer ? "Buffer" : "Read"), A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(buffer ? signature.MakeByReferenceType() : signature,
                    buffer ? [module.CorLibTypeFactory.Object, signature.MakeByReferenceType()] : [module.CorLibTypeFactory.Object]));
            f.Method.DeclaringType!.Methods.Add(bridge); bridge.CilMethodBody = new CilMethodBody();
            var il = bridge.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Castclass, f.Method.DeclaringType);
            if (buffer) il.Add(CilOpCodes.Ldarg_1);
            il.Add(CilOpCodes.Call, target); il.Add(CilOpCodes.Ret);
        }
        var state = f.App.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var assembly = f.Owner.DeclaringAssembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var definitions = new[] { state, assembly }; var images = definitions.Select(MetadataInitializationFlagRecoveryTests.Serialize).ToArray();
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile(definitions, images);
        var originalBodies = assembly.ManifestModule!.GetAllTypes().SelectMany(type => type.Methods)
            .ToDictionary(method => method, method => method.CilMethodBody);
        foreach (var method in originalBodies.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2ILArraySpan" + Guid.NewGuid().ToString("N"));
        byte[][] streamed;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages(definitions, directory, releaseMethodBodies: true, fillOneMethod: method =>
            {
                if (ReferenceEquals(method, f.Method)) Assert.That(NativeArraySpanGetterRecovery.Fill(f.Target, method, plan!), Is.True);
                else if (!ReferenceEquals(method, nativeMethod) && originalBodies.TryGetValue(method, out var body)) method.CilMethodBody = body;
            });
            Assert.That(originalBodies.Keys.All(method => method.CilMethodBody == null), Is.True);
            streamed = definitions.Select(definition => File.ReadAllBytes(Path.Combine(directory, definition.ManifestModule!.Name!))).ToArray();
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
        var streamedSource = MetadataInitializationFlagRecoveryTests.Recompile(definitions, streamed);
        using var original = new Native(f);
        foreach (var binaries in new[] { images, recompiled, streamed, streamedSource })
        {
            var loader = new AssemblyLoadContext("ArraySpan" + Guid.NewGuid().ToString("N"), true);
            try
            {
                var flags = loader.LoadFromStream(new MemoryStream(binaries[0]));
                loader.Resolving += (_, name) => name.Name == flags.GetName().Name ? flags : null;
                var owner = loader.LoadFromStream(new MemoryStream(binaries[1])).GetType("Tests.Holder")!;
                var first = flags.GetTypes().SelectMany(type => type.GetFields()).Single(field => field.Name == plan!.FirstGuard.Name);
                var second = flags.GetTypes().SelectMany(type => type.GetFields()).Single(field => field.Name == plan!.SecondGuard.Name);
                if (readOnly) CheckReadOnly(owner, first, second, original);
                else CheckMutable(owner, first, second, original);
            }
            finally { loader.Unload(); }
        }
    }

    private static void CheckMutable(Type owner, FieldInfo first, FieldInfo second, Native native)
    {
        var read = owner.GetMethod("Read")!.CreateDelegate<MutableRead>();
        var buffer = owner.GetMethod("Buffer")!.CreateDelegate<MutableBuffer>();
        foreach (var a in new byte[] { 0, 1, 255 }) foreach (var b in new byte[] { 0, 1, 255 })
        foreach (var length in new[] { -1, 0, 1, 257 })
        {
            var value = RuntimeHelpers.GetUninitializedObject(owner);
            var array = length < 0 ? null : Enumerable.Range(0, length).Select(index => (byte)(index * 37 + 3)).ToArray();
            owner.GetField("Values")!.SetValue(value, array);
            var expected = native.Run(a, b, length);
            first.SetValue(null, a); second.SetValue(null, b); var span = read(value);
            Check(span, array, expected.Length, expected.Pointer != 0);
            Assert.That(first.GetValue(null), Is.EqualTo(expected.First)); Assert.That(second.GetValue(null), Is.EqualTo(expected.Second));
            first.SetValue(null, a); second.SetValue(null, b); Span<byte> output = new byte[3];
            ref var result = ref buffer(value, ref output); Assert.That(Unsafe.AreSame(ref result, ref output), Is.True);
            Check(output, array, expected.Length, expected.Pointer != 0);
            Assert.That(first.GetValue(null), Is.EqualTo(expected.First)); Assert.That(second.GetValue(null), Is.EqualTo(expected.Second));
        }
        var bodyRead = owner.GetMethod("BodyRead")!.CreateDelegate<MutableRead>();
        var bodyBuffer = owner.GetMethod("BodyBuffer")!.CreateDelegate<MutableBuffer>();
        foreach (var b in new byte[] { 0, 1, 255 })
        {
            first.SetValue(null, (byte)0); second.SetValue(null, b);
            Assert.Throws<NullReferenceException>(() => { _ = bodyRead(null); });
            Assert.That(first.GetValue(null), Is.EqualTo((byte)1)); Assert.That(second.GetValue(null), Is.EqualTo(b));
            first.SetValue(null, (byte)0); second.SetValue(null, b);
            var seed = new byte[] { 3, 5, 7 };
            Assert.Throws<NullReferenceException>(() => { Span<byte> output = seed; bodyBuffer(null, ref output); });
            Assert.That(first.GetValue(null), Is.EqualTo((byte)1)); Assert.That(second.GetValue(null), Is.EqualTo(b));
            Assert.That(seed, Is.EqualTo(new byte[] { 3, 5, 7 }));
        }

        static void Check(Span<byte> span, byte[]? array, int length, bool hasPointer)
        {
            Assert.That(span.Length, Is.EqualTo(length)); ref var pointer = ref MemoryMarshal.GetReference(span);
            Assert.That(!Unsafe.IsNullRef(ref pointer), Is.EqualTo(hasPointer));
            if (array != null)
            {
                Assert.That(Unsafe.AreSame(ref pointer, ref MemoryMarshal.GetArrayDataReference(array)), Is.True);
                GC.Collect(2, GCCollectionMode.Forced, true, true);
                Assert.That(Unsafe.AreSame(ref pointer, ref MemoryMarshal.GetArrayDataReference(array)), Is.True);
                if (array.Length > 0) { span[0] = 0x7b; Assert.That(array[0], Is.EqualTo(0x7b)); }
            }
        }
    }

    private static void CheckReadOnly(Type owner, FieldInfo first, FieldInfo second, Native native)
    {
        var read = owner.GetMethod("Read")!.CreateDelegate<ReadOnlyRead>();
        var buffer = owner.GetMethod("Buffer")!.CreateDelegate<ReadOnlyBuffer>();
        foreach (var a in new byte[] { 0, 1, 255 }) foreach (var b in new byte[] { 0, 1, 255 })
        foreach (var length in new[] { -1, 0, 1, 257 })
        {
            var value = RuntimeHelpers.GetUninitializedObject(owner);
            var array = length < 0 ? null : Enumerable.Range(0, length).Select(index => (ushort)(index * 307 + 3)).ToArray();
            owner.GetField("Values")!.SetValue(value, array); var expected = native.Run(a, b, length);
            first.SetValue(null, a); second.SetValue(null, b); var span = read(value);
            Check(span, array, expected.Length, expected.Pointer != 0);
            Assert.That(first.GetValue(null), Is.EqualTo(expected.First)); Assert.That(second.GetValue(null), Is.EqualTo(expected.Second));
            first.SetValue(null, a); second.SetValue(null, b); ReadOnlySpan<ushort> output = new ushort[3];
            ref var result = ref buffer(value, ref output); Assert.That(Unsafe.AreSame(ref result, ref output), Is.True);
            Check(output, array, expected.Length, expected.Pointer != 0);
            Assert.That(first.GetValue(null), Is.EqualTo(expected.First)); Assert.That(second.GetValue(null), Is.EqualTo(expected.Second));
        }
        var bodyRead = owner.GetMethod("BodyRead")!.CreateDelegate<ReadOnlyRead>();
        var bodyBuffer = owner.GetMethod("BodyBuffer")!.CreateDelegate<ReadOnlyBuffer>();
        foreach (var b in new byte[] { 0, 1, 255 })
        {
            first.SetValue(null, (byte)0); second.SetValue(null, b);
            Assert.Throws<NullReferenceException>(() => { _ = bodyRead(null); });
            Assert.That(first.GetValue(null), Is.EqualTo((byte)1)); Assert.That(second.GetValue(null), Is.EqualTo(b));
            first.SetValue(null, (byte)0); second.SetValue(null, b);
            var seed = new ushort[] { 3, 5, 7 };
            Assert.Throws<NullReferenceException>(() => { ReadOnlySpan<ushort> output = seed; bodyBuffer(null, ref output); });
            Assert.That(first.GetValue(null), Is.EqualTo((byte)1)); Assert.That(second.GetValue(null), Is.EqualTo(b));
            Assert.That(seed, Is.EqualTo(new ushort[] { 3, 5, 7 }));
        }

        static void Check(ReadOnlySpan<ushort> span, ushort[]? array, int length, bool hasPointer)
        {
            Assert.That(span.Length, Is.EqualTo(length)); ref var pointer = ref MemoryMarshal.GetReference(span);
            Assert.That(!Unsafe.IsNullRef(ref pointer), Is.EqualTo(hasPointer));
            if (array != null)
            {
                Assert.That(Unsafe.AreSame(ref pointer, ref MemoryMarshal.GetArrayDataReference(array)), Is.True);
                GC.Collect(2, GCCollectionMode.Forced, true, true);
                Assert.That(Unsafe.AreSame(ref pointer, ref MemoryMarshal.GetArrayDataReference(array)), Is.True);
                Assert.That(span.ToArray(), Is.EqualTo(array));
            }
        }
    }

    [TestCase("first initializer")]
    [TestCase("second initializer")]
    [TestCase("first slot")]
    [TestCase("second slot")]
    [TestCase("first guard")]
    [TestCase("second guard")]
    [TestCase("unproved bypass")]
    [TestCase("array offset")]
    [TestCase("array length")]
    [TestCase("array data")]
    [TestCase("nonzero padding")]
    [TestCase("changed result")]
    [TestCase("extra effect")]
    [TestCase("mutable code")]
    [TestCase("partial code")]
    [TestCase("type initializer")]
    [TestCase("synchronized getter")]
    [TestCase("synchronized constructor")]
    [TestCase("ambiguous field")]
    public void AnIncompleteGetterContractRetainsItsOriginalFailure(string variant)
    {
        var f = new Fixture(false); Assert.That(f.Find(), Is.Not.Null);
        if (variant == "first initializer") f.Patch(8, f.Initializer + 8, false);
        if (variant == "second initializer") f.Patch(16, f.Initializer + 8, false);
        if (variant == "first slot") f.Slots.Remove(f.FirstSlot);
        if (variant == "second slot") f.Slots.Remove(f.SecondSlot);
        if (variant == "first guard") f.Patch(10, f.SecondFlag, true);
        if (variant == "second guard") f.Patch(18, f.FirstFlag, true);
        if (variant == "unproved bypass") f.Bypass = false;
        if (variant == "array offset") f.Displacement(12, 0x18);
        if (variant == "array length") f.Displacement(23, 0x1c);
        if (variant == "array data") f.Displacement(21, 0x18);
        if (variant == "nonzero padding") f.Bytes[NativeRegisteredExceptionRecovery.Decode(f.Bytes)[13].NextIP - 1] = 1;
        if (variant == "changed result") f.Bytes[NativeRegisteredExceptionRecovery.Decode(f.Bytes)[25].NextIP - 1] ^= 1;
        if (variant == "extra effect") f.Bytes[0] = 0x90;
        if (variant == "mutable code") f.Readable = false;
        if (variant == "partial code") f.Partial = true;
        if (variant == "type initializer") f.Owner.InjectMethodContext(".cctor", f.App.SystemTypes.SystemVoidType, MethodAttributes.Static | MethodAttributes.Private);
        if (variant == "synchronized getter") f.Target.ImplAttributes |= MethodImplAttributes.Synchronized;
        if (variant == "synchronized constructor") f.Span.GenericType.Methods.Single(method => method.Name == ".ctor" && method.Parameters is [{ ParameterType: SzArrayTypeAnalysisContext }]).ImplAttributes |= MethodImplAttributes.Synchronized;
        if (variant == "ambiguous field") f.Owner.Fields.Add(new InjectedFieldAnalysisContext("Other", f.Values.FieldType, FieldAttributes.Public, f.Owner, 0x10));
        Assert.That(f.Find(), Is.Null);
    }

    private sealed class Fixture
    {
        internal readonly ApplicationAnalysisContext App = TestGameLoader.LoadSimple2022Game();
        internal readonly InjectedTypeAnalysisContext Owner;
        internal readonly FieldAnalysisContext Values;
        internal readonly GenericInstanceTypeAnalysisContext Span;
        internal readonly NativeGetter Target;
        internal readonly MethodDefinition Method;
        internal readonly byte[] Bytes = NativeArraySpanGetterRecovery.BodyTemplate();
        internal const ulong Origin = 0x180010000;
        internal readonly ulong FirstFlag = Origin + 0x400, SecondFlag = Origin + 0x408, FirstSlot = Origin + 0x410, SecondSlot = Origin + 0x418, Initializer = Origin + 0x500;
        internal readonly HashSet<ulong> Slots = [];
        internal bool Bypass = true, Readable = true, Partial;
        internal Fixture(bool readOnly)
        {
            var assembly = App.InjectAssembly("ArraySpans" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            Owner = assembly.InjectType("Tests", "Holder", App.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Class);
            var element = readOnly ? App.SystemTypes.SystemUInt16Type : App.SystemTypes.SystemByteType;
            Values = new InjectedFieldAnalysisContext("Values", new SzArrayTypeAnalysisContext(element), FieldAttributes.Public, Owner, 0x10); Owner.Fields.Add(Values);
            Span = new GenericInstanceTypeAnalysisContext(App.AssembliesByName["mscorlib"].GetTypeByFullName(readOnly ? "System.ReadOnlySpan`1" : "System.Span`1")!, [element]);
            Target = new NativeGetter(Owner, Span); Owner.Methods.Add(Target);
            MetadataInitializationFlagRecovery.Install(App, [FirstFlag, SecondFlag]); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(App);
            Method = Target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            Patch(3, FirstFlag, true); Patch(7, FirstSlot, true); Patch(8, Initializer, false); Patch(10, FirstFlag, true);
            Patch(11, SecondFlag, true); Patch(15, SecondSlot, true); Patch(16, Initializer, false); Patch(18, SecondFlag, true);
            Slots.UnionWith([FirstSlot, SecondSlot]);
        }
        internal NativeArraySpanGetterRecovery.Plan? Find() => NativeArraySpanGetterRecovery.Find(Target, new NativeArraySpanGetterRecovery.Evidence(
            (address, count) => Readable && address == Origin && count == Bytes.Length ? Partial ? Bytes[..^1] : Bytes : null,
            address => MetadataInitializationFlagRecovery.GetField(App, address), address => address == Initializer,
            address => Slots.Contains(address), _ => Bypass ? Slots.ToArray() : null));
        internal void Patch(int index, ulong target, bool memory) => PatchBytes(Bytes, Origin, index, target, memory);
        internal void Displacement(int index, byte value)
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(Bytes)); Iced.Intel.Instruction instruction = default;
            for (var i = 0; i <= index; i++) instruction = decoder.Decode();
            Bytes[instruction.IP + decoder.GetConstantOffsets(instruction).DisplacementOffset] = value;
        }
    }

    private sealed class Native : IDisposable
    {
        private readonly X86PointerMemoryTests.NativeProgram cpu;
        private readonly NativeRead run;
        private readonly nint input = Marshal.AllocHGlobal(64), output = Marshal.AllocHGlobal(64), array = Marshal.AllocHGlobal(32 + 257 * 2);
        internal Native(Fixture f)
        {
            var bytes = new byte[0x301]; f.Bytes.CopyTo(bytes, 0); bytes[0x300] = 0xc3;
            foreach (var index in new[] { 3, 10 }) PatchBytes(bytes, 0, index, 0x1000, true);
            foreach (var index in new[] { 11, 18 }) PatchBytes(bytes, 0, index, 0x1001, true);
            PatchBytes(bytes, 0, 7, 0x1008, true); PatchBytes(bytes, 0, 15, 0x1010, true);
            PatchBytes(bytes, 0, 8, 0x300, false); PatchBytes(bytes, 0, 16, 0x300, false);
            cpu = new X86PointerMemoryTests.NativeProgram(bytes, writableDataSize: 512);
            run = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        }
        internal (nint Pointer, int Length, byte First, byte Second) Run(byte first, byte second, int count)
        {
            Marshal.WriteByte(cpu.CodeAddress + 0x1000, first); Marshal.WriteByte(cpu.CodeAddress + 0x1001, second);
            var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 37 + 11)).ToArray(); Marshal.Copy(before, 0, output, before.Length);
            Marshal.WriteIntPtr(input, 0x10, count < 0 ? 0 : array); Marshal.WriteInt64(array, 24, Math.Max(0, count));
            Assert.That(run(output + 16, input), Is.EqualTo(output + 16));
            var pointer = Marshal.ReadIntPtr(output, 16); var length = Marshal.ReadInt32(output, 24);
            Assert.That(pointer, Is.EqualTo(count < 0 ? 0 : array + 32)); Assert.That(length, Is.EqualTo(Math.Max(0, count)));
            Assert.That(Marshal.ReadInt32(output, 28), Is.Zero);
            var after = new byte[64]; Marshal.Copy(output, after, 0, after.Length);
            Assert.That(after.Take(16).Concat(after.Skip(32)), Is.EqualTo(before.Take(16).Concat(before.Skip(32))));
            return (pointer, length, Marshal.ReadByte(cpu.CodeAddress + 0x1000), Marshal.ReadByte(cpu.CodeAddress + 0x1001));
        }
        public void Dispose() { cpu.Dispose(); Marshal.FreeHGlobal(input); Marshal.FreeHGlobal(output); Marshal.FreeHGlobal(array); }
    }

    private static void PatchBytes(byte[] bytes, ulong address, int index, ulong target, bool memory)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address; Iced.Intel.Instruction instruction = default;
        for (var i = 0; i <= index; i++) instruction = decoder.Decode();
        var constants = decoder.GetConstantOffsets(instruction);
        BitConverter.GetBytes(checked((int)((long)target - (long)instruction.NextIP))).CopyTo(bytes,
            checked((int)(instruction.IP - address)) + (memory ? constants.DisplacementOffset : constants.ImmediateOffset));
    }
    private sealed class NativeGetter(TypeAnalysisContext owner, TypeAnalysisContext result) : InjectedMethodAnalysisContext(owner,
        "GetSpan", result, MethodAttributes.Public, []) { public override ulong UnderlyingPointer => Fixture.Origin; }
    private delegate Span<byte> MutableRead(object? owner);
    private delegate ReadOnlySpan<ushort> ReadOnlyRead(object? owner);
    private delegate ref Span<byte> MutableBuffer(object? owner, ref Span<byte> output);
    private delegate ref ReadOnlySpan<ushort> ReadOnlyBuffer(object? owner, ref ReadOnlySpan<ushort> output);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeRead(nint output, nint owner);
}
