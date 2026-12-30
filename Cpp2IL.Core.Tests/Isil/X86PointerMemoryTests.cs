using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86PointerMemoryTests
{
    private static readonly (string Name, string Program)[] Integers =
    [
        ("Load8", "48 0f b6 44 91 f8 c3"),
        ("Signed8", "48 0f be 44 91 f8 c3"),
        ("Signed8To32", "0f be 44 91 f8 c3"),
        ("Load16", "48 0f b7 44 91 f8 c3"),
        ("Signed16", "48 0f bf 44 91 f8 c3"),
        ("Signed16To32", "0f bf 44 91 f8 c3"),
        ("Load32", "8b 44 91 f8 c3"),
        ("Signed32", "48 63 44 91 f8 c3"),
        ("Load64", "48 8b 44 91 f8 c3"),
        ("LoadBase", "48 8b 01 c3"),
        ("Store8", "44 88 44 91 f8 48 0f b6 44 91 f8 c3"),
        ("Store16", "66 44 89 44 91 f8 48 0f b7 44 91 f8 c3"),
        ("Store32", "44 89 44 91 f8 8b 44 91 f8 c3"),
        ("Store64", "4c 89 44 91 f8 48 8b 44 91 f8 c3"),
        ("StoreBase", "4c 89 01 48 8b 01 c3"),
        ("Move32Register", "8b c2 c3"),
    ];

    [Test]
    public void IntegerPointerAccessesMatchCpuAndRecompiledCSharp()
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var types = Compile(app, Integers, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in Integers)
        {
            using var cpu = new NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (IntegerAccess)type.GetMethod(name)!.CreateDelegate(typeof(IntegerAccess));
                foreach (var index in new[] { -4L, -1L, 0L, 1L, 4L, long.MinValue, 0x4000000000000000L })
                foreach (var bits in new[] { 0L, 1L, 255L, 65535L, (long)uint.MaxValue, long.MinValue, long.MaxValue, -1L })
                {
                    var nativeBytes = Enumerable.Range(0, 128).Select(i => (byte)(i * 37 + 11)).ToArray();
                    BitConverter.GetBytes(bits).CopyTo(nativeBytes, unchecked((int)(64 + index * 4 - 8)));
                    var recoveredBytes = (byte[])nativeBytes.Clone();
                    fixed (byte* original = nativeBytes, output = recoveredBytes)
                        Assert.That(recovered(output + 64, index, bits), Is.EqualTo(native(original + 64, index, bits)), name + " in " + type.Assembly.GetName().Name);
                    Assert.That(recoveredBytes, Is.EqualTo(nativeBytes), name + " must write exactly the native byte range");
                }
            }
        }
    }

    [TestCase("System.Byte")]
    [TestCase("System.Int64")]
    public void PrimitiveReferenceAccessesPreserveEveryNativeScalarWidthInCilAndUnchangedSource(string referentName)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new[]
        {
            ("Load8", "48 0f b6 01 c3"), ("Load16", "48 0f b7 01 c3"),
            ("Load32", "8b 01 c3"), ("Load64", "48 8b 01 c3"),
            ("Signed8", "48 0f be 01 c3"), ("Signed16", "48 0f bf 01 c3"),
            ("Signed32", "48 63 01 c3"),
            ("Store8", "44 88 01 48 0f b6 01 c3"), ("Store16", "66 44 89 01 48 0f b7 01 c3"),
            ("Store32", "44 89 01 8b 01 c3"), ("Store64", "4c 89 01 48 8b 01 c3"),
        };
        var referent = app.AssembliesByName["mscorlib"].GetTypeByFullName(referentName)!;
        var types = Compile(app, fixtures, app.SystemTypes.SystemInt64Type, new ByRefTypeAnalysisContext(referent));
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
            foreach (var type in types)
            {
                ByteReferenceAccess recovered;
                if (referentName == "System.Byte") recovered = type.GetMethod(name)!.CreateDelegate<ByteReferenceAccess>();
                else
                {
                    var read = type.GetMethod(name)!.CreateDelegate<LongReferenceAccess>();
                    recovered = (ref byte pointer, long index, long value) => read(ref Unsafe.As<byte, long>(ref pointer), index, value);
                }
                Assert.Throws<NullReferenceException>(() => recovered(ref Unsafe.NullRef<byte>(), 0, 1));
                foreach (var offset in Enumerable.Range(8, 8))
                foreach (var value in new[] { 0L, 1L, 255L, 65535L, (long)uint.MaxValue, long.MinValue, long.MaxValue, -1L })
                {
                    var original = Enumerable.Range(0, 40).Select(i => (byte)(i * 37 + 11)).ToArray();
                    BitConverter.GetBytes(value).CopyTo(original, offset);
                    var output = (byte[])original.Clone();
                    fixed (byte* pointer = original)
                        Assert.That(recovered(ref output[offset], 0, ~value), Is.EqualTo(native(pointer + offset, 0, ~value)), name);
                    Assert.That(output, Is.EqualTo(original), name + " must preserve bytes outside the native store");
                }
            }
        }
    }

    [Test]
    public void UnusedPointerLoadStillFaultsAtItsOriginalPosition()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var types = Compile(app, [("Unused", "48 8b 44 91 f8 b8 07 00 00 00 c3")], app.SystemTypes.SystemInt64Type);
        foreach (var type in types)
        {
            var recovered = (IntegerAccess)type.GetMethod("Unused")!.CreateDelegate(typeof(IntegerAccess));
            Assert.Throws<NullReferenceException>(() => recovered(null, 2, 0));
            var bytes = new byte[128];
            fixed (byte* pointer = bytes)
                Assert.That(recovered(pointer + 64, 2, 0), Is.EqualTo(7));
        }
    }

    [Test]
    public void IndexedManagedReferencesMatchTheNativeLoadAndStore()
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new[] { ("LoadRef", "8b 04 91 c3"), ("StoreRef", "44 89 04 91 8b 04 91 c3") };
        var types = Compile(app, fixtures, app.SystemTypes.SystemInt64Type, new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
            foreach (var type in types)
            foreach (var index in Enumerable.Range(0, 5))
            foreach (var value in new[] { 0L, -1L, (long)int.MinValue, long.MaxValue })
            {
                int[] original = [int.MinValue, -1, 0, 1, int.MaxValue];
                var output = (int[])original.Clone();
                var recovered = (ReferenceAccess)type.GetMethod(name)!.CreateDelegate(typeof(ReferenceAccess));
                fixed (int* pointer = original)
                    Assert.That(recovered(ref output[0], index, value), Is.EqualTo(native((byte*)pointer, index, value)), name);
                Assert.That(output, Is.EqualTo(original), name);
            }
        }
    }

    [Test]
    public void LockedCompareExchangePreservesAtomicOldValueAndEveryConditionFlag()
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new List<(string Name, string Program)>();
        foreach (var width in new[] { 32, 64 })
        {
            var program = width == 32 ? "48 89 d0 f0 44 0f b1 01" : "48 89 d0 f0 4c 0f b1 01";
            fixtures.Add(("CAS" + width, program + " c3"));
            for (var condition = 0; condition < 16; condition++)
                fixtures.Add(($"Flag{width}_{condition}", program + $" 0f {0x90 + condition:x2} c0 c3"));
        }
        var types = Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (IntegerAccess)type.GetMethod(name)!.CreateDelegate(typeof(IntegerAccess));
                foreach (var old in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue, (long)int.MinValue })
                foreach (var comparand in new[] { 0L, 1L, -1L, (long)uint.MaxValue, long.MinValue, long.MaxValue })
                foreach (var value in new[] { 0L, -1L, long.MaxValue })
                {
                    var original = new byte[128];
                    BitConverter.GetBytes(old).CopyTo(original, 64);
                    var output = (byte[])original.Clone();
                    fixed (byte* nativePointer = original, recoveredPointer = output)
                        Assert.That(recovered(recoveredPointer + 64, comparand, value),
                            Is.EqualTo(native(nativePointer + 64, comparand, value)), name + " in " + type.Assembly.GetName().Name);
                    Assert.That(output, Is.EqualTo(original), name + " exact atomic write width");
                }
            }
        }
    }

    [TestCase(32)]
    [TestCase(64)]
    public void LockedCompareExchangeDoesNotLoseConcurrentUpdates(int width)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = width == 32 ? "48 89 d0 f0 44 0f b1 01 c3" : "48 89 d0 f0 4c 0f b1 01 c3";
        var types = Compile(app, [("CAS", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new NativeProgram(Hex(program));
        var methods = types.Select(t => (IntegerAccess)t.GetMethod("CAS")!.CreateDelegate(typeof(IntegerAccess)))
            .Prepend(Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address));
        var address = Marshal.AllocHGlobal(8);
        try
        {
            foreach (var method in methods)
            {
                Marshal.WriteInt64(address, 0);
                Parallel.For(0, 4, _ =>
                {
                    for (var iteration = 0; iteration < 2000; iteration++)
                    {
                        var spinner = new SpinWait();
                        while (true)
                        {
                            var old = width == 32 ? Volatile.Read(ref *(int*)address) : Volatile.Read(ref *(long*)address);
                            if (method((byte*)address, old, old + 1) == old) break;
                            spinner.SpinOnce();
                        }
                    }
                });
                Assert.That(Marshal.ReadInt64(address), Is.EqualTo(8000));
            }
        }
        finally
        {
            Marshal.FreeHGlobal(address);
        }
    }

    [TestCase(32)]
    [TestCase(64)]
    public void LockedCompareExchangeWorksThroughManagedReferences(int width)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = width == 32 ? "48 89 d0 f0 44 0f b1 01 c3" : "48 89 d0 f0 4c 0f b1 01 c3";
        var element = width == 32 ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type;
        var types = Compile(app, [("CAS", program)], app.SystemTypes.SystemInt64Type, new ByRefTypeAnalysisContext(element));
        using var cpu = new NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
        foreach (var type in types)
        foreach (var old in new[] { 0L, -1L, long.MinValue, long.MaxValue })
        foreach (var comparand in new[] { 0L, -1L, (long)uint.MaxValue, long.MinValue, long.MaxValue })
        {
            if (width == 32)
            {
                var original = unchecked((int)old);
                var output = original;
                var recovered = (ReferenceAccess)type.GetMethod("CAS")!.CreateDelegate(typeof(ReferenceAccess));
                Assert.That(recovered(ref output, comparand, 123), Is.EqualTo(native((byte*)&original, comparand, 123)));
                Assert.That(output, Is.EqualTo(original));
            }
            else
            {
                var original = old;
                var output = original;
                var recovered = (LongReferenceAccess)type.GetMethod("CAS")!.CreateDelegate(typeof(LongReferenceAccess));
                Assert.That(recovered(ref output, comparand, 123), Is.EqualTo(native((byte*)&original, comparand, 123)));
                Assert.That(output, Is.EqualTo(original));
            }
        }
    }

    [TestCase("System.Object")]
    [TestCase("System.String")]
    [TestCase("System.Action")]
    public void ReferenceCompareExchangePreservesNativeIdentity(string typeName)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = app.AssembliesByName["mscorlib"].GetTypeByFullName(typeName)!;
        const string program = "48 89 d0 f0 4c 0f b1 01 c3";
        var types = Compile(app, [("CAS", program)], reference, new ByRefTypeAnalysisContext(reference), reference);
        using var cpu = new NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
        Action firstAction = ActionTarget; Action secondAction = new Action(ActionTarget);
        object?[] objects = typeName switch
        {
            "System.String" => [null, new string('x', 3), new string('x', 3), "other"],
            "System.Action" => [null, firstAction, secondAction, (Action)(() => { })],
            _ => [null, new EqualValue(7), new EqualValue(7), new object()],
        };
        foreach (var type in types)
        {
            var recovered = type.GetMethod("CAS")!;
            for (var old = 0; old < objects.Length; old++)
            for (var comparand = 0; comparand < objects.Length; comparand++)
            for (var value = 0; value < objects.Length; value++)
            {
                long nativeSlot = old;
                var observed = native((byte*)&nativeSlot, comparand, value);
                object?[] arguments = [objects[old], objects[comparand], objects[value]];
                Assert.That(ReferenceEquals(recovered.Invoke(null, arguments), objects[observed]), Is.True);
                Assert.That(ReferenceEquals(arguments[0], objects[nativeSlot]), Is.True,
                    "equal strings, delegates, and Equals overrides are distinct native references");
            }
        }
    }

    [Test]
    public void ReferenceCompareExchangeDoesNotLoseConcurrentUpdates()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = app.SystemTypes.SystemObjectType;
        var types = Compile(app, [("CAS", "48 89 d0 f0 4c 0f b1 01 c3")], reference, new ByRefTypeAnalysisContext(reference), reference);
        foreach (var type in types)
        {
            var exchange = (ObjectExchange)type.GetMethod("CAS")!.CreateDelegate(typeof(ObjectExchange));
            object slot = new EqualValue(0);
            Parallel.For(0, 4, _ =>
            {
                for (var iteration = 0; iteration < 1000; iteration++)
                    while (true)
                    {
                        var old = Volatile.Read(ref slot);
                        var next = new EqualValue(((EqualValue)old).Value + 1);
                        if (ReferenceEquals(exchange(ref slot, old, next), old)) break;
                    }
            });
            Assert.That(((EqualValue)slot).Value, Is.EqualTo(4000));
        }
    }

    [TestCase(32, false)]
    [TestCase(64, false)]
    [TestCase(32, true)]
    [TestCase(64, true)]
    public void LockedOrPreservesMemoryAndEveryDefinedFlagThroughCSharp(int width, bool reference)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var operation = width == 32 ? "f0 44 09 01" : "f0 4c 09 01";
        var fixtures = new List<(string Name, string Program)> { ("Or", operation + " 48 8b 01 c3") };
        for (var condition = 0; condition < 16; condition++)
            fixtures.Add(("Flag" + condition, operation + $" b8 00 00 00 00 0f {0x90 + condition:x2} c0 c3"));
        // A ref int caller reads only four bytes, matching this load's width.
        if (reference && width == 32) fixtures[0] = ("Or", operation + " 8b 01 c3");
        var pointer = reference ? new ByRefTypeAnalysisContext(width == 32 ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type) : null;
        var types = Compile(app, fixtures, app.SystemTypes.SystemInt64Type, pointer);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new NativeProgram(Hex(program));
            var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
            foreach (var type in types)
            foreach (var old in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue, (long)int.MinValue, 0x55aa55aa00000000L })
            foreach (var value in new[] { 0L, 1L, -1L, long.MaxValue, 0x80000000L, 0xffL })
            {
                var original = new byte[32];
                BitConverter.GetBytes(old).CopyTo(original, 8);
                var output = (byte[])original.Clone();
                long actual, expected;
                fixed (byte* before = original, after = output)
                {
                    expected = native(before + 8, 0, value);
                    if (!reference)
                        actual = ((IntegerAccess)type.GetMethod(name)!.CreateDelegate(typeof(IntegerAccess)))(after + 8, 0, value);
                    else if (width == 32)
                        actual = ((ReferenceAccess)type.GetMethod(name)!.CreateDelegate(typeof(ReferenceAccess)))(ref *(int*)(after + 8), 0, value);
                    else
                        actual = ((LongReferenceAccess)type.GetMethod(name)!.CreateDelegate(typeof(LongReferenceAccess)))(ref *(long*)(after + 8), 0, value);
                }
                Assert.That(actual, Is.EqualTo(expected), name + " in " + type.Assembly.GetName().Name);
                Assert.That(output, Is.EqualTo(original), name + " exact atomic write width");
            }
        }
    }

    [TestCase(32)]
    [TestCase(64)]
    public void LockedOrDoesNotLoseConcurrentBits(int width)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = (width == 32 ? "f0 44 09 01" : "f0 4c 09 01") + " 48 8b 01 c3";
        var types = Compile(app, [("Or", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new NativeProgram(Hex(program));
        var methods = types.Select(t => (IntegerAccess)t.GetMethod("Or")!.CreateDelegate(typeof(IntegerAccess)))
            .Prepend(Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address));
        var pointer = Marshal.AllocHGlobal(8);
        try
        {
            foreach (var method in methods)
            for (var round = 0; round < 200; round++)
            {
                Marshal.WriteInt64(pointer, width == 32 ? 0x55aa55aa00000000L : 0);
                Parallel.For(0, 4, worker =>
                {
                    for (var bit = worker; bit < width; bit += 4) method((byte*)pointer, 0, 1L << bit);
                });
                Assert.That(Marshal.ReadInt64(pointer), Is.EqualTo(width == 32 ? 0x55aa55aaffffffffL : -1L));
            }
        }
        finally { Marshal.FreeHGlobal(pointer); }
    }

    [Test]
    public void FullFencePreservesComparisonFlagsAndCSharpCompilation()
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        const string program = "4c 39 c2 0f ae f0 b8 00 00 00 00 0f 92 c0 c3";
        var types = Compile(app, [("Fence", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (IntegerAccess)type.GetMethod("Fence")!.CreateDelegate(typeof(IntegerAccess));
            foreach (var left in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
            foreach (var right in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
                Assert.That(recovered(null, left, right), Is.EqualTo(native(null, left, right)));
        }
    }

    [TestCase(32)]
    [TestCase(64)]
    public void APrivateStackOrOfZeroKeepsItsConditionalFenceInCSharp(int width)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program = width == 32 ? "48 83 ec 28 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 c4 28 c3"
            : "48 83 ec 28 48 85 d2 75 06 f0 48 83 0c 24 00 4c 89 c0 48 83 c4 28 c3";
        var types = Compile(app, [("StackFence", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new NativeProgram(Hex(program));
        var native = Marshal.GetDelegateForFunctionPointer<IntegerAccess>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (IntegerAccess)type.GetMethod("StackFence")!.CreateDelegate(typeof(IntegerAccess));
            foreach (var condition in new[] { 0L, 1L, -1L, long.MinValue })
            foreach (var value in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
                Assert.That(recovered(null, condition, value), Is.EqualTo(native(null, condition, value)));
        }
    }

    [TestCase("48 83 ec 28 f0 83 0c 24 00 0f 94 c0 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 48 8b c4 f0 83 0c 24 00 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 01 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 48 83 4c 24 24 00 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 48 8b e1 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 e8 00 00 00 00 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 9f 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 65 f0 83 0c 24 00 48 83 c4 28 c3")]
    [TestCase("90 48 83 ec 28 f0 83 0c 24 00 48 85 c0 75 ef 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 48 85 c0 ff e0 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 48 85 c0 e9 00 10 00 00 48 83 c4 28 c3")]
    public void UnprovenStackOperationsAndObservedFlagsCannotBecomePureFences(string program)
    {
        var bytes = Hex(program);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var body = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        Assert.That(X86StackBarrierRecovery.Find(body), Is.Empty);
    }

    [TestCase("48 83 ec 28 f0 83 0c 24 00 8a 44 24 03 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 c6 44 24 03 01 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 48 8d 0c 24 f0 83 0c 24 00 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 8b 44 24 fe 48 83 c4 28 c3")]
    public void StackZeroOrDoesNotEraseOtherReadsWritesOrAddresses(string program)
    {
        var bytes = Hex(program);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var body = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        var before = body.ToArray();
        Assert.That(X86StackBarrierRecovery.Find(body), Has.Count.EqualTo(1));
        Assert.That(body, Is.EqualTo(before), "only the validated zero OR is selected for lowering; other accesses are retained");
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AtomicOrCannotTreatManagedReferencesAsIntegerStorage(bool pointer)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        TypeAnalysisContext storage = pointer ? new PointerTypeAnalysisContext(app.SystemTypes.SystemObjectType)
            : new ByRefTypeAnalysisContext(app.SystemTypes.SystemObjectType);
        Assert.That(() => Compile(app, [("Or", "f0 4c 09 01 48 8b 01 c3")], app.SystemTypes.SystemInt64Type, storage),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("atomic OR integer storage"));
    }

    [TestCase("f0 80 09 01 c3")]
    [TestCase("f0 66 83 09 01 c3")]
    [TestCase("f0 48 31 01 c3")]
    [TestCase("f0 48 01 01 c3")]
    [TestCase("f0 44 0f b0 01 c3")]
    [TestCase("f0 66 44 0f b1 01 c3")]
    public void UnsupportedAtomicWidthsCannotBecomeOrdinaryStores(string program)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Unsupported", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Static, []);
        var bytes = Hex(program);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var isil = new X86InstructionSet().ConvertMethodInstructions(context, native);
        Assert.That(isil.Any(i => i.OpCode == OpCode.NotImplemented), Is.True);
        Assert.That(isil.Any(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand, ..] }), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FloatingPointerAccessesPreserveOriginalBits(bool single)
    {
        RequireNativeHost();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var prefix = single ? "f3" : "f2";
        var fixtures = new[]
        {
            ("Load", prefix + " 0f 10 44 91 f8 c3"),
            ("Store", prefix + " 0f 11 54 91 f8 " + prefix + " 0f 10 44 91 f8 c3"),
        };
        var types = Compile(app, fixtures, single ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new NativeProgram(Hex(program), true);
            foreach (var type in types)
            foreach (var index in new[] { -3, 0, 3 })
            foreach (var bits in new[] { 0UL, 0x8000000000000000UL, 0x7ff8000000000042UL, 0xfff0000000000000UL, 0x1234567880000000UL, ulong.MaxValue })
            {
                var nativeBytes = Enumerable.Range(0, 128).Select(i => (byte)(i * 37 + 11)).ToArray();
                BitConverter.GetBytes(bits).CopyTo(nativeBytes, 64 + index * 4 - 8);
                var recoveredBytes = (byte[])nativeBytes.Clone();
                fixed (byte* original = nativeBytes, output = recoveredBytes)
                {
                    if (single)
                    {
                        var native = Marshal.GetDelegateForFunctionPointer<SingleAccess>(cpu.Address);
                        var recovered = (SingleAccess)type.GetMethod(name)!.CreateDelegate(typeof(SingleAccess));
                        var value = BitConverter.Int32BitsToSingle(unchecked((int)bits));
                        Assert.That(BitConverter.SingleToInt32Bits(recovered(output + 64, index, value)),
                            Is.EqualTo(BitConverter.SingleToInt32Bits(native(original + 64, index, value))), name);
                    }
                    else
                    {
                        var native = Marshal.GetDelegateForFunctionPointer<DoubleAccess>(cpu.Address);
                        var recovered = (DoubleAccess)type.GetMethod(name)!.CreateDelegate(typeof(DoubleAccess));
                        var value = BitConverter.Int64BitsToDouble(unchecked((long)bits));
                        Assert.That(BitConverter.DoubleToInt64Bits(recovered(output + 64, index, value)),
                            Is.EqualTo(BitConverter.DoubleToInt64Bits(native(original + 64, index, value))), name);
                    }
                }
                Assert.That(recoveredBytes, Is.EqualTo(nativeBytes), name);
            }
        }
    }

    internal static Type[] Compile(ApplicationAnalysisContext app, IEnumerable<(string Name, string Program)> fixtures, TypeAnalysisContext valueType,
        TypeAnalysisContext? pointerType = null, TypeAnalysisContext? comparandType = null, bool foldConstants = false, bool recoverIntegerSlices = false,
        bool analyzeStack = false)
    {
        var assembly = new AssemblyDefinition("Pointers" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Pointers", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var pointer = pointerType ?? new PointerTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!);
        var comparand = comparandType ?? app.SystemTypes.SystemInt64Type;
        foreach (var (name, program) in fixtures)
        {
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, name, valueType,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
                [pointer, comparand, valueType]);
            if (analyzeStack) context.RawBytes = new BinarySlice(Hex(program));
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(Hex(program)));
            var native = new List<Iced.Intel.Instruction>();
            while (decoder.IP < (ulong)Hex(program).Length) native.Add(decoder.Decode());
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            if (analyzeStack || name.Contains("StackFence", StringComparison.Ordinal)) StackAnalyzer.Analyze(context);
            if (recoverIntegerSlices) context.ControlFlowGraph.RemoveUnreachableBlocks();
            context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            context.ParameterOperands = [new Register(null, "rcx"), new Register(null, "rdx"), new Register(null, valueType.FullName is "System.Single" or "System.Double" ? "xmm2" : "r8")];
            SsaForm.Build(context); LocalVariables.CreateAll(context);
            if (recoverIntegerSlices) IntegerSliceRecovery.Run(context.ControlFlowGraph);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
            LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
            if (foldConstants) BooleanFlagSimplifier.Run(context);
            SsaSimplifier.Run(context);
            if (foldConstants)
                for (var iteration = 0; iteration < 8 && ConstantFolder.Run(context); iteration++)
                    SsaSimplifier.Run(context);
            if (recoverIntegerSlices) { IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context); }
            SsaForm.Remove(context); Simplifier.Simplify(context);
            if (name.StartsWith("Signed", StringComparison.Ordinal))
            {
                var memory = context.ControlFlowGraph!.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>().Single();
                Assert.That(memory.SignExtend, Is.True, name + " must retain its native sign extension");
                Assert.That(memory.WidthBits, Is.GreaterThan(0), name + " must retain its native width");
                Assert.That(memory.ClearUpper32, Is.EqualTo(name.EndsWith("To32", StringComparison.Ordinal)), name + " must retain the destination register width");
            }
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(valueType.ToTypeSignature(), [pointer.ToTypeSignature(), comparand.ToTypeSignature(), valueType.ToTypeSignature()]));
            type.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            if (name == "Fence" || name.Contains("StackFence", StringComparison.Ordinal))
                Assert.That(method.CilMethodBody!.Instructions.Any(i => i.Operand is IMethodDescriptor { Name: var target } && target == "MemoryBarrier"), Is.True,
                    "a full fence has an effect even when it has no result");
            if (name == "StackFence")
            {
                Assert.That(context.ControlFlowGraph!.Instructions.Count(i => i.OpCode == OpCode.MemoryBarrier), Is.EqualTo(1));
                Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ConditionalJump), Is.True,
                    "the native bypass still skips the fence");
            }
            if (name == "Signed8")
                Assert.That(method.CilMethodBody!.Instructions.Any(i => i.OpCode == AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldind_I1), Is.True,
                    string.Join(Environment.NewLine, method.CilMethodBody.Instructions));
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty,
                name + (recoverIntegerSlices ? Environment.NewLine + string.Join(Environment.NewLine, context.ControlFlowGraph!.Instructions) : ""));
        }
        // The production source pipeline ships this dependency alongside
        // rewritten ref-local initializers. Keep the isolated fixture whole.
        var referenceStorage = new TypeDefinition("Cpp2ILInjected", "NativeReferenceStorage",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(referenceStorage);
        CSharpMetadataRestorer.RestoreNullReferenceApi(referenceStorage, []);
        using var managed = new MemoryStream();
        assembly.WriteManifest(managed);
        var bytes = managed.ToArray();
        var direct = System.Reflection.Assembly.Load(bytes).GetType("Tests.Pointers")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var decompiler = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false });
        decompiler.AstTransforms.Add(new RecoveredRefLocalInitializers());
        var source = decompiler.DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("PointerSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream();
        var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        return [direct, System.Reflection.Assembly.Load(output.ToArray()).GetType("Tests.Pointers")!];
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long IntegerAccess(byte* pointer, long index, long value);
    private delegate long ReferenceAccess(ref int pointer, long index, long value);
    private delegate long ByteReferenceAccess(ref byte pointer, long index, long value);
    private delegate long LongReferenceAccess(ref long pointer, long index, long value);
    private delegate object ObjectExchange(ref object pointer, object comparand, object value);
    private static void ActionTarget() { }
    private sealed class EqualValue(int value)
    {
        public int Value { get; } = value;
        public override bool Equals(object? obj) => obj is EqualValue other && other.Value == Value;
        public override int GetHashCode() => Value;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float SingleAccess(byte* pointer, long index, float value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double DoubleAccess(byte* pointer, long index, double value);
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNativeHost()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native differential tests require an x64 Linux or Windows host.");
    }

    internal sealed class NativeProgram : IDisposable
    {
        public IntPtr Address { get; }
        public IntPtr CodeAddress { get; }
        private readonly int allocationSize;
        public NativeProgram(byte[] program, bool floating = false, int writableDataSize = 0, bool fourIntegerArguments = false)
        {
            var prefix = OperatingSystem.IsWindows() ? Array.Empty<byte>()
                : fourIntegerArguments ? Hex("49 89 c9 49 89 d0 48 89 f9 48 89 f2")
                : floating ? Hex("0f 28 d0 48 89 f9 48 89 f2") : Hex("49 89 d0 48 89 f9 48 89 f2");
            var code = prefix.Concat(program).ToArray();
            allocationSize = checked(4096 + ((writableDataSize + 4095) / 4096) * 4096);
            Address = OperatingSystem.IsWindows() ? VirtualAlloc(IntPtr.Zero, (nuint)allocationSize, 0x3000, 0x04)
                : mmap(IntPtr.Zero, (nuint)allocationSize, 3, 0x22, -1, IntPtr.Zero);
            if (Address == IntPtr.Zero || Address == (IntPtr)(-1)) throw new InvalidOperationException("Native allocation failed");
            CodeAddress = Address + prefix.Length;
            Marshal.Copy(code, 0, Address, code.Length);
            if (!(OperatingSystem.IsWindows() ? VirtualProtect(Address, 4096, 0x20, out _) : mprotect(Address, 4096, 5) == 0))
                throw new InvalidOperationException("Native code protection failed");
        }
        public void Dispose()
        {
            if (OperatingSystem.IsWindows()) VirtualFree(Address, 0, 0x8000);
            else munmap(Address, (nuint)allocationSize);
        }
        [DllImport("libc")] private static extern IntPtr mmap(IntPtr address, nuint length, int protection, int flags, int descriptor, IntPtr offset);
        [DllImport("libc")] private static extern int mprotect(IntPtr address, nuint length, int protection);
        [DllImport("libc")] private static extern int munmap(IntPtr address, nuint length);
        [DllImport("kernel32.dll")] private static extern IntPtr VirtualAlloc(IntPtr address, nuint size, uint allocation, uint protection);
        [DllImport("kernel32.dll")] private static extern bool VirtualProtect(IntPtr address, nuint size, uint protection, out uint oldProtection);
        [DllImport("kernel32.dll")] private static extern bool VirtualFree(IntPtr address, nuint size, uint freeType);
    }
}
