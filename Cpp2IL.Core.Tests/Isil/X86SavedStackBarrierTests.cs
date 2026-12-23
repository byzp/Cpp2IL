using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.OutputFormats;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86SavedStackBarrierTests
{
    [TestCase("53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 c4 20 5b c3", 1)]
    [TestCase("53 55 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 c4 20 5d 5b c3", 1)]
    [TestCase("48 89 74 24 08 53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 8b 74 24 30 48 83 c4 20 5b c3", 1)]
    [TestCase("53 48 83 ec 20 48 85 d2 75 0a f0 83 0c 24 00 f0 83 0c 24 00 4c 89 c0 48 83 c4 20 5b c3", 2)]
    [TestCase("53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 fa 00 48 8d 64 24 20 5b c3", 1)]
    [TestCase("53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 fa 00 4c 8d 5c 24 20 49 8b e3 5b c3", 1)]
    [TestCase("48 89 74 24 08 53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 fa 00 4c 8d 5c 24 20 49 8b 73 10 49 8b e3 5b c3", 1)]
    public void SavedRegisterFramesKeepConditionalFencesAndNativeReturnBitsInUnchangedCSharp(string program, int fences)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var body = Decode(program);
        Assert.That(X86StackBarrierRecovery.Find(body).Count, Is.EqualTo(fences));
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var types = X86PointerMemoryTests.Compile(app, [("SavedStackFence", program)], app.SystemTypes.SystemInt64Type);
        // Supply the caller's Windows shadow space even on a SysV host, so the
        // real prologue's above-RSP register save writes valid caller storage.
        var wrapper = "48 83 ec 28 e8 05 00 00 00 48 83 c4 28 c3 ";
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(wrapper + program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (NativeCall)type.GetMethod("SavedStackFence")!.CreateDelegate(typeof(NativeCall));
            foreach (var condition in new[] { 0L, 1L, -1L, long.MinValue })
            foreach (var value in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
                Assert.That(recovered(null, condition, value), Is.EqualTo(native(null, condition, value)));
        }
    }

    [TestCase("4c 8d 5c 24 18 49 8b e3 5b c3")]
    [TestCase("4c 8d 5c 24 20 45 33 db 49 8b e3 5b c3")]
    [TestCase("4c 8d 5c 24 20 49 8b 73 fc 49 8b e3 5b c3")]
    [TestCase("4c 8d 5c 24 20 4c 89 d8 49 8b e3 5b c3")]
    [TestCase("4c 8d 5c 24 20 e8 00 10 00 00 49 8b e3 5b c3")]
    [TestCase("4c 8d 5c 24 20 49 8b e3 5d c3")]
    [TestCase("4c 8d 5c 24 20 49 8b e3 5b ff e0")]
    [TestCase("48 8d 64 24 18 5b c3")]
    [TestCase("4c 8d 5c 24 20 49 8b e3 c3")]
    public void IncompleteEscapedOrOverwrittenEpilogueAddressesDoNotProvePrivateStorage(string epilogue)
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 f0 83 0c 24 00 48 83 fa 00 " + epilogue)), Is.Empty);

    [TestCase("48 8d 64 24 20 5b c3")]
    [TestCase("4c 8d 5c 24 20 49 8b e3 5b c3")]
    [TestCase("48 85 d2 4c 8d 5c 24 20 49 8b e3 5b c3")]
    public void AddressRestorationDoesNotEraseLiveReturnFlags(string epilogue)
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 f0 83 0c 24 00 " + epilogue)), Is.Empty);

    [Test]
    public void ABranchCannotEnterAfterTheEpilogueAddressDefinition()
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 f0 83 0c 24 00 48 83 fa 00 75 05 4c 8d 5c 24 20 49 8b e3 5b c3")), Is.Empty);

    [TestCase("44 88 44 24 18", "0f b6 44 24 40", 8)]
    [TestCase("66 44 89 44 24 18", "0f b7 44 24 40", 16)]
    [TestCase("44 89 44 24 18", "8b 44 24 40", 32)]
    [TestCase("4c 89 44 24 18", "48 8b 44 24 40", 64)]
    public void ParameterHomeStoresKeepWidthsValuesAndConditionalFencesInUnchangedCSharp(string store, string load, int bits)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var program = "48 89 5c 24 08 89 54 24 10 " + store
            + " 53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 45 33 c0 "
            + load + " 48 83 c4 20 5b c3";
        Assert.That(X86StackBarrierRecovery.Find(Decode(program)), Has.Count.EqualTo(1));
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var types = X86PointerMemoryTests.Compile(app, [("ParameterHomeStackFence", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("48 83 ec 28 e8 05 00 00 00 48 83 c4 28 c3 " + program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (NativeCall)type.GetMethod("ParameterHomeStackFence")!.CreateDelegate(typeof(NativeCall));
            foreach (var condition in new[] { 0L, 1L, -1L, long.MinValue })
            foreach (var value in new[] { 0L, 1L, -1L, 0x123456789abcdefL, long.MinValue, long.MaxValue })
            {
                var expected = bits == 64 ? value : (long)((ulong)value & ((1UL << bits) - 1));
                Assert.That(native(null, condition, value), Is.EqualTo(expected));
                Assert.That(recovered(null, condition, value), Is.EqualTo(expected));
            }
        }
    }

    [TestCase("48 89 4c 24 08")]
    [TestCase("48 89 54 24 10")]
    [TestCase("4c 89 44 24 18")]
    [TestCase("4c 89 4c 24 20")]
    public void WindowsIntegerArgumentHomesCanPrecedeTheFixedFrame(string store)
        => Assert.That(X86StackBarrierRecovery.Find(Decode(store + " 48 83 ec 28 f0 83 0c 24 00 48 83 c4 28 c3")), Has.Count.EqualTo(1));

    [Test]
    public void ExistingUnalignedNonvolatileShadowSavesStillEstablishTheFixedFrame()
        => Assert.That(X86StackBarrierRecovery.Find(Decode("48 89 5c 24 09 48 83 ec 28 f0 83 0c 24 00 48 83 c4 28 c3")), Has.Count.EqualTo(1));

    [TestCase("48 89 4c 24 00")]
    [TestCase("48 89 4c 24 28")]
    [TestCase("48 89 4c 24 09")]
    [TestCase("65 48 89 4c 24 08")]
    [TestCase("48 89 44 24 08")]
    [TestCase("89 5c 24 08")]
    [TestCase("48 89 64 24 08")]
    [TestCase("48 89 4c 14 08")]
    public void UnprovenHomeStoresCannotEstablishAPrivateFrame(string store)
        => Assert.That(X86StackBarrierRecovery.Find(Decode(store + " 48 83 ec 28 f0 83 0c 24 00 48 83 c4 28 c3")), Is.Empty);

    [TestCase("48 0f be 44 24 40", 8, false)]
    [TestCase("0f be 44 24 40", 8, true)]
    [TestCase("48 0f bf 44 24 40", 16, false)]
    [TestCase("0f bf 44 24 40", 16, true)]
    [TestCase("48 63 44 24 40", 32, false)]
    public void SignedStackLoadsKeepTheirSignAndDwordRegisterZeroExtension(string load, int bits, bool clearUpper)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var program = "4c 89 44 24 18 53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 "
            + load + " 48 83 c4 20 5b c3";
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var types = X86PointerMemoryTests.Compile(app, [("HomeSignedStackFence", program)], app.SystemTypes.SystemInt64Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("48 83 ec 28 e8 05 00 00 00 48 83 c4 28 c3 " + program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (NativeCall)type.GetMethod("HomeSignedStackFence")!.CreateDelegate(typeof(NativeCall));
            foreach (var condition in new[] { 0L, 1L, -1L })
            foreach (var value in new[] { 0L, 1L, -1L, 0x80L, 0x8000L, 0x80000000L, 0x123456789abcdefL, long.MinValue, long.MaxValue })
            {
                var expected = value << (64 - bits) >> (64 - bits);
                if (clearUpper) expected = (uint)expected;
                Assert.That(native(null, condition, value), Is.EqualTo(expected));
                Assert.That(recovered(null, condition, value), Is.EqualTo(expected));
            }
        }
    }

    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b e9 00 10 00 00", 1)]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b c3", 1)]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 8b 44 24 30 48 83 c4 20 5b c3", 1)]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b ff e0", 1)]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b 41 ff a0 c8 01 00 00", 1)]
    public void CompleteReturnAndTailcallEpiloguesProveThePrivateFrame(string program, int fences)
        => Assert.That(X86StackBarrierRecovery.Find(Decode(program)).Count, Is.EqualTo(fences));

    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 0f 94 c0 48 83 c4 20 5b c3")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5d c3")]
    [TestCase("53 55 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b 5d c3")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 18 5b c3")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 ec 08 48 83 c4 20 5b c3")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 ff e0")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 18 5b ff e0")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b ff e4")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b ff 24 24")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 e9 00 10 00 00 48 83 c4 20 5b c3")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 85 c0 75 f1 48 83 c4 20 5b c3")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 85 c0 75 04 48 83 c4 20 5b c3")]
    [TestCase("53 48 83 ec 20 f0 83 0c 24 00 48 85 c0 75 05 48 83 c4 20 5b c3")]
    [TestCase("53 48 89 74 24 08 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b c3")]
    [TestCase("53 48 83 ec 20 f2 f0 83 0c 24 00 48 83 c4 20 5b c3")]
    [TestCase("53 48 83 ec 20 f3 f0 83 0c 24 00 48 83 c4 20 5b c3")]
    public void LiveFlagsAndPartiallyRestoredFramesRemainNative(string program)
        => Assert.That(X86StackBarrierRecovery.Find(Decode(program)), Is.Empty);

    [TestCase("8b 44 24 02")]
    [TestCase("48 8d 0c 24")]
    public void ObservingTheOriginalStackWordDoesNotChangeZeroOrIntoAValueWrite(string use)
        => Assert.That(X86StackBarrierRecovery.Find(Decode("53 48 83 ec 20 f0 83 0c 24 00 " + use + " 48 83 c4 20 5b c3")),
            Has.Count.EqualTo(1));

    [TestCase("48 89 5c 24 10 48 89 74 24 20 57 41 56 41 57 48 83 ec 40 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 fa 00 4c 8d 5c 24 40 49 8b 5b 28 49 8b 73 38 49 8b e3 41 5f 41 5e 5f c3", 1)]
    [TestCase("48 89 6c 24 10 48 89 74 24 18 57 48 83 ec 40 0f 29 74 24 30 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 fa 00 4c 8d 5c 24 40 49 8b 6b 18 49 8b 73 20 0f 28 74 24 30 49 8b e3 5f c3", 1)]
    [TestCase("48 89 e0 48 89 58 10 48 89 70 20 57 48 83 ec 40 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 83 fa 00 4c 8d 5c 24 40 49 8b 5b 18 49 8b 73 28 49 8b e3 5f c3", 1)]
    [TestCase("48 89 5c 24 18 55 48 8d 6c 24 e0 48 83 ec 40 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 8b 5c 24 60 48 83 c4 40 5d c3", 1)]
    [TestCase("48 89 5c 24 18 55 48 89 e5 48 83 ec 40 48 85 d2 75 05 f0 83 0c 24 00 4c 89 c0 48 8b 5c 24 60 48 83 c4 40 5d c3", 1)]
    public void MsvcPrologueAliasesFramePointersAndR11SavedRestoresProveThePrivateFrame(string program, int fences)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var body = Decode(program);
        var normalized = X86StackFrameRecovery.Normalize(body, [], [], null, true).Native;
        Assert.That(X86StackBarrierRecovery.Find(normalized).Count, Is.EqualTo(fences));
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var types = X86PointerMemoryTests.Compile(app, [("MsvcPrologueStackFence", program)], app.SystemTypes.SystemInt64Type);
        var wrapper = "48 83 ec 28 e8 05 00 00 00 48 83 c4 28 c3 ";
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(wrapper + program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (NativeCall)type.GetMethod("MsvcPrologueStackFence")!.CreateDelegate(typeof(NativeCall));
            foreach (var condition in new[] { 0L, 1L, -1L, long.MinValue })
            foreach (var value in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
                Assert.That(recovered(null, condition, value), Is.EqualTo(native(null, condition, value)));
        }
    }

    [TestCase("48 89 5c 24 10 57 48 83 ec 40 f0 83 0c 24 00 48 83 fa 00 4c 8d 5c 24 40 49 8b 5b 30 49 8b e3 5f c3")]
    [TestCase("57 48 83 ec 40 f0 83 0c 24 00 48 83 fa 00 4c 8d 5c 24 40 0f 28 74 24 38 49 8b e3 5f c3")]
    [TestCase("57 48 83 ec 40 f0 83 0c 24 00 48 83 fa 00 4c 8d 5c 24 40 0f 28 04 24 49 8b e3 5f c3")]
    [TestCase("48 89 58 10 57 48 83 ec 40 f0 83 0c 24 00 48 83 c4 40 5f c3")]
    [TestCase("53 48 8d 6c 24 e0 48 83 ec 40 f0 83 0c 24 00 48 83 c4 40 5b c3")]
    public void InvalidMsvcPrologueOrR11EpilogueRestoresDoNotProvePrivateStorage(string program)
        => Assert.That(X86StackBarrierRecovery.Find(Decode(program)), Is.Empty);

    [TestCase(false)]
    [TestCase(true)]
    public void CompleteIndirectTailcallsKeepPrivateFencesAndNativeReturnBits(bool virtualTarget)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        // Both targets really return through the original caller's return address.
        var targetCode = Hex("4c 89 c0 c3");
        using var target = new X86PointerMemoryTests.NativeProgram(targetCode);
        var table = (nint*)Marshal.AllocHGlobal(sizeof(nint)); *table = target.CodeAddress;
        try
        {
            var program = "53 48 83 ec 20 48 85 d2 75 05 f0 83 0c 24 00 48 83 c4 20 5b "
                + (virtualTarget ? "ff 21" : "ff e1");
            Assert.That(X86StackBarrierRecovery.Find(Decode(program)), Has.Count.EqualTo(1));
            var wrapper = "48 83 ec 28 e8 05 00 00 00 48 83 c4 28 c3 ";
            using var original = new X86PointerMemoryTests.NativeProgram(Hex(wrapper + program));
            var bytes = Hex(program); Hex("0f ae f0 90 90").CopyTo(bytes, 10); // same-width mfence + padding
            using var changed = new X86PointerMemoryTests.NativeProgram(Hex(wrapper).Concat(bytes).ToArray());
            var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(original.Address);
            var recovered = Marshal.GetDelegateForFunctionPointer<NativeCall>(changed.Address);
            foreach (var condition in new[] { 0L, 1L, -1L })
            foreach (var value in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
            {
                var address = virtualTarget ? (byte*)table : (byte*)target.CodeAddress;
                Assert.That(recovered(address, condition, value), Is.EqualTo(native(address, condition, value)));
                Assert.That(recovered(address, condition, value), Is.EqualTo(value));
            }
        }
        finally { Marshal.FreeHGlobal((nint)table); }
    }

    [Test]
    public void ShrinkWrapPrologueRecursiveCallInterleavedR11SetupAndWindowsIndirectCallProveFences()
    {
        // 1. Shrink-wrapped early-exit prologue: test dl, dl; je ret; push rbx; sub rsp, 20h; lock or [rsp], 0; add rsp, 20h; pop rbx; ret
        // 0: 84 d2 (2)
        // 2: 74 0f (2) -> jumps to 4 + 15 = 19 (ret)
        // 4: 53 (1)
        // 5: 48 83 ec 20 (4)
        // 9: f0 83 0c 24 00 (5)
        // 14: 48 83 c4 20 (4)
        // 18: 5b (1)
        // 19: c3 (1)
        Assert.That(X86StackBarrierRecovery.Find(Decode("84 d2 74 0f 53 48 83 ec 20 f0 83 0c 24 00 48 83 c4 20 5b c3")), Has.Count.EqualTo(1));

        // 2. Recursive self-call (call entry IP 0):
        // 0: 53 (1); 1: 48 83 ec 20 (4); 5: f0 83 0c 24 00 (5); 10: 85 d2 (2); 12: 74 05 (2 -> 19);
        // 14: e8 ed ff ff ff (5, target = 19 - 19 = 0); 19: 48 83 c4 20 (4); 23: 5b (1); 24: c3 (1)
        var recBody = Decode("53 48 83 ec 20 f0 83 0c 24 00 85 d2 74 05 e8 ed ff ff ff 48 83 c4 20 5b c3");
        var recMap = recBody.ToDictionary(i => i.IP, i => i);
        var recFlags = new X86FlagInputs(ip => recMap.TryGetValue(ip, out var ins) ? ins : null);
        Assert.That(X86StackBarrierRecovery.FindWithCalls(recBody, recFlags), Has.Count.EqualTo(1));

        // 3. Interleaved non-RSP/non-R11 return-value setup inside lea r11 epilogue:
        // push rbx; sub rsp, 20h; lock or [rsp], 0; cmp rdx, 0; lea r11, [rsp+20h]; mov rax, rdi; mov rbx, [r11+10h]; mov rsp, r11; pop rbx; ret
        Assert.That(X86StackBarrierRecovery.Find(
            Decode("53 48 83 ec 20 f0 83 0c 24 00 48 83 fa 00 4c 8d 5c 24 20 48 89 f8 49 8b 5b 10 49 8b e3 5b c3")),
            Has.Count.EqualTo(1));

        // 4. Windows x64 ABI IndirectCall after lock or [rsp], 0 + test (AF live), then post-call add rsp, 20h kills AF:
        // push rbx; sub rsp, 20h; lock or [rsp], 0; test rdx, rdx; call rax; add rsp, 20h; pop rbx; ret
        var icallBody = Decode("53 48 83 ec 20 f0 83 0c 24 00 48 85 d2 ff d0 48 83 c4 20 5b c3");
        var icallMap = icallBody.ToDictionary(i => i.IP, i => i);
        var icallFlags = new X86FlagInputs(ip => icallMap.TryGetValue(ip, out var ins) ? ins : null);
        Assert.That(X86StackBarrierRecovery.FindWithCalls(icallBody, icallFlags, windowsAbi: true), Has.Count.EqualTo(1));
        Assert.That(X86StackBarrierRecovery.Find(icallBody), Is.Empty, "raw Find without flagInputs remains conservative");
    }

    private static List<Instruction> Decode(string program)
    {
        var bytes = Hex(program);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var result = new List<Instruction>();
        while (decoder.IP < (ulong)bytes.Length) result.Add(decoder.Decode());
        return result;
    }
    private static byte[] Hex(string program) => Convert.FromHexString(program.Replace(" ", ""));
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeCall(byte* pointer, long condition, long value);
}
