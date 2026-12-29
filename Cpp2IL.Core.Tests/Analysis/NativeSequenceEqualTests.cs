using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeSequenceEqualTests
{
    [Test]
    public void ComparisonProofRequiresEveryOpcodeOperandAndInternalBranch()
    {
        var original = NativeSequenceEqualProof.Template();
        Assert.That(NativeSequenceEqualProof.MatchesCode(original), Is.True);
        Assert.That(NativeSequenceEqualProof.MatchesCode(original[..^1]), Is.False);
        Assert.That(NativeSequenceEqualProof.MatchesCode(original.Concat(new byte[] { 0x90 }).ToArray()), Is.False);
        int[] external = [0x0a, 0x1d, 0x22, 0x2d, 0xb3, 0xc8, 0xe3, 0xf9];
        for (var index = 0; index < original.Length; index++)
        {
            var changed = (byte[])original.Clone(); changed[index] ^= 0x80;
            Assert.That(NativeSequenceEqualProof.MatchesCode(changed), Is.EqualTo(external.Any(offset => index >= offset && index < offset + 4)));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public unsafe void CompleteNativeComparisonAndRecompiledSourceKeepEveryByteAndAlias(bool cold)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var assembly = new AssemblyDefinition("SequenceComparison" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("SequenceComparison.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        NativeSequenceEqualEmitter.Prepare(module);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(image);
        var methods = new[] { image, rebuilt }.Select(bytes => System.Reflection.Assembly.Load(bytes)
            .GetType("Cpp2ILInjected.NativeSequenceComparison")!.GetMethod("SequenceEqual")!.CreateDelegate<ManagedCompare>()).ToArray();
        const int entry = 0x40;
        var nativeBytes = new byte[0x240];
        // Reserve the Windows home area before entering the original callee.
        Convert.FromHexString("4883ec28e8370000004883c428c3").CopyTo(nativeBytes, 0);
        NativeSequenceEqualProof.Template().CopyTo(nativeBytes, entry);
        // Relocate only external runtime storage and calls. The comparison,
        // its branches and read widths are the original native instructions.
        foreach (var offset in new[] { 0x0a, 0x2d }) Patch(offset, 0x1000);
        foreach (var offset in new[] { 0x1d, 0xb3, 0xe3 }) Patch(offset, 0x1008);
        Patch(0x22, 0x200); Patch(0xc8, 0x220); Patch(0xf9, 0x220);
        nativeBytes[0x200] = 0xc3;
        Convert.FromHexString("c781e000000001000000c3").CopyTo(nativeBytes, 0x220);
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes, writableDataSize: 512);
        var classStorage = cpu.CodeAddress + 0x1010;
        Marshal.WriteInt64(cpu.CodeAddress + 0x1008, classStorage.ToInt64());
        var native = Marshal.GetDelegateForFunctionPointer<NativeCompare>(cpu.Address);
        byte[] left = Enumerable.Range(0, 272).Select(index => (byte)(index * 37 + 11)).ToArray();
        byte[] right = (byte[])left.Clone();
        int[] lengths = [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255];
        foreach (var start in new[] { 0, 1, 7 })
        foreach (var length in lengths)
        {
            Check(-1);
            foreach (var mismatch in Enumerable.Range(0, length)) Check(mismatch);
            void Check(int mismatch)
            {
                left.CopyTo(right, 0);
                if (mismatch >= 0) right[start + mismatch] ^= 0x80;
                var beforeLeft = (byte[])left.Clone(); var beforeRight = (byte[])right.Clone();
                Marshal.WriteByte(cpu.CodeAddress + 0x1000, cold ? (byte)0 : (byte)1);
                Marshal.WriteInt32(classStorage, 0xe0, cold ? 0 : 1);
                fixed (byte* first = &left[start]) fixed (byte* second = &right[start])
                {
                    var expected = native(first, second, (ulong)length) != 0;
                    Assert.That(expected, Is.EqualTo(mismatch < 0));
                    foreach (var method in methods)
                        Assert.That(method(ref left[start], ref right[start], (ulong)length), Is.EqualTo(expected));
                    Assert.That(native(first, first, (ulong)length), Is.EqualTo((byte)1));
                    foreach (var method in methods) Assert.That(method(ref left[start], ref left[start], (ulong)length), Is.True);
                }
                Assert.That(left, Is.EqualTo(beforeLeft)); Assert.That(right, Is.EqualTo(beforeRight));
            }
        }
        Assert.That(native(null, null, ulong.MaxValue), Is.EqualTo((byte)1));
        Assert.That(native(null, (byte*)1, 0), Is.EqualTo((byte)1));
        foreach (var method in methods)
        {
            ref var empty = ref System.Runtime.CompilerServices.Unsafe.NullRef<byte>();
            Assert.That(method(ref empty, ref empty, ulong.MaxValue), Is.True);
            Assert.That(method(ref empty, ref left[0], 0), Is.True);
        }
        var overlapping = Enumerable.Range(0, 272).Select(index => (byte)(index % 7)).ToArray();
        foreach (var offset in new[] { 1, 7 }) foreach (var length in new[] { 0, 3, 8, 17, 127 })
        {
            var expected = overlapping.Take(length).SequenceEqual(overlapping.Skip(offset).Take(length));
            fixed (byte* pointer = overlapping)
                Assert.That(native(pointer, pointer + offset, (ulong)length) != 0, Is.EqualTo(expected));
            foreach (var method in methods)
                Assert.That(method(ref overlapping[0], ref overlapping[offset], (ulong)length), Is.EqualTo(expected));
        }
        var movingFirst = new byte[1 << 22]; var movingSecond = new byte[movingFirst.Length];
        foreach (var method in methods)
        {
            var collector = new System.Threading.Thread(() =>
            {
                for (var iteration = 0; iteration < 16; iteration++) GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
            });
            collector.Start();
            try { Assert.That(method(ref movingFirst[0], ref movingSecond[0], (ulong)movingFirst.Length), Is.True); }
            finally { collector.Join(); }
        }
        void Patch(int offset, int target) => BitConverter.GetBytes(target - entry - offset - 4).CopyTo(nativeBytes, entry + offset);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private unsafe delegate byte NativeCompare(byte* first, byte* second, ulong length);
    private delegate bool ManagedCompare(ref byte first, ref byte second, ulong length);
}
