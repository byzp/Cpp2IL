using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Tests.Isil;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeOutlinedInternalCallProofTests
{
    private const string Wrapper = "48895c24084889742410574883ec20488b05bac80202410fb6d8488bfa488bf14885c07518"
        + "488d0d24bc8800e8eff747fa4885c0742348890593c80202440fb6c3488bd7488bce488b5c2430488b7424384883c4205f48ffe0";
    private const ulong Address = 0x185FBB190;
    private const ulong Resolver = 0x18043A9B0;
    private const ulong Name = 0x186846DE0;

    [TestCase("", true)]
    [TestCase("unknown signature", false)]
    [TestCase("wide integer", false)]
    [TestCase("truncated reference", false)]
    [TestCase("wrong save slot", false)]
    [TestCase("wrong restore slot", false)]
    [TestCase("high byte", false)]
    [TestCase("cache", false)]
    [TestCase("fast branch", false)]
    [TestCase("fast test", false)]
    [TestCase("slow test", false)]
    [TestCase("resolver", false)]
    [TestCase("name", false)]
    [TestCase("effect", false)]
    [TestCase("saved value clobber", false)]
    [TestCase("callee restore", false)]
    [TestCase("stack restore", false)]
    [TestCase("tail target", false)]
    [TestCase("duplicate argument", false)]
    [TestCase("omitted argument", false)]
    public void BothCachePathsRequireExactLowBitForwardingAndPreservedEffects(string mismatch, bool expected)
    {
        var hex = Wrapper;
        if (mismatch == "truncated reference") hex = hex.Replace("488bfa", "408bfa");
        if (mismatch == "wrong save slot") hex = hex.Replace("410fb6d8", "410fb6d9");
        if (mismatch == "wrong restore slot") hex = hex.Replace("440fb6c3", "440fb6cb");
        if (mismatch == "high byte") hex = hex.Replace("440fb6c3", "000fb6c7");
        if (mismatch == "cache") hex = hex.Replace("48890593", "48890594");
        if (mismatch == "fast branch") hex = hex.Replace("7518", "7519");
        if (mismatch == "fast test") hex = hex.Replace("4885c07518", "4885c97518");
        if (mismatch == "slow test") hex = hex.Replace("4885c07423", "4885c97423");
        if (mismatch == "resolver") hex = hex.Replace("e8eff747fa", "e8eef747fa");
        if (mismatch == "name") hex = hex.Replace("488d0d24", "488d0d25");
        if (mismatch == "effect") hex = hex.Replace("488bfa", "48893a");
        if (mismatch == "saved value clobber") hex = hex.Replace("488bfa", "488bfb");
        if (mismatch == "callee restore") hex = hex.Replace("488b5c2430", "488b5c2438");
        if (mismatch == "stack restore") hex = hex.Replace("4883c420", "4883c428");
        if (mismatch == "tail target") hex = hex.Replace("48ffe0", "48ffe1");
        if (mismatch == "duplicate argument") hex = hex.Replace("488bd7", "4c8bc7");
        if (mismatch == "omitted argument") hex = hex.Replace("488bd7", "488bff");
        IReadOnlyList<int>? widths = mismatch == "unknown signature" ? null : new[] { 64, 64, mismatch == "wide integer" ? 32 : 8 };
        var proof = NativeOutlinedInternalCallProof.Prove(Decode(hex), Resolver, name => name == Name ? widths : null);
        Assert.That(proof != null, Is.EqualTo(expected));
        if (proof != null)
        {
            Assert.That(proof.ForwardedSlots, Is.EqualTo(3));
            Assert.That(proof.ConstantSlots, Is.Empty);
            Assert.That(proof.ThrowAddress, Is.EqualTo(Address + 89));
        }
    }

    [TestCase(8, true)]
    [TestCase(16, false)]
    [TestCase(32, false)]
    [TestCase(64, false)]
    public void ByteSaveCannotStandInForAWiderDeclaredValue(int width, bool expected)
    {
        Assert.That(NativeOutlinedInternalCallProof.Prove(Decode(Wrapper), Resolver, name => name == Name ? new[] { 64, 64, width } : null) != null,
            Is.EqualTo(expected));
    }

    [TestCase(1u, 1L)]
    [TestCase(256u, 0L)]
    [TestCase(0x12345678u, 0x78L)]
    public void TrailingConstantIsProvenWithoutInventingAnIncomingArgument(uint value, long expected)
    {
        var body = Decode(Wrapper);
        var instruction = body.Single(i => i.Mnemonic == Mnemonic.Movzx && i.Op0Register == Register.R8D);
        var replacement = Instruction.Create(Code.Mov_r32_imm32, Register.R8D, value);
        replacement.IP = instruction.IP;
        body[body.IndexOf(instruction)] = replacement;
        var proof = NativeOutlinedInternalCallProof.Prove(body, Resolver, name => name == Name ? new[] { 64, 64, 8 } : null);
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.ForwardedSlots, Is.EqualTo(2));
        Assert.That(proof.ConstantSlots[2], Is.EqualTo(expected));
    }

    [Test]
    public void NativeCachedAndResolvingPathsPreservePointersAndOnlyTheDeclaredByte()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        // Keep the original wrapper instructions. Relocate its cache/name and
        // resolver dependency into a controlled execution environment. Every
        // exceptional dependency traps; this test covers successful resolution.
        const int wrapperOffset = 14, resolverOffset = 192, targetOffset = 256, trapOffset = 320;
        var dataOffset = 4096 - (OperatingSystem.IsWindows() ? 0 : 9);
        var wrapper = Convert.FromHexString(Wrapper + "488d0df0bb8800e8dbf347fa488bc833d2e8b1d547facc");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(wrapper)); decoder.IP = Address;
        while (decoder.IP < Address + (ulong)wrapper.Length)
        {
            var instruction = decoder.Decode(); var offsets = decoder.GetConstantOffsets(instruction);
            var at = checked((int)(instruction.IP - Address));
            var next = wrapperOffset + at + instruction.Length;
            if (instruction.FlowControl == FlowControl.Call)
                BitConverter.GetBytes((instruction.NearBranchTarget == Resolver ? resolverOffset : trapOffset) - next)
                    .CopyTo(wrapper, at + offsets.ImmediateOffset);
            if (instruction.IsIPRelativeMemoryOperand)
            {
                var target = instruction.IPRelativeMemoryAddress switch
                {
                    0x187FE7A60 => dataOffset, Name => dataOffset + 16, _ => throw new InvalidOperationException("Unexpected wrapper memory"),
                };
                BitConverter.GetBytes(target - next).CopyTo(wrapper, at + offsets.DisplacementOffset);
            }
        }
        var program = new byte[322];
        // Reserve shadow space also on the host ABI adapter's call edge.
        Convert.FromHexString("4883ec28e8050000004883c428c3").CopyTo(program, 0);
        wrapper.CopyTo(program, wrapperOffset);
        var resolve = Convert.FromHexString("488d0500000000ff050000000048b9ffffffffffffffff48baffffffffffffffff49b8ffffffffffffffff49b9ffffffffffffffffc3");
        BitConverter.GetBytes(targetOffset - resolverOffset - 7).CopyTo(resolve, 3);
        BitConverter.GetBytes(dataOffset + 8 - resolverOffset - 13).CopyTo(resolve, 9);
        resolve.CopyTo(program, resolverOffset);
        Convert.FromHexString("ff01410fb6c08902c3").CopyTo(program, targetOffset);
        program[trapOffset] = 0x0F; program[trapOffset + 1] = 0x0B;
        using var cpu = new X86PointerMemoryTests.NativeProgram(program, writableDataSize: 4096);
        var native = Marshal.GetDelegateForFunctionPointer<ByteCall>(cpu.Address);
        var data = cpu.CodeAddress + dataOffset;
        foreach (var upper in new[] { 0L, -256L, long.MinValue, 0x123456789abcde00L })
        foreach (var low in Enumerable.Range(0, 256))
        {
            var value = upper | (uint)low;
            Marshal.WriteIntPtr(data, IntPtr.Zero); Marshal.WriteInt32(data + 8, 0);
            var count = -17; var observed = -1;
            var first = native(ref count, ref observed, value);
            Assert.That((first, count, observed), Is.EqualTo(((uint)(byte)value, -16, (int)(byte)value)));
            Assert.That(Marshal.ReadInt32(data + 8), Is.EqualTo(1), "resolver executed exactly once");
            var second = native(ref count, ref observed, value);
            Assert.That((second, count, observed), Is.EqualTo(((uint)(byte)value, -15, (int)(byte)value)));
            Assert.That(Marshal.ReadInt32(data + 8), Is.EqualTo(1), "cached dispatch preserves the same arguments");
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate uint ByteCall(ref int count, ref int observed, long value);

    private static List<Instruction> Decode(string hex)
    {
        var bytes = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = Address;
        var body = new List<Instruction>();
        while (decoder.IP < Address + (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }
}
