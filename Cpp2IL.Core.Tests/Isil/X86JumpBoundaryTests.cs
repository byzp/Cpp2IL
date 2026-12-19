using System;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Isil;

public class X86JumpBoundaryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase(-1)]
    [TestCase(7)]
    [TestCase(8)]
    [TestCase(64)]
    public void TargetsOutsideTheExclusiveBodyBecomeTailCalls(int offset)
    {
        var context = Context(0x1000);
        var target = unchecked(context.UnderlyingPointer + (ulong)offset);
        var converted = Convert(context, JumpBody(context.UnderlyingPointer, target));
        var call = converted.Single(instruction => instruction.IsCall);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(((Immediate)call.Operands[0]).UnsignedValue, Is.EqualTo(target));
        Assert.That(converted[call.Index + 1].OpCode, Is.EqualTo(OpCode.Return));
        Assert.That(converted.Any(instruction => instruction.OpCode is OpCode.Jump or OpCode.Invalid), Is.False);
    }

    [TestCase(0UL, 0)]
    [TestCase(0UL, 6)]
    [TestCase(0x1000UL, 0)]
    [TestCase(0x1000UL, 6)]
    [TestCase(ulong.MaxValue - 6, 0)]
    [TestCase(ulong.MaxValue - 6, 6)]
    public void ExactInternalInstructionTargetsRemainBranchesWithoutOverflow(ulong address, int offset)
    {
        var context = Context(address);
        var converted = Convert(context, JumpBody(address, address + (ulong)offset));
        var jump = converted.Single(instruction => instruction.OpCode == OpCode.Jump);
        Assert.That(jump.Operands[0], Is.SameAs(offset == 0 ? converted[0] : converted[^1]));
        Assert.That(converted.Any(instruction => instruction.IsCall || instruction.OpCode == OpCode.Invalid), Is.False);
    }

    [Test]
    public void ATargetInsideAnInstructionKeepsItsInvalidBranchEvenIfRegisteredAsAMethod()
    {
        var context = Context(0x1000);
        app.MethodsByAddress[0x1003] = [Context(0x1003)];
        try
        {
            var converted = Convert(context, JumpBody(0x1000, 0x1003));
            Assert.That(converted.Single(instruction => instruction.OpCode == OpCode.Invalid).Operands[0].ToString(),
                Does.Contain("Jump target not found in method: 0x1003"));
            Assert.That(converted.Any(instruction => instruction.IsCall), Is.False);
        }
        finally { app.MethodsByAddress.Remove(0x1003); }
    }

    [Test]
    public void MissingBodyBytesCannotProveAnInternalJump()
    {
        var context = Context(0);
        var converted = Convert(context, JumpBody(0, 0), supplyBytes: false);
        Assert.That(converted.Single(instruction => instruction.IsCall).Operands[0], Is.TypeOf<Immediate>());
        Assert.That(converted.Any(instruction => instruction.OpCode == OpCode.Jump), Is.False);
    }

    [TestCase("ffe0", "rax")]
    [TestCase("ff20", "rax")]
    [TestCase("ff2500000000", null)]
    public void IndirectJumpsRetainTheirRegisterOrMemoryTarget(string hex, string? baseRegister)
    {
        var context = Context(0);
        var converted = Convert(context, System.Convert.FromHexString(hex));
        var jump = converted.Single(instruction => instruction.OpCode == OpCode.IndirectJump);
        if (hex == "ffe0") Assert.That(((Register)jump.Operands[0]).Name, Is.EqualTo(baseRegister));
        else
        {
            var memory = (MemoryOperand)jump.Operands[0];
            Assert.That(memory.Base is Register register ? register.Name : null, Is.EqualTo(baseRegister));
            Assert.That(memory.WidthBits, Is.EqualTo(64));
            Assert.That(memory.Addend, Is.EqualTo(hex == "ff20" ? 0 : 6));
        }
        Assert.That(jump.Operands.OfType<Register>().Select(register => register.Name), Does.Contain("rcx"));
        Assert.That(converted.Any(instruction => instruction.OpCode is OpCode.Jump or OpCode.Call or OpCode.IndirectCall or OpCode.Invalid), Is.False);
    }

    private AddressedContext Context(ulong address) => new(app, address);

    private static byte[] JumpBody(ulong address, ulong target)
    {
        var body = new byte[] { 0x90, 0xe9, 0, 0, 0, 0, 0xc3 };
        BitConverter.GetBytes(unchecked((int)(target - address - 6))).CopyTo(body, 2);
        return body;
    }

    private static System.Collections.Generic.List<Instruction> Convert(MethodAnalysisContext context, byte[] body, bool supplyBytes = true)
    {
        if (supplyBytes) context.RawBytes = new BinarySlice(body);
        return new X86InstructionSet().ConvertMethodInstructions(context, X86Utils.Iterate(body, context.UnderlyingPointer, false));
    }

    private sealed class AddressedContext(ApplicationAnalysisContext app, ulong address)
        : InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
    {
        public override ulong UnderlyingPointer => address;
    }
}
