using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;

namespace Cpp2IL.Core.Tests.Isil;

public class X86CarryMaskTests
{
    [TestCase(0, 0, 1)]
    [TestCase(1, -1, 0)]
    public void SelfSbbProducesCarryMaskAndFlags(int carry, int expectedMask, int expectedZero)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(new byte[] { 0x1B, 0xFF }));
        decoder.Decode(out var nativeInstruction); // sbb edi, edi
        var instructions = new X86InstructionSet().GetIsilFromInstruction(nativeInstruction);
        var registers = new Dictionary<string, long> { ["CF"] = carry, ["rdi"] = 12345 };
        long Value(IOperand operand) => operand is Register r ? registers[r.Name] : Convert.ToInt64(((Immediate)operand).Value);
        foreach (var instruction in instructions)
        {
            var value = instruction.OpCode switch
            {
                OpCode.Subtract => Value(instruction.Operands[1]) - Value(instruction.Operands[2]),
                OpCode.CheckEqual => Value(instruction.Operands[1]) == Value(instruction.Operands[2]) ? 1 : 0,
                OpCode.CheckLess => Value(instruction.Operands[1]) < Value(instruction.Operands[2]) ? 1 : 0,
                OpCode.Move => Value(instruction.Operands[1]),
                _ => throw new InvalidOperationException("carry-mask lowering emitted an unsupported operation"),
            };
            registers[((Register)instruction.Operands[0]).Name] = value;
        }

        Assert.That(registers["rdi"], Is.EqualTo(expectedMask));
        Assert.That(registers["rdi"] & 4, Is.EqualTo(carry * 4), "the mask must work as a bitfield regardless of the old register value");
        Assert.That(registers["CF"], Is.EqualTo(carry));
        Assert.That(registers["ZF"], Is.EqualTo(expectedZero));
        Assert.That(registers["SF"], Is.EqualTo(carry));
        Assert.That(registers["OF"], Is.Zero);
        Assert.That(registers["PF"], Is.EqualTo(1));
    }
}
