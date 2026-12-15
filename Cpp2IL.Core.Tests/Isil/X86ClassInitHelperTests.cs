using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86ClassInitHelperTests
{
    private const ulong Initializer = 0x3000;
    private const ulong Exit = 0x4000;

    [Test]
    public void AGuardReadIncludesTheConditionalFallThroughButStopsBeforePadding()
    {
        var bytes = Hex("83 b9 e0 00 00 00 00 0f 84 00 00 00 00 c3 cc 00");
        Assert.That(X86ClassInitHelpers.DecodeBody(bytes, 0x1000)?.Count, Is.EqualTo(3));
        Assert.That(X86ClassInitHelpers.DecodeBody(bytes, 0x1000, true)?.Count, Is.EqualTo(2));
        Assert.That(X86ClassInitHelpers.DecodeBody(bytes[..13], 0x1000), Is.Null, "the uninitialized branch alone does not prove the fall-through return");
    }

    [Test]
    public void CompletionOffsetComesFromTheCanonicalInitializerAndItsCompleteEarlyReturn()
    {
        var prefix = Prefix(); var exit = Epilogue();
        IReadOnlyList<Instruction>? Read(ulong address) => address == Initializer ? prefix : address == Exit ? exit : null;
        Assert.That(X86ClassInitHelpers.FindInitializer(Initializer, Read), Is.EqualTo(new X86ClassInitHelpers.Initializer(Initializer, 0xe0)));
        foreach (var body in new[] { prefix, exit })
            for (var index = 0; index < body.Count; index++)
            {
                var original = body[index]; body[index] = Instruction.Create(Code.Nopd);
                Assert.That(X86ClassInitHelpers.FindInitializer(Initializer, Read), Is.Null, $"changed prefix={body == prefix}, instruction={index}");
                body[index] = original;
            }
        exit.Insert(1, Instruction.CreateBranch(Code.Call_rel32_64, 0x5000));
        Assert.That(X86ClassInitHelpers.FindInitializer(Initializer, Read), Is.Null, "the initialized path must not have extra side effects");
    }

    [TestCase("guard", true)]
    [TestCase("tail", true)]
    [TestCase("offset", false)]
    [TestCase("condition", false)]
    [TestCase("callee", false)]
    [TestCase("nonnull", false)]
    [TestCase("receiver", false)]
    [TestCase("width", false)]
    [TestCase("segment", false)]
    [TestCase("store", false)]
    [TestCase("call", false)]
    [TestCase("cycle", false)]
    [TestCase("trap", false)]
    public void OnlyTheSameCompletionCheckAndAnUnchangedTailCallCanBecomeClassInitialization(string kind, bool expected)
    {
        var body = Guard();
        switch (kind)
        {
            case "tail": body = [Instruction.CreateBranch(Code.Jmp_rel32_64, Initializer)]; break;
            case "offset": var offset = body[0]; offset.MemoryDisplacement64 = 0xdc; body[0] = offset; break;
            case "condition": body[1] = Instruction.CreateBranch(Code.Jne_rel32_64, Initializer); break;
            case "callee": body[1] = Instruction.CreateBranch(Code.Je_rel32_64, 0x5000); break;
            case "nonnull": var value = body[0]; value.Immediate8 = 1; body[0] = value; break;
            case "receiver": var receiver = body[0]; receiver.MemoryBase = Register.RDX; body[0] = receiver; break;
            case "width": body[0] = Instruction.Create(Code.Cmp_rm8_imm8, new MemoryOperand(Register.RCX, 0xe0), 0); break;
            case "segment": var segment = body[0]; segment.SegmentPrefix = Register.GS; body[0] = segment; break;
            case "store": body.Insert(0, Instruction.Create(Code.Mov_rm32_r32, new MemoryOperand(Register.RCX), Register.EAX)); break;
            case "call": body.Insert(0, Instruction.CreateBranch(Code.Call_rel32_64, 0x5000)); break;
            case "cycle": body[1] = Instruction.CreateBranch(Code.Je_rel32_64, 0x1000); break;
            case "trap": body[2] = Instruction.Create(Code.Int3); break;
        }
        Assert.That(X86ClassInitHelpers.Prove(0x1000, new X86ClassInitHelpers.Initializer(Initializer, 0xe0), address => address == 0x1000 ? body : null), Is.EqualTo(expected));
    }

    [Test]
    public void GuardedAndUnconditionalThunksCanComposeWithoutChangingThePredicate()
    {
        var body = Guard(); body[1] = Instruction.CreateBranch(Code.Je_rel32_64, 0x2000);
        Assert.That(X86ClassInitHelpers.Prove(0x1000, new X86ClassInitHelpers.Initializer(Initializer, 0xe0), address => address switch
        { 0x1000 => body, 0x2000 => [Instruction.CreateBranch(Code.Jmp_rel32_64, Initializer)], _ => null }), Is.True);
        Assert.That(X86ClassInitHelpers.Prove(0, new X86ClassInitHelpers.Initializer(Initializer, 0xe0), _ => body), Is.False);
    }

    private static List<Instruction> Prefix()
    {
        var bytes = Hex("40 55 53 56 57 41 54 41 56 41 57 48 8b ec 48 83 ec 60 48 8b f1 45 33 ff 44 89 7d 40 44 39 b9 e0 00 00 00 0f 85 00 00 00 00");
        BitConverter.GetBytes((int)(Exit - Initializer - (ulong)bytes.Length)).CopyTo(bytes, bytes.Length - 4);
        return Decode(bytes, Initializer);
    }
    private static List<Instruction> Epilogue() => Decode(Hex("48 83 c4 60 41 5f 41 5e 41 5c 5f 5e 5b 5d c3"), Exit);
    private static List<Instruction> Guard()
    {
        var bytes = Hex("83 b9 e0 00 00 00 00 0f 84 00 00 00 00 c3");
        BitConverter.GetBytes((int)(Initializer - 0x1000 - 13)).CopyTo(bytes, 9);
        return Decode(bytes, 0x1000);
    }
    private static byte[] Hex(string text) => text.Split(' ').Select(s => Convert.ToByte(s, 16)).ToArray();
    private static List<Instruction> Decode(byte[] bytes, ulong address)
    {
        return X86ClassInitHelpers.DecodeBody(bytes, address, address == Initializer)?.ToList() ?? throw new InvalidOperationException("truncated native fixture");
    }
}
