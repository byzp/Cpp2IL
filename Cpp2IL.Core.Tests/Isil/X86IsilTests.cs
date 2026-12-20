using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;

namespace Cpp2IL.Core.Tests.Isil;

public class X86IsilTests
{
    [SetUp]
    public void Setup()
    {
        Cpp2IlApi.ResetInternalState();
        TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void X86IsilConversionTestSimpleIf()
    {
        var appContext = Cpp2IlApi.CurrentAppContext!;
        var mscorlib = appContext.AssembliesByName["mscorlib"];
        var appDomain = mscorlib.GetTypeByFullName("System.AppDomain");

        Assert.That(appDomain, Is.Not.Null, "expected to find System.AppDomain in mscorlib");

        var method = appDomain!.GetMethod("DoDomainUnload");
        var isil = appContext.InstructionSet.GetIsilFromMethod(method);

        Assert.That(isil, Is.Not.Null.And.Not.Empty, "expected ISIL conversion to produce instructions");

        var rax = new Register(null, "rax");
        var rcx = new Register(null, "rcx");
        var rdx = new Register(null, "rdx");
        var r8 = new Register(null, "r8");
        var r9 = new Register(null, "r9");
        var CF = new Register(null, "CF");
        var OF = new Register(null, "OF");
        var SF = new Register(null, "SF");
        var ZF = new Register(null, "ZF");
        var PF = new Register(null, "PF");
        var condition = new Register(null, "TEMP_CC");

        var instructions = new List<Instruction>();

        void Add(int index, OpCode opCode, params object[] operands) =>
            instructions.Add(new Instruction(index, opCode, Ops(operands)));
        
        Add(0, OpCode.Move, rax, new MemoryOperand(rcx, null, 0x48) { WidthBits = 64 });
        Add(1, OpCode.IntegerTestFlag, ZF, rax, rax, 64, (int)IntegerFlag.Zero);
        Add(2, OpCode.IntegerTestFlag, CF, rax, rax, 64, (int)IntegerFlag.Carry);
        Add(3, OpCode.IntegerTestFlag, OF, rax, rax, 64, (int)IntegerFlag.Overflow);
        Add(4, OpCode.IntegerTestFlag, SF, rax, rax, 64, (int)IntegerFlag.Sign);
        Add(5, OpCode.IntegerTestFlag, PF, rax, rax, 64, (int)IntegerFlag.Parity);
        Add(6, OpCode.Move, condition, ZF);
        Add(7, OpCode.ConditionalJump, 25, condition);
        Add(8, OpCode.Move, rdx, rcx);
        Add(9, OpCode.IntegerInsert, r9, r9, 0, 32, 0);
        AddLogicalFlags(10);
        Add(15, OpCode.Move, rcx, rax);
        Add(16, OpCode.IntegerInsert, r8, r8, 0, 32, 0);
        AddLogicalFlags(17);
        Add(22, OpCode.CallVoid, (ulong)0x180267A70, rcx, rdx, r8, r9);
        Add(23, OpCode.UnknownValue, rax, new StringLiteral("return register of a void call"));
        Add(24, OpCode.Return);
        Add(25, OpCode.Return);

        void AddLogicalFlags(int index)
        {
            Add(index, OpCode.IntegerTestFlag, ZF, 0, 0, 32, (int)IntegerFlag.Zero);
            Add(index + 1, OpCode.IntegerTestFlag, CF, 0, 0, 32, (int)IntegerFlag.Carry);
            Add(index + 2, OpCode.IntegerTestFlag, OF, 0, 0, 32, (int)IntegerFlag.Overflow);
            Add(index + 3, OpCode.IntegerTestFlag, SF, 0, 0, 32, (int)IntegerFlag.Sign);
            Add(index + 4, OpCode.IntegerTestFlag, PF, 0, 0, 32, (int)IntegerFlag.Parity);
        }

        Assert.That(isil.Count == instructions.Count,
            $"expected instruction count to be {instructions.Count}, but got {isil.Count}");

        for (var i = 0; i < instructions.Count; i++)
        {
            var instruction = instructions[i];
            if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump)
                instruction.SetOperand(0, instructions[(int)((Immediate)instruction.Operands[0]).Value]);

            Assert.True(instruction.IsStructurallyEqualTo(isil[i]), $"expected: {instruction}, but got {isil[i]}");
        }
        Assert.That(isil[23].NativeValueProducer, Is.SameAs(isil[22]));
    }
    
    [Test]
    public void X86IsilLeaInstructionTests()
    {
        Register Register(string name) => new(null, name);

        var testCases = new (string Bytes, ulong Ip, Instruction[] Expected)[]
        {
            ("8d 03", 0, [new(0, OpCode.Move, Register("rax"), Register("rbx")),
                new(1, OpCode.IntegerInsert, Register("rax"), Register("rax"), Register("rax"), Imm(32), Imm(0))]), // lea eax, [rbx]
            ("8d 43 01", 0, [new(0, OpCode.Add, Register("rax"), Register("rbx"), Imm(1L)),
                new(1, OpCode.IntegerInsert, Register("rax"), Register("rax"), Register("rax"), Imm(32), Imm(0))]), // lea eax, [rbx+0x1]
            ("8d 4b ff", 0, [new(0, OpCode.Subtract, Register("rcx"), Register("rbx"), Imm(1L)),
                new(1, OpCode.IntegerInsert, Register("rcx"), Register("rcx"), Register("rcx"), Imm(32), Imm(0))]), // lea ecx, [rbx-0x1]
            ("48 8d 0c 24", 0, [new(0, OpCode.Move, Register("rcx"), new AddressOf(new StackOffset(0)))]), // lea rcx, [rsp]
            ("48 8d 4c 24 30", 0, [new(0, OpCode.Move, Register("rcx"), new AddressOf(new StackOffset(0x30)))]), // lea rcx, [rsp+0x30]
            ("48 8d 4c 24 f0", 0, [new(0, OpCode.Move, Register("rcx"), new AddressOf(new StackOffset(-0x10)))]), // lea rcx, [rsp-0x10]
            ("48 8d 04 0b", 0, [new(0, OpCode.Add, Register("rax"), Register("rbx"), Register("rcx"))]), // lea rax, [rbx+rcx]
            ("48 8d 44 8b 10", 0, [new(0, OpCode.Multiply, Register("TEMP"), Register("rcx"), Imm(4)), 
                                   new(1, OpCode.Add, Register("rax"), Register("rbx"), Register("TEMP")), 
                                   new(2, OpCode.Add, Register("rax"), Register("rax"), Imm(0x10L))]), // lea rax, [rbx+rcx*4+0x10]
            ("48 8d 04 8d 78 56 34 12", 0, [new(0, OpCode.Multiply, Register("rax"), Register("rcx"), Imm(4)), 
                                            new(1, OpCode.Add, Register("rax"), Register("rax"), Imm(0x12345678L))]), // lea rax, [rcx*4+0x12345678]
            ("48 8d 04 25 78 56 34 12", 0, [new(0, OpCode.Move, Register("rax"), Imm(0x12345678L))]), // lea rax, [0x12345678]
            ("48 8d 83 00 00 00 80", 0, [new(0, OpCode.Subtract, Register("rax"), Register("rbx"), Imm(0x80000000L))]), // lea rax, [rbx-0x80000000]
            ("48 8d 45 00", 0, [new(0, OpCode.Move, Register("rax"), Register("rbp"))]), // lea rax, [rbp]
            ("48 8d 04 80", 0, [new(0, OpCode.Multiply, Register("TEMP"), Register("rax"), Imm(4)), 
                                new(1, OpCode.Add, Register("rax"), Register("rax"), Register("TEMP"))]), // lea rax, [rax+rax*4]
            ("48 8d 0d 10 4b d1 01", 0x1803A2C51UL, [new(0, OpCode.Move, Register("rcx"), Imm(0x1820B7768L))]), // lea rcx, [rel 0x1820b7768]
        };
        foreach (var (bytes, ip, expected) in testCases)
        {
            var instructionBytes = bytes.Split(' ').Select(byteValue => byte.Parse(byteValue, NumberStyles.HexNumber));
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(instructionBytes.ToArray()));
            decoder.IP = ip;
            decoder.Decode(out var x86Instruction);

            var isil = new X86InstructionSet().GetIsilFromInstruction(x86Instruction);
            
            Assert.That(isil.Count, Is.EqualTo(expected.Length), x86Instruction.ToString);
            for (var i = 0; i < expected.Length; i++)
                Assert.That(isil[i].IsStructurallyEqualTo(expected[i]), Is.True, x86Instruction.ToString);
        }
    }
}
    
