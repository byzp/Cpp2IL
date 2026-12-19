using System;
using System.Collections.Generic;
using System.Linq;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Every leaf read must use a known frame offset or a bounded PE image span.
// Unknown pointers, frame-address copies, calls and local handlers reject.
internal sealed class X86LeafStackInputs(Func<ulong, Instruction?> read, Func<ulong, int, bool> image,
    Func<ulong, bool>? handlerFree = null, int maximumInstructions = 1024)
{
    private readonly InstructionInfoFactory info = new();
    private readonly record struct Range(ulong Low, ulong High)
    {
        internal static readonly Range Unknown = new(0, ulong.MaxValue);
        internal Range Dword() => High <= uint.MaxValue ? this : new(0, uint.MaxValue);
    }
    private sealed class Values(Range[] registers) : IEquatable<Values>
    {
        internal readonly Range[] Registers = registers;
        internal Range Get(Register register) => Index(register) is >= 0 and var index ? Registers[index] : Range.Unknown;
        public bool Equals(Values? other) => other != null && Registers.SequenceEqual(other.Registers);
        public override bool Equals(object? other) => other is Values values && Equals(values);
        public override int GetHashCode() { var hash = 17; foreach (var value in Registers) hash = unchecked(hash * 31 + value.GetHashCode()); return hash; }
    }
    private readonly record struct State(ulong Address, long Stack, Values Registers);

    internal static bool DoesNotRead(PE pe, ulong address, long incomingOffset)
    {
        if (pe.is32Bit) return false;
        Instruction? Read(ulong current)
        {
            if (!pe.TryReadReadOnlyBytes(current, 15, out var bytes)) return null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = current;
            var instruction = decoder.Decode();
            return instruction.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(current, instruction.Length, out _) ? null : instruction;
        }
        return new X86LeafStackInputs(Read, (current, width) => pe.TryReadInitialImageBytes(current, width, out _),
            pe.IsExceptionHandlerFree).DoesNotRead(address, incomingOffset);
    }

    internal bool DoesNotRead(ulong address, long incomingOffset)
    {
        if (incomingOffset < 0x28 || incomingOffset % 8 != 0 || incomingOffset > 1 << 20) return false;
        var pending = new Stack<State>(); pending.Push(new(address, 0, new(Enumerable.Repeat(Range.Unknown, 15).ToArray())));
        var seen = new HashSet<State>(); var remaining = maximumInstructions;
        while (pending.Count != 0)
        {
            var state = pending.Pop(); if (!seen.Add(state)) continue;
            if (remaining-- <= 0 || handlerFree?.Invoke(state.Address) == false
                || read(state.Address) is not { } instruction || instruction.IsInvalid || instruction.IP != state.Address
                || instruction.NextIP <= state.Address) return false;
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.IndirectBranch
                or FlowControl.Interrupt or FlowControl.Exception) return false;
            var used = info.GetInfo(instruction); var shift = StackShift(instruction);
            for (var index = 0; index < instruction.OpCount; index++)
                if (instruction.GetOpKind(index) == OpKind.Register && instruction.GetOpRegister(index).GetFullRegister() == Register.RSP
                    && shift == null) return false;
            if (instruction.Mnemonic == Mnemonic.Lea && (instruction.MemoryBase.GetFullRegister() == Register.RSP
                || instruction.MemoryIndex.GetFullRegister() == Register.RSP)) return false;
            foreach (var memory in used.GetUsedMemory())
            {
                if (memory.Access is not (OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)) continue;
                var width = memory.MemorySize.GetSize();
                if (width <= 0 || width > 16 || memory.Segment is not (Register.None or Register.SS or Register.DS)) return false;
                if (memory.Base == Register.RSP)
                {
                    if (memory.Index != Register.None) return false;
                    long start, end;
                    try { start = checked(state.Stack + unchecked((long)memory.Displacement)); end = checked(start + width - 1); }
                    catch (OverflowException) { return false; }
                    if (start <= incomingOffset + 7 && end >= incomingOffset) return false;
                }
                else
                {
                    var range = Address(memory.Base, memory.Index, memory.Scale, unchecked((long)memory.Displacement), state.Registers);
                    // Masking a heap address supplies an integer bound, not
                    // disjointness. The complete bitmap range must be in PE memory.
                    if (range.High > ulong.MaxValue - (ulong)width || range.High - range.Low > (ulong)((1 << 20) - width)
                        || !image(range.Low, checked((int)(range.High - range.Low) + width))) return false;
                }
            }
            var nextStack = state.Stack;
            if (shift is { } adjustment)
            {
                try { nextStack = checked(nextStack + adjustment); }
                catch (OverflowException) { return false; }
                if (nextStack is < -(1 << 20) or > (1 << 20)) return false;
            }
            else if (used.GetUsedRegisters().Any(register => register.Register.GetFullRegister() == Register.RSP
                && register.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                && instruction.FlowControl != FlowControl.Return) return false;
            var next = new State(instruction.NextIP, nextStack, Update(instruction, state.Registers));
            switch (instruction.FlowControl)
            {
                case FlowControl.Return:
                    if (state.Stack != 0 || instruction.Code != Code.Retnq) return false;
                    break;
                case FlowControl.ConditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    pending.Push(next with { Address = instruction.NearBranchTarget }); pending.Push(next); break;
                case FlowControl.UnconditionalBranch:
                    if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                    pending.Push(next with { Address = instruction.NearBranchTarget }); break;
                case FlowControl.Next: pending.Push(next); break;
                default: return false;
            }
        }
        return true;
    }

    private Values Update(Instruction instruction, Values values)
    {
        var registers = (Range[])values.Registers.Clone();
        foreach (var used in info.GetInfo(instruction).GetUsedRegisters())
            if (used.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite
                && Index(used.Register) is >= 0 and var index) registers[index] = Range.Unknown;
        var destination = instruction.Op0Kind == OpKind.Register ? Index(instruction.Op0Register) : -1;
        if (destination < 0 || instruction.Op0Register.GetSize() is not (4 or 8)) return new(registers);
        var left = values.Get(instruction.Op0Register); var right = Operand(instruction, values);
        var range = Range.Unknown;
        switch (instruction.Mnemonic)
        {
            case Mnemonic.Mov: range = right; break;
            case Mnemonic.Lea:
                range = instruction.IsIPRelativeMemoryOperand ? new(instruction.IPRelativeMemoryAddress, instruction.IPRelativeMemoryAddress)
                    : Address(instruction.MemoryBase, instruction.MemoryIndex, instruction.MemoryIndexScale,
                        unchecked((long)instruction.MemoryDisplacement64), values); break;
            case Mnemonic.Xor or Mnemonic.Sub when instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register:
                range = new(0, 0); break;
            case Mnemonic.And: range = new(0, Math.Min(left.High, right.High)); break;
            case Mnemonic.Shr when right.Low == right.High:
                var count = (int)right.Low & (instruction.Op0Register.GetSize() == 4 ? 31 : 63);
                range = new(left.Low >> count, left.High >> count); break;
            case Mnemonic.Add when left.High <= ulong.MaxValue - right.High:
                range = new(left.Low + right.Low, left.High + right.High); break;
            case Mnemonic.Sub when left.Low >= right.High:
                range = new(left.Low - right.High, left.High - right.Low); break;
        }
        if (instruction.Op0Register.GetSize() == 4 && instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Lea or Mnemonic.Xor
            or Mnemonic.Sub or Mnemonic.And or Mnemonic.Shr or Mnemonic.Add) range = range.Dword();
        registers[destination] = range;
        return new(registers);
    }

    private static Range Operand(Instruction instruction, Values values) => instruction.Op1Kind switch
    {
        OpKind.Register => instruction.Op1Register.GetSize() == 4 ? values.Get(instruction.Op1Register).Dword() : values.Get(instruction.Op1Register),
        OpKind.Immediate8 => new(instruction.Immediate8, instruction.Immediate8),
        OpKind.Immediate8to64 => new(unchecked((ulong)instruction.Immediate8to64), unchecked((ulong)instruction.Immediate8to64)),
        OpKind.Immediate8to32 => new(unchecked((uint)instruction.Immediate8to32), unchecked((uint)instruction.Immediate8to32)),
        OpKind.Immediate32 => new(instruction.Immediate32, instruction.Immediate32),
        OpKind.Immediate32to64 => new(unchecked((ulong)instruction.Immediate32to64), unchecked((ulong)instruction.Immediate32to64)),
        OpKind.Immediate64 => new(instruction.Immediate64, instruction.Immediate64),
        _ => Range.Unknown,
    };

    private static Range Address(Register @base, Register index, int scale, long displacement, Values values)
    {
        var a = @base == Register.None ? new Range(0, 0) : values.Get(@base);
        var b = index == Register.None ? new Range(0, 0) : values.Get(index);
        if (scale is not (1 or 2 or 4 or 8) || b.High > ulong.MaxValue / (uint)scale) return Range.Unknown;
        b = new(b.Low * (uint)scale, b.High * (uint)scale);
        if (a.High > ulong.MaxValue - b.High) return Range.Unknown;
        a = new(a.Low + b.Low, a.High + b.High);
        if (displacement >= 0) return a.High <= ulong.MaxValue - (ulong)displacement
            ? new(a.Low + (ulong)displacement, a.High + (ulong)displacement) : Range.Unknown;
        if (displacement == long.MinValue || a.Low < (ulong)-displacement) return Range.Unknown;
        return new(a.Low - (ulong)-displacement, a.High - (ulong)-displacement);
    }

    private static long? StackShift(Instruction instruction)
    {
        if (instruction.Code == Code.Push_r64 && instruction.Op0Register != Register.RSP) return -8;
        if (instruction.Code == Code.Pop_r64 && instruction.Op0Register != Register.RSP) return 8;
        if (instruction.Mnemonic is not (Mnemonic.Add or Mnemonic.Sub) || instruction.Op0Kind != OpKind.Register
            || instruction.Op0Register != Register.RSP) return null;
        var value = instruction.Op1Kind switch { OpKind.Immediate8to64 => instruction.Immediate8to64,
            OpKind.Immediate32to64 => instruction.Immediate32to64, _ => long.MaxValue };
        return value == long.MaxValue ? null : instruction.Mnemonic == Mnemonic.Sub ? -value : value;
    }

    private static int Index(Register register) => register.GetFullRegister() switch
    {
        Register.RAX => 0, Register.RCX => 1, Register.RDX => 2, Register.RBX => 3, Register.RBP => 4,
        Register.RSI => 5, Register.RDI => 6, Register.R8 => 7, Register.R9 => 8, Register.R10 => 9,
        Register.R11 => 10, Register.R12 => 11, Register.R13 => 12, Register.R14 => 13, Register.R15 => 14, _ => -1,
    };
}
