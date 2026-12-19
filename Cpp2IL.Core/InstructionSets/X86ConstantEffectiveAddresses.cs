using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// Evaluate LEA only from complete native GPR definitions in the current
// straight-line prefix. Calls, unknown instructions and branch entries reset
// the proof; floating values and mutable memory never supply constants.
internal static class X86ConstantEffectiveAddresses
{
    internal static Dictionary<int, ulong> Find(IReadOnlyList<Instruction> body, bool is32Bit, Func<Instruction, bool>? immutableCode = null)
    {
        var result = new Dictionary<int, ulong>();
        if (body.Any(instruction => instruction.IsInvalid || instruction.FlowControl == FlowControl.IndirectBranch)) return result;
        var entries = new HashSet<ulong>(body.Where(instruction => instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
            .Select(instruction => instruction.NearBranchTarget));
        var known = new Dictionary<Register, ulong>();
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (entries.Contains(instruction.IP)) known.Clear();
            if (immutableCode != null && !immutableCode(instruction)) { known.Clear(); continue; }
            if (instruction.FlowControl != FlowControl.Next || instruction.HasLockPrefix) { known.Clear(); continue; }
            if (instruction.Mnemonic == Mnemonic.Nop) continue;
            if (instruction.Op0Kind != OpKind.Register || !Gpr(instruction.Op0Register)) { known.Clear(); continue; }
            var width = instruction.Op0Register.GetSize() * 8;
            var destination = instruction.Op0Register.GetFullRegister();
            ulong value;
            if (instruction.Mnemonic == Mnemonic.Mov && Read(1, out value)) Write(value);
            else if (instruction.Mnemonic == Mnemonic.Xor && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == instruction.Op1Register) Write(0);
            else if (instruction.Mnemonic == Mnemonic.Lea)
            {
                // RIP-relative addresses depend on the runtime image base.
                // Their managed metadata binding stays in the ordinary path.
                if (instruction.IsIPRelativeMemoryOperand) { known.Clear(); continue; }
                var addressWidth = is32Bit || instruction.MemoryBase == Register.EIP
                    || instruction.MemoryBase != Register.None && instruction.MemoryBase.GetSize() == 4
                    || instruction.MemoryIndex != Register.None && instruction.MemoryIndex.GetSize() == 4 ? 32 : 64;
                if (ReadAddress(instruction.MemoryBase, out var first) && ReadAddress(instruction.MemoryIndex, out var second)
                    && instruction.MemoryIndexScale is 1 or 2 or 4 or 8)
                    value = unchecked(first + second * (ulong)instruction.MemoryIndexScale + instruction.MemoryDisplacement64);
                else { known.Remove(destination); continue; }
                if (addressWidth == 32) value = (uint)value;
                value = width == 32 ? (uint)value : value;
                result.Add(index, value); Write(value);
            }
            else if (instruction.Mnemonic is Mnemonic.Add or Mnemonic.Sub or Mnemonic.And or Mnemonic.Or or Mnemonic.Xor
                && Read(0, out var first) && Read(1, out var second))
                Write(instruction.Mnemonic switch
                {
                    Mnemonic.Add => unchecked(first + second), Mnemonic.Sub => unchecked(first - second),
                    Mnemonic.And => first & second, Mnemonic.Or => first | second, _ => first ^ second,
                });
            else known.Clear();

            void Write(ulong bits) => known[destination] = width == 32 ? (uint)bits : bits;
            bool Read(int operand, out ulong bits)
            {
                bits = 0;
                var kind = instruction.GetOpKind(operand);
                if (kind.IsImmediate()) { bits = instruction.GetImmediate(operand); return true; }
                if (kind != OpKind.Register || !Gpr(instruction.GetOpRegister(operand))) return false;
                var register = instruction.GetOpRegister(operand);
                if (!known.TryGetValue(register.GetFullRegister(), out bits)) return false;
                if (register.GetSize() == 4) bits = (uint)bits;
                return true;
            }
            bool ReadAddress(Register register, out ulong bits)
            {
                bits = 0;
                return register == Register.None || Gpr(register) && known.TryGetValue(register.GetFullRegister(), out bits);
            }
        }
        return result;
    }

    private static bool Gpr(Register register) => register.IsGPR32() || register.IsGPR64();
}
