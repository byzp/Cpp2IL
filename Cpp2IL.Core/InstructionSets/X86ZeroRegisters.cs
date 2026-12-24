using System.Collections.Generic;
using System.Linq;
using Iced.Intel;

namespace Cpp2IL.Core.InstructionSets;

// Must facts at instruction entry. A register is zero only when every incoming
// path establishes all its bits; partial/conditional writes remove that fact.
internal static class X86ZeroRegisters
{
    private static readonly Register[] Registers = [Register.RAX, Register.RCX, Register.RDX, Register.RBX,
        Register.RSP, Register.RBP, Register.RSI, Register.RDI, Register.R8, Register.R9, Register.R10, Register.R11,
        Register.R12, Register.R13, Register.R14, Register.R15];

    internal static bool Contains(int zeros, Register register) => (zeros & Bit(register)) != 0;

    internal static int[] Find(IReadOnlyList<Instruction> body, bool[] reachable, ISet<int>? nonReturningCalls,
        IReadOnlyDictionary<int, ulong[]>? switchTargets, bool windowsAbi)
    {
        var addresses = body.Select((instruction, index) => (instruction.IP, index)).ToDictionary(pair => pair.IP, pair => pair.index);
        var predecessors = Enumerable.Range(0, body.Count).Select(_ => new List<int>()).ToArray();
        var successors = Enumerable.Range(0, body.Count).Select(_ => new List<int>()).ToArray();
        for (var index = 0; index < body.Count; index++)
        {
            if (!reachable[index] || nonReturningCalls?.Contains(index) == true) continue;
            var instruction = body[index];
            if (switchTargets != null && switchTargets.TryGetValue(index, out var targets))
            {
                foreach (var target in targets) if (addresses.TryGetValue(target, out var next)) Edge(index, next);
            }
            else if (instruction.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            {
                if (instruction.Op0Kind == OpKind.NearBranch64 && addresses.TryGetValue(instruction.NearBranchTarget, out var next)) Edge(index, next);
                if (instruction.FlowControl == FlowControl.ConditionalBranch) Edge(index, index + 1);
            }
            else if (instruction.FlowControl is FlowControl.Next or FlowControl.Call or FlowControl.IndirectCall) Edge(index, index + 1);
        }

        var inputs = new int[body.Count];
        var outputs = Enumerable.Repeat((1 << Registers.Length) - 1, body.Count).ToArray();
        var queue = new Queue<int>(Enumerable.Range(0, body.Count).Where(index => reachable[index]));
        var queued = new HashSet<int>(queue);
        var factory = new InstructionInfoFactory();
        while (queue.Count != 0)
        {
            var index = queue.Dequeue(); queued.Remove(index);
            var zeros = index == 0 || predecessors[index].Count == 0
                ? 0
                : predecessors[index].Aggregate((1 << Registers.Length) - 1,
                    (mask, previous) => mask & (outputs[previous] | EdgeEstablishedZero(previous, index)));
            inputs[index] = zeros;
            var instruction = body[index];
            var after = zeros;
            foreach (var used in factory.GetInfo(instruction).GetUsedRegisters())
                if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    after &= ~Bit(used.Register);
            if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // The native calling convention preserves these registers on
                // normal return. Volatile values require a new explicit write.
                after &= Registers.Where(register => register is Register.RBX or Register.RBP or Register.R12 or Register.R13 or Register.R14 or Register.R15
                    || windowsAbi && register is Register.RSI or Register.RDI).Aggregate(0, (mask, register) => mask | Bit(register));
            }
            else if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() is 4 or 8
                && EstablishesZero(instruction, zeros)) after |= Bit(instruction.Op0Register);
            if (outputs[index] == after) continue;
            outputs[index] = after;
            foreach (var next in successors[index]) if (queued.Add(next)) queue.Enqueue(next);
        }
        return inputs;

        void Edge(int previous, int next)
        {
            if (next >= body.Count || !reachable[next]) return;
            predecessors[next].Add(previous); successors[previous].Add(next);
        }

        // Edge-aware zero refinement: on the ZF=1 edge of `test r64, r64; je/jne` or `cmp r64, 0; je/jne`,
        // all 64 bits of `r64` are proven zero (used by MSVC for `lock or [rsp], esi/ebx` after null checks).
        int EdgeEstablishedZero(int prev, int next)
        {
            if (prev <= 0 || predecessors[prev].Count != 1 || predecessors[prev][0] != prev - 1) return 0;
            var branch = body[prev];
            if (branch.Mnemonic is not (Mnemonic.Je or Mnemonic.Jne)) return 0;
            if (branch.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)) return 0;
            if (branch.NearBranchTarget == branch.NextIP) return 0;
            var isTaken = addresses.TryGetValue(branch.NearBranchTarget, out var takenIdx) && takenIdx == next;
            var isFallthrough = next == prev + 1;
            var isZeroEdge = (branch.Mnemonic == Mnemonic.Je && isTaken) || (branch.Mnemonic == Mnemonic.Jne && isFallthrough);
            if (!isZeroEdge) return 0;

            var cmp = body[prev - 1];
            if (cmp.Mnemonic == Mnemonic.Test && cmp.Op0Kind == OpKind.Register && cmp.Op1Kind == OpKind.Register
                && cmp.Op0Register == cmp.Op1Register && cmp.Op0Register.GetSize() == 8)
                return Bit(cmp.Op0Register);
            if (cmp.Mnemonic == Mnemonic.Cmp && cmp.Op0Kind == OpKind.Register && cmp.Op0Register.GetSize() == 8
                && (cmp.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64 or OpKind.Immediate64 && cmp.GetImmediate(1) == 0
                    || cmp.Op1Kind == OpKind.Register && cmp.Op1Register.GetSize() == 8 && Contains(inputs[prev - 1], cmp.Op1Register)))
                return Bit(cmp.Op0Register);
            return 0;
        }
    }

    private static bool EstablishesZero(Instruction instruction, int zeros) => instruction.Mnemonic switch
    {
        Mnemonic.Xor or Mnemonic.Sub => instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register,
        Mnemonic.And => instruction.Op1Kind is OpKind.Immediate8to32 or OpKind.Immediate8to64 or OpKind.Immediate32 or OpKind.Immediate32to64
            && instruction.GetImmediate(1) == 0,
        Mnemonic.Mov => instruction.Op1Kind is OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64 && instruction.GetImmediate(1) == 0
            || instruction.Op1Kind == OpKind.Register && instruction.Op1Register.GetSize() == instruction.Op0Register.GetSize()
                && Contains(zeros, instruction.Op1Register),
        _ => false,
    };

    private static int Bit(Register register)
    {
        var index = System.Array.IndexOf(Registers, register.GetFullRegister());
        return index < 0 ? 0 : 1 << index;
    }
}
