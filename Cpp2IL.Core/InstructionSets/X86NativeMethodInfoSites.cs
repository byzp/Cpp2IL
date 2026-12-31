using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using Isil = Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.InstructionSets;

// Resolve exact MethodInfo dispatch signatures before scalar lane recovery.
// This graph tracks metadata only: every other native register write kills its
// previous metadata value, and joins retain only identical reaching identities.
internal static class X86NativeMethodInfoSites
{
    internal static Dictionary<int, MethodAnalysisContext> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context)
    {
        var result = new Dictionary<int, MethodAnalysisContext>();
        if (context.AppContext.Binary is not PE { is32Bit: false }
            || !body.Any(instruction => instruction.FlowControl == FlowControl.IndirectCall)
            || body.Any(instruction => instruction.IsInvalid || instruction.FlowControl == FlowControl.IndirectBranch))
            return result;

        var rows = new List<Isil.Instruction>();
        var starts = new Dictionary<ulong, Isil.Instruction>();
        var branches = new List<(Isil.Instruction Instruction, ulong Target)>();
        var sites = new Dictionary<Isil.Instruction, int>();
        var info = new InstructionInfoFactory();
        for (var index = 0; index < body.Count; index++)
        {
            var native = body[index];
            var start = rows.Count;
            if (native.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (native.FlowControl == FlowControl.IndirectCall && Operand(native, 0) is { } target)
                {
                    var call = Add(Isil.OpCode.IndirectCall, target, new Isil.Immediate(0));
                    sites.Add(call, index);
                }
                else Add(Isil.OpCode.CallVoid, new Isil.Immediate(0));
            }
            else
            {
                var source = Operand(native, 1);
                var move = native.Mnemonic == Mnemonic.Mov && native.Op0Kind == OpKind.Register
                    && native.Op0Register.IsGPR64() && native.SegmentPrefix is not (Register.FS or Register.GS)
                    && source != null;
                if (move) Add(Isil.OpCode.Move, RegisterOperand(native.Op0Register), source!);
                if (native.Op0Kind == OpKind.Memory && native.MemoryBase.IsGPR64()
                    && native.MemoryBase is not (Register.RSP or Register.RBP)
                    && info.GetInfo(native).GetOpAccess(0) is OpAccess.Write or OpAccess.ReadWrite
                        or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    Add(Isil.OpCode.Move, new Isil.MemoryOperand(RegisterOperand(native.MemoryBase)), new Isil.Immediate(0));
                // XCHG, MUL and partial writes can change multiple tracked GPRs.
                // Do not keep a metadata identity merely because it is not op0.
                foreach (var written in info.GetInfo(native).GetUsedRegisters()
                             .Where(used => used.Register.IsGPR() && used.Access is OpAccess.Write or OpAccess.ReadWrite
                                 or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                             .Select(used => used.Register.GetFullRegister()).Distinct())
                    if (!move || written != native.Op0Register.GetFullRegister())
                        Add(Isil.OpCode.Move, RegisterOperand(written), new Isil.Immediate(0));
                if (native.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                {
                    var branch = native.FlowControl == FlowControl.ConditionalBranch
                        ? Add(Isil.OpCode.ConditionalJump, new Isil.Immediate(0), new Isil.Immediate(1))
                        : Add(Isil.OpCode.Jump, new Isil.Immediate(0));
                    branches.Add((branch, native.NearBranchTarget));
                }
                else if (native.FlowControl != FlowControl.Next) Add(Isil.OpCode.Return);
            }
            if (rows.Count == start) Add(Isil.OpCode.Nop);
            if (!starts.ContainsKey(native.IP)) starts.Add(native.IP, rows[start]);
        }
        var exit = Add(Isil.OpCode.Return);
        foreach (var (branch, target) in branches)
            branch.SetOperand(0, starts.TryGetValue(target, out var destination) ? destination : exit);
        var graph = new ISILControlFlowGraph(rows);
        foreach (var entry in NativeStackValueArguments.ResolveIndirectMethodInfoTargets(context, graph))
            result.Add(sites[entry.Key], entry.Value);
        return result;

        Isil.Instruction Add(Isil.OpCode code, params Isil.IOperand[] operands)
        {
            var instruction = new Isil.Instruction(rows.Count, code, operands.ToList());
            rows.Add(instruction);
            return instruction;
        }
    }

    private static Isil.Register RegisterOperand(Register register)
        => new(null, X86Utils.GetRegisterName(register.GetFullRegister()));

    private static Isil.IOperand? Operand(Instruction instruction, int index)
    {
        if (index >= instruction.OpCount) return null;
        if (instruction.GetOpKind(index) == OpKind.Register && instruction.GetOpRegister(index).IsGPR64())
            return RegisterOperand(instruction.GetOpRegister(index));
        if (instruction.GetOpKind(index) != OpKind.Memory || instruction.MemorySize.GetSize() != 8
            || instruction.SegmentPrefix is Register.FS or Register.GS || instruction.MemoryIndex != Register.None)
            return null;
        if (instruction.IsIPRelativeMemoryOperand)
            return new Isil.MemoryOperand(addend: unchecked((long)instruction.IPRelativeMemoryAddress)) { WidthBits = 64 };
        if (!instruction.MemoryBase.IsGPR64()) return null;
        return new Isil.MemoryOperand(RegisterOperand(instruction.MemoryBase), addend: unchecked((long)instruction.MemoryDisplacement64))
            { WidthBits = 64 };
    }
}
