using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using I = Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.InstructionSets;

// Capture complete vector loads once and retain four independent lanes.
// Scalar instructions replace the low lane; shuffles and stores retain all four.
internal static class X86ScalarVectorLanes
{
    internal static Dictionary<int, List<I.Instruction>> Find(IReadOnlyList<Instruction> body, MethodAnalysisContext context,
        Func<Instruction, int, I.IOperand> operand, Func<Instruction, int, I.IOperand> scalar,
        out Dictionary<int, List<I.Instruction>> afterCalls)
    {
        var result = new Dictionary<int, List<I.Instruction>>();
        afterCalls = new();
        if (context.AppContext.Binary is not PE { is32Bit: false } pe
            || !body.Any(instruction => instruction.Mnemonic == Mnemonic.Shufps)
            || context.UnderlyingPointer != 0 && body.Any(instruction => !pe.IsExceptionHandlerFree(instruction.IP)
                || !pe.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _))) return result;
        var available = new HashSet<string>(); var scalarAvailable = new HashSet<string>();
        var witnesses = new Dictionary<string, I.Register>(); var info = new InstructionInfoFactory(); var counter = 0;
        // Leave specialized packed-value recovery in charge when this method
        // has a vector consumer that this lane representation cannot express.
        // Once the complete consumer set is supported, missing definitions
        // must fail recovery rather than fall back to stale register values.
        if (body.Any(instruction => info.GetInfo(instruction).GetUsedRegisters().Any(used =>
                used.Register.GetFullRegister() is >= Register.ZMM0 and <= Register.ZMM31)
            && instruction.Mnemonic is not (Mnemonic.Movups or Mnemonic.Movdqu or Mnemonic.Movaps or Mnemonic.Movdqa
                or Mnemonic.Shufps or Mnemonic.Movss or Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss
                or Mnemonic.Divss or Mnemonic.Comiss or Mnemonic.Ucomiss))) return result;
        I.Register Lane(string register, int lane) => new(null, register + "_SCALAR_LANE_" + lane);
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index]; var rows = new List<I.Instruction>();
            var dest = instruction.Op0Kind == OpKind.Register ? X86Utils.GetRegisterName(instruction.Op0Register) : "";
            var source = instruction.Op1Kind == OpKind.Register ? X86Utils.GetRegisterName(instruction.Op1Register) : "";
            if (instruction.Mnemonic is Mnemonic.Movups or Mnemonic.Movdqu or Mnemonic.Movaps or Mnemonic.Movdqa
                && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16 && instruction.Op1Kind == OpKind.Memory
                && instruction.MemorySize.GetSize() == 16)
            {
                var capture = operand(instruction, 0);
                rows.Add(new(-1, I.OpCode.Move, capture, operand(instruction, 1)));
                for (var lane = 0; lane < 4; lane++) rows.Add(new(-1, I.OpCode.FloatExtract, Lane(dest, lane), capture, new I.Immediate(lane * 4)));
                available.Add(dest); scalarAvailable.Add(dest);
                var witness = new I.Register(null, dest + "_VECTOR_LAYOUT");
                rows.Add(new(-1, I.OpCode.Move, witness, capture)); witnesses[dest] = witness;
            }
            else if (instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movdqa or Mnemonic.Movdqu
                && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 16 && instruction.Op1Kind == OpKind.Register)
            {
                if (!available.Contains(source)) throw new DecompilerException("Cannot recover an unavailable complete native SIMD source");
                for (var lane = 0; lane < 4; lane++) rows.Add(new(-1, I.OpCode.Move, Lane(dest, lane), Lane(source, lane)));
                if (!witnesses.TryGetValue(source, out var witness)) return new();
                rows.Add(new(-1, I.OpCode.VectorCompose, operand(instruction, 0), witness, Lane(dest, 0), Lane(dest, 1), Lane(dest, 2), Lane(dest, 3)));
                witnesses[dest] = witness; available.Add(dest); scalarAvailable.Add(dest);
            }
            else if (instruction.Mnemonic == Mnemonic.Shufps && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register)
            {
                if (!available.Contains(dest) || !available.Contains(source)) throw new DecompilerException("Cannot recover an unavailable native SIMD shuffle input");
                var temps = new I.Register[4];
                for (var lane = 0; lane < 4; lane++)
                {
                    temps[lane] = new(null, "TEMP_VECTOR_SHUFFLE_" + (++counter));
                    rows.Add(new(-1, I.OpCode.Move, temps[lane], Lane(lane < 2 ? dest : source, (instruction.Immediate8 >> (lane * 2)) & 3)));
                }
                for (var lane = 0; lane < 4; lane++) rows.Add(new(-1, I.OpCode.Move, Lane(dest, lane), temps[lane]));
                var original = operand(instruction, 0);
                if (!witnesses.TryGetValue(dest, out var witness) && !witnesses.TryGetValue(source, out witness)) return new();
                rows.Add(new(-1, I.OpCode.VectorCompose, original, witness, Lane(dest, 0), Lane(dest, 1), Lane(dest, 2), Lane(dest, 3)));
                witnesses[dest] = witness;
            }
            else if (instruction.Mnemonic is Mnemonic.Movups or Mnemonic.Movdqu or Mnemonic.Movaps or Mnemonic.Movdqa
                && instruction.Op0Kind == OpKind.Memory && instruction.MemorySize.GetSize() == 16 && instruction.Op1Kind == OpKind.Register)
            {
                if (!available.Contains(source)) throw new DecompilerException("Cannot recover an unavailable complete native SIMD store");
                var composed = new I.Register(null, "TEMP_VECTOR_STORE_" + (++counter));
                if (!witnesses.TryGetValue(source, out var witness)) return new();
                rows.Add(new(-1, I.OpCode.VectorCompose, composed, witness, Lane(source, 0), Lane(source, 1), Lane(source, 2), Lane(source, 3)));
                rows.Add(new(-1, I.OpCode.Move, operand(instruction, 0), composed));
            }
            else if (instruction.Mnemonic == Mnemonic.Movss && instruction.Op0Kind == OpKind.Register)
            {
                if (instruction.Op1Kind == OpKind.Memory)
                {
                    rows.Add(new(-1, I.OpCode.Move, Lane(dest, 0), scalar(instruction, 1)));
                    // Legacy MOVSS from memory explicitly clears bits127:32.
                    for (var lane = 1; lane < 4; lane++) rows.Add(new(-1, I.OpCode.Move, Lane(dest, lane), new I.FloatLiteral(0)));
                    available.Add(dest); scalarAvailable.Add(dest);
                }
                else if (instruction.Op1Kind == OpKind.Register)
                {
                    if (!scalarAvailable.Contains(source)) throw new DecompilerException("Cannot recover an unavailable native SIMD scalar source");
                    rows.Add(new(-1, I.OpCode.Move, Lane(dest, 0), Lane(source, 0)));
                    scalarAvailable.Add(dest);
                }
                else return new();
                if (witnesses.TryGetValue(dest, out var witness))
                    rows.Add(new(-1, I.OpCode.VectorCompose, operand(instruction, 0), witness, Lane(dest, 0), Lane(dest, 1), Lane(dest, 2), Lane(dest, 3)));
                else rows.Add(new(-1, I.OpCode.Move, operand(instruction, 0), Lane(dest, 0)));
            }
            else if (instruction.Mnemonic == Mnemonic.Movss && instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register)
            {
                if (!scalarAvailable.Contains(source)) throw new DecompilerException("Cannot recover an unavailable native SIMD scalar store");
                rows.Add(new(-1, I.OpCode.Move, operand(instruction, 0), Lane(source, 0)));
            }
            else if (instruction.Mnemonic is Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss
                && instruction.Op0Kind == OpKind.Register && instruction.OpCount == 2)
            {
                if (!scalarAvailable.Contains(dest)) throw new DecompilerException("Cannot recover an unavailable native SIMD arithmetic input");
                I.IOperand right;
                if (instruction.Op1Kind == OpKind.Register)
                {
                    if (!scalarAvailable.Contains(source)) throw new DecompilerException("Cannot recover an unavailable native SIMD arithmetic source");
                    right = Lane(source, 0);
                }
                else if (instruction.Op1Kind == OpKind.Memory) right = scalar(instruction, 1);
                else return new();
                var op = instruction.Mnemonic switch
                {
                    Mnemonic.Addss => I.OpCode.Add,
                    Mnemonic.Subss => I.OpCode.Subtract,
                    Mnemonic.Mulss => I.OpCode.Multiply,
                    _ => I.OpCode.Divide
                };
                rows.Add(new(-1, op, Lane(dest, 0), Lane(dest, 0), right));
                if (witnesses.TryGetValue(dest, out var witness))
                    rows.Add(new(-1, I.OpCode.VectorCompose, operand(instruction, 0), witness, Lane(dest, 0), Lane(dest, 1), Lane(dest, 2), Lane(dest, 3)));
                else rows.Add(new(-1, I.OpCode.Move, operand(instruction, 0), Lane(dest, 0)));
            }
            else if (instruction.Mnemonic is Mnemonic.Comiss or Mnemonic.Ucomiss && instruction.Op0Kind == OpKind.Register)
            {
                if (!scalarAvailable.Contains(dest)) throw new DecompilerException("Cannot recover an unavailable native SIMD comparison input");
                I.IOperand right;
                if (instruction.Op1Kind == OpKind.Register)
                {
                    if (!scalarAvailable.Contains(source)) throw new DecompilerException("Cannot recover an unavailable native SIMD comparison source");
                    right = Lane(source, 0);
                }
                else if (instruction.Op1Kind == OpKind.Memory) right = scalar(instruction, 1);
                else return new();
                foreach (var (name, flag) in new[]{("ZF",I.IntegerFlag.Zero),("CF",I.IntegerFlag.Carry),("PF",I.IntegerFlag.Parity),
                    ("OF",I.IntegerFlag.Overflow),("SF",I.IntegerFlag.Sign)})
                    rows.Add(new(-1, I.OpCode.FloatCompareFlag, new I.Register(null, name), Lane(dest, 0), right, new I.Immediate(32), new I.Immediate((int)flag)));
            }
            else if (instruction.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // The original call is lifted normally. Undefined volatile
                // lane values are explicit producers and can disappear only
                // when SSA proves them unused.
                var invalidated = new List<I.Instruction>();
                var scalarReturn = instruction.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                    && context.AppContext.MethodsByAddress.TryGetValue(instruction.NearBranchTarget, out var targets)
                    && targets.Count == 1 && targets[0] is not ConcreteGenericMethodAnalysisContext
                    && targets[0].Name is not (".ctor" or ".cctor") && targets[0].ReturnType.FullName == "System.Single";
                for (var register = 0; register < 6; register++)
                {
                    var name = "xmm" + register;
                    for (var lane = 0; lane < 4; lane++)
                        invalidated.Add(register == 0 && lane == 0 && scalarReturn
                            ? new(-1, I.OpCode.Move, Lane(name, lane), new I.Register(null, name))
                            : new(-1, I.OpCode.UnknownValue, Lane(name, lane), new I.StringLiteral("volatile SIMD lane after a native call")));
                    available.Remove(name); scalarAvailable.Remove(name); witnesses.Remove(name);
                }
                if (scalarReturn) scalarAvailable.Add("xmm0");
                afterCalls[index] = invalidated;
            }
            else if (instruction.Mnemonic == Mnemonic.Ret && context.ReturnType.FullName == "System.Single")
            {
                if (!scalarAvailable.Contains("xmm0")) throw new DecompilerException("Cannot recover an unavailable native SIMD scalar return");
                rows.Add(new(-1, I.OpCode.Return, Lane("xmm0", 0)));
            }
            else if (info.GetInfo(instruction).GetUsedRegisters().Any(used => used.Register.GetFullRegister() is >= Register.ZMM0 and <= Register.ZMM31))
                return new();
            if (rows.Count != 0) result[index] = rows;
        }
        return result;
    }
}
