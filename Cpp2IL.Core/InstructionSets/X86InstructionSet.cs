using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.InstructionSets;

// This is honestly an X64InstructionSet by all means. Everything here screams "I AM X64".
public class X86InstructionSet : Cpp2IlInstructionSet
{
    private static readonly MasmFormatter Formatter = new();
    private static readonly StringOutput Output = new();
    private static readonly X64CallingConventionResolver CallingConventions = new();

    public override BaseCallingConventionResolver CallingConventionResolver => CallingConventions;

    private static ISIL.Immediate Imm(long value) => new(value);
    private static ISIL.Immediate Imm(ulong value) => new(unchecked((long)value));

    private static string FormatInstructionInternal(Instruction instruction)
    {
        Formatter.Format(instruction, Output);
        return Output.ToStringAndReset();
    }

    public static string FormatInstruction(Instruction instruction)
    {
        lock (Formatter)
        {
            return FormatInstructionInternal(instruction);
        }
    }

    public override BinarySlice GetRawBytesForMethod(MethodAnalysisContext context, bool isAttributeGenerator) => X86Utils.GetRawManagedOrCaCacheGenMethodBody(context.UnderlyingPointer, isAttributeGenerator, context.AppContext);

    public override BaseKeyFunctionAddresses CreateKeyFunctionAddressesInstance() => new X86KeyFunctionAddresses();

    public override string PrintAssembly(MethodAnalysisContext context)
    {
        lock (Formatter)
        {
            var insns = X86Utils.Iterate(context);

            return string.Join("\n", insns.Select(FormatInstructionInternal));
        }
    }

    public override List<ISIL.Instruction> GetIsilFromMethod(MethodAnalysisContext context)
    {
        return ConvertMethodInstructions(context, X86Utils.Iterate(context));
    }

    internal List<ISIL.Instruction> ConvertMethodInstructions(MethodAnalysisContext context, IEnumerable<Instruction> nativeInstructions,
        X86JumpTableRecovery.TableReader? tableReader = null, X86FlagInputs? flagInputs = null, bool? windows64HoistedImage = null)
    {
        var instructions = new List<ISIL.Instruction>();
        var addresses = new List<ulong>();

        var native = nativeInstructions.ToList();
        tableReader ??= context.AppContext.Binary is LibCpp2IL.PE.PE pe && !pe.is32Bit ? pe.TryReadReadOnlyUnrelocatedBytes : null;
        var hasRegisterJump = native.Any(i => i.Mnemonic == Mnemonic.Jmp && i.Op0Kind == OpKind.Register);
        var hoistedImage = windows64HoistedImage ?? (context.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false } windows
            && hasRegisterJump && windows.IsExceptionHandlerFree(context.UnderlyingPointer)
            && native.All(instruction => windows.IsExceptionHandlerFree(instruction.IP)
                && windows.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _)));
        var dispatches = tableReader != null && hasRegisterJump
            ? X86JumpTableRecovery.Find(native, tableReader, hoistedImage).ToDictionary(d => d.Lookup) : [];
        var nonReturning = X86NonReturningCalls.Find(context, native);
        var frame = X86StackFrameRecovery.Normalize(native, dispatches.Values.SelectMany(d => d.Targets), dispatches.Values.Select(d => d.Lookup + 2), nonReturning,
            context.AppContext.Binary is LibCpp2IL.PE.PE);
        native = frame.Native;
        var stackBarriers = X86StackBarrierRecovery.FindWithCalls(native, flagInputs ?? X86FlagInputs.ForBinary(context.AppContext.Binary),
            nonReturning, dispatches.Values.ToDictionary(dispatch => dispatch.Lookup + 2, dispatch => dispatch.Targets), context.AppContext.Binary is LibCpp2IL.PE.PE);
        var icallSites = X86NativeIcallSites.Find(native, context);
        foreach (var entry in X86NativeMethodInfoSites.Find(native, context))
            if (!icallSites.TryGetValue(entry.Key, out var previous) || NativeMethodInfoDispatchRecovery.SameMethod(previous, entry.Value))
                icallSites[entry.Key] = entry.Value;
            else
                icallSites.Remove(entry.Key);
        var packedSinglePairs = X86PackedSinglePairs.Find(native, context, icallSites);
        var localFloat4Packs = X86LocalFloat4Pack.Find(native, context, (instruction, operand) => ConvertOperand(instruction, operand),
            (instruction, operand) => ConvertScalarFloatOperand(instruction, operand, true, context), out var localFloat4Lane0Starts, dispatches, nonReturning);
        var scalarIntegerConversions = X86ScalarIntegerConversion.Find(native, context, dispatches, nonReturning, localFloat4Lane0Starts, packedSinglePairs, icallSites);
        var vectorByteShifts = X86VectorByteShifts.Find(native, context, (instruction, operand) => ConvertOperand(instruction, operand), icallSites);
        Func<Instruction, bool>? constantCode = null;
        if (context.UnderlyingPointer != 0)
            constantCode = context.AppContext.Binary is LibCpp2IL.PE.PE constantPe
                ? instruction => constantPe.TryReadReadOnlyExecutableBytes(instruction.IP, instruction.Length, out _)
                    && constantPe.TryReadReadOnlyUnrelocatedBytes(instruction.IP, instruction.Length, out _)
                : _ => false;
        var constantAddresses = X86ConstantEffectiveAddresses.Find(native, context.AppContext.Binary.is32Bit, constantCode);
        var scalarShuffleInputs = X86ScalarShuffleInputs.Find(native, context, packedSinglePairs);
        var scalarLaneShuffles = X86ScalarLaneShuffle.Find(native, context, packedSinglePairs, dispatches, nonReturning, icallSites);
        var pairScalarReads = new HashSet<int>(scalarLaneShuffles.Keys);
        var scalarDoubleDivisions = X86ScalarDoubleDivision.Find(native, context);
        var floatingBitwise = X86ScalarFloatingBitwise.Find(native, context, nonReturning, new HashSet<int>(scalarLaneShuffles.Keys), dispatches);
        var scalarVectorLanes = X86ScalarVectorLanes.Find(native, context, (instruction, operand) => ConvertOperand(instruction, operand),
            (instruction, operand) => ConvertScalarFloatOperand(instruction, operand, true, context), out var vectorAfterCalls);
        for (var index = 0; index < native.Count; index++)
        {
            if (stackBarriers.Contains(index))
                Append(new ISIL.Instruction(-1, ISIL.OpCode.MemoryBarrier), native[index].IP);
            else if (scalarVectorLanes.TryGetValue(index, out var vectorRows))
                foreach (var row in vectorRows) Append(row, native[index].IP);
            else if (localFloat4Packs.TryGetValue(index, out var float4Rows))
                foreach (var row in float4Rows) Append(row, native[index].IP);
            else if (constantAddresses.TryGetValue(index, out var addressBits))
            {
                var destination = ConvertOperand(native[index], 0);
                Append(native[index].Op0Register.GetSize() == 4
                    ? new ISIL.Instruction(-1, ISIL.OpCode.IntegerInsert, destination, destination, Imm(addressBits), Imm(32), Imm(0))
                    : new ISIL.Instruction(-1, ISIL.OpCode.Move, destination, Imm(addressBits)), native[index].IP);
            }
            else if (scalarIntegerConversions.Contains(index))
                Append(new ISIL.Instruction(-1, ISIL.OpCode.Int32ToFloatSingle,
                    new ISIL.Register(null, X86Utils.GetRegisterName(native[index].Op0Register)),
                    new ISIL.Register(null, X86Utils.GetRegisterName(native[index].Op1Register))), native[index].IP);
            else if (vectorByteShifts.TryGetValue(index, out var shiftRows))
                foreach (var row in shiftRows) Append(row, native[index].IP);
            else if (scalarShuffleInputs.TryGetValue(index, out var shuffled))
            {
                foreach (var instruction in shuffled) Append(instruction, native[index].IP);
            }
            else if (scalarLaneShuffles.TryGetValue(index, out var laneShuffled))
            {
                foreach (var instruction in laneShuffled) Append(instruction, native[index].IP);
            }
            else if (packedSinglePairs.Contains(index))
            {
                var destination = new ISIL.Register(null, X86Utils.GetRegisterName(native[index].Op0Register));
                Append(new ISIL.Instruction(-1, ISIL.OpCode.PackFloat32Pair, destination, destination,
                    new ISIL.Register(null, X86Utils.GetRegisterName(native[index].Op1Register))), native[index].IP);
            }
            else if (scalarDoubleDivisions.Contains(index))
            {
                var destination = ConvertOperand(native[index], 0);
                Append(new ISIL.Instruction(-1, ISIL.OpCode.Divide, destination, destination,
                    ConvertScalarFloatOperand(native[index], 1, false, context)), native[index].IP);
            }
            else if (floatingBitwise.TryGetValue(index, out var precision))
            {
                var destination = ConvertOperand(native[index], 0);
                var operation = native[index].Mnemonic is Mnemonic.Andps or Mnemonic.Andpd ? 0
                    : native[index].Mnemonic is Mnemonic.Orps or Mnemonic.Orpd ? 1 : 2;
                Append(new ISIL.Instruction(-1, ISIL.OpCode.FloatBitwise, destination, destination,
                    ConvertScalarFloatOperand(native[index], 1, precision == 32, context), Imm(operation), Imm(precision)), native[index].IP);
            }
            else if (frame.StackAssignments.TryGetValue(index, out var adjustment))
                Append(new ISIL.Instruction(-1, ISIL.OpCode.ShiftStack, Imm(adjustment)), native[index].IP);
            else if (dispatches.TryGetValue(index, out var dispatch))
            {
                EmitDispatch(dispatch);
                index += 2; // the original table load, addition and indirect jump
            }
            else
            {
                var start = instructions.Count;
                if (X86ScalarFloatResults.OutputPrecision(native[index].Mnemonic) is { } conversionPrecision
                    && !X86ScalarFloatResults.CanRepresent(native, index, context, conversionPrecision, dispatches, nonReturning, localFloat4Lane0Starts, packedSinglePairs, icallSites))
                {
                    if (X86ScalarFloatResults.IsLegacySingleArithmetic(native[index].Mnemonic)
                        && X86ScalarFloatResults.CanRepresent(native, index, context, 64, dispatches, nonReturning,
                            pairScalarReads, packedSinglePairs, icallSites, preserveSinglePair: true))
                    {
                        var destination = ConvertOperand(native[index], 0);
                        var high = new ISIL.Register(null, "TEMP_SINGLE_HIGH_" + index);
                        var low = new ISIL.Register(null, "TEMP_SINGLE_LOW_" + index);
                        var operation = native[index].Mnemonic switch
                        { Mnemonic.Addss => 0, Mnemonic.Subss => 1, Mnemonic.Mulss => 2, _ => 3 };
                        Append(new ISIL.Instruction(-1, ISIL.OpCode.FloatExtract, high, destination, Imm(4)), native[index].IP);
                        Append(new ISIL.Instruction(-1, ISIL.OpCode.FloatArithmetic, low, destination,
                            ConvertScalarFloatOperand(native[index], 1, true, context), Imm(operation), Imm(32)), native[index].IP);
                        Append(new ISIL.Instruction(-1, ISIL.OpCode.PackFloat32Pair, destination, low, high), native[index].IP);
                    }
                    else Append(new ISIL.Instruction(-1, ISIL.OpCode.NotImplemented,
                        new ISIL.StringLiteral("Unproven upper SIMD scalar result lanes: " + FormatInstruction(native[index]))), native[index].IP);
                }
                else
                {
                    var emitIndirectXmm0 = !context.AppContext.Binary.is32Bit
                        && native[index].FlowControl == FlowControl.IndirectCall
                        && IndirectCallMayReturnXmm0(native, index, context);
                    ConvertInstructionStatement(native[index], instructions, addresses, context, emitIndirectXmm0);
                }
                NormalizeDwordArithmetic(native[index], instructions, addresses);
                if (nonReturning.Contains(index))
                    for (var i = start; i < instructions.Count; i++)
                        if (instructions[i].IsCall) instructions[i].IsNonReturning = true;
            }
            if (scalarVectorLanes.Count != 0 && vectorAfterCalls.TryGetValue(index, out var invalidatedLanes))
            {
                var producer = instructions.LastOrDefault(instruction => instruction.IsCall);
                foreach (var lane in invalidatedLanes) { lane.NativeValueProducer = producer; Append(lane, native[index].IP); }
            }
        }

        void Append(ISIL.Instruction instruction, ulong address)
        {
            instruction.Index = instructions.Count;
            instructions.Add(instruction);
            addresses.Add(address);
        }

        void EmitDispatch(X86JumpTableRecovery.Dispatch dispatch)
        {
            var lookup = native[dispatch.Lookup];
            var selector = new ISIL.Register(null, X86Utils.GetRegisterName(dispatch.Selector));
            var condition = new ISIL.Register(null, $"NATIVE_SWITCH_{lookup.IP:X}_CONDITION");
            // Native dword writes clear the high half; MOVSXD/CDQE followed by
            // the unsigned range guard also establishes this exact valid index.
            Append(new ISIL.Instruction(-1, ISIL.OpCode.And, selector, selector, Imm(0xFFFFFFFFL)), lookup.IP);
            var stubs = dispatch.Targets.Select(_ => new ISIL.Instruction(-1, ISIL.OpCode.Nop)).ToArray();
            for (var entry = 0; entry < stubs.Length; entry++)
            {
                Append(new ISIL.Instruction(-1, ISIL.OpCode.CheckEqual, condition, selector, Imm(entry)), lookup.IP);
                Append(new ISIL.Instruction(-1, ISIL.OpCode.ConditionalJump, stubs[entry], condition), lookup.IP);
            }
            Append(new ISIL.Instruction(-1, ISIL.OpCode.Jump, Imm(dispatch.DefaultTarget)), lookup.IP);
            for (var entry = 0; entry < stubs.Length; entry++)
            {
                Append(stubs[entry], lookup.IP);
                var constantLoad = Instruction.Create(Code.Mov_r32_imm32, dispatch.Destination, dispatch.Rvas[entry]);
                constantLoad.IP = lookup.IP;
                ConvertInstructionStatement(constantLoad, instructions, addresses, context);
                ConvertInstructionStatement(native[dispatch.Lookup + 1], instructions, addresses, context);
                // ADD originally set the physical flags. Its proven constant operands
                // give exact flags, even when a case reads them before another CMP.
                foreach (var (name, value) in X86JumpTableRecovery.AddFlags(dispatch.ImageBase, dispatch.Rvas[entry]))
                    Append(new ISIL.Instruction(-1, ISIL.OpCode.CheckEqual, new ISIL.Register(null, name), Imm(value), Imm(1)), lookup.IP);
                Append(new ISIL.Instruction(-1, ISIL.OpCode.Jump, Imm(dispatch.Targets[entry])), lookup.IP);
            }
        }

        // Add return if the function doesn't end with one already
        if (instructions.Count > 0 && instructions[^1].OpCode != ISIL.OpCode.Return)
        {
            var index = instructions[^1].Index + 1;

            if (context.IsVoid)
                instructions.Add(new ISIL.Instruction(index, ISIL.OpCode.Return));
            else if (context.ReturnType.FullName is "System.Single" or "System.Double")
                instructions.Add(new ISIL.Instruction(index, ISIL.OpCode.Return, new ISIL.Register(null, "xmm0")));
            else
                instructions.Add(new ISIL.Instruction(index, ISIL.OpCode.Return, new ISIL.Register(null, "rax")));
        }

        // fix branches
        for (var i = 0; i < instructions.Count; i++)
        {
            var instruction = instructions[i];

            if (instruction.OpCode != ISIL.OpCode.Jump && instruction.OpCode != ISIL.OpCode.ConditionalJump)
                continue;

            if (instruction.Operands[0] is not ISIL.Immediate immediateTarget)
                continue; // a generated dispatch edge already references its exact stub
            var targetAddress = immediateTarget.UnsignedValue;
            var targetIndex = addresses.FindIndex(addr => addr == targetAddress);

            if (targetIndex == -1)
            {
                instruction.OpCode = ISIL.OpCode.Invalid;
                instruction.SetOperands(new ISIL.StringLiteral($"Jump target not found in method: 0x{targetAddress:X4}"));
                continue;
            }

            var targetInstruction = instructions[targetIndex];

            instruction.SetOperand(0, targetInstruction);
        }

        return instructions;
    }

    public override List<ISIL.IOperand> GetParameterOperandsFromMethod(MethodAnalysisContext context)
    {
        return CallingConventions.ResolveForManagedAtEntry(context).ToList();
    }

    public override ulong GetThunkTarget(ApplicationAnalysisContext context, ulong thunkAddress)
    {
        var binary = context.Binary;

        if (!binary.TryMapVirtualAddressToRaw(thunkAddress, out var rawAddress))
            return 0;

        var raw = binary.GetRawBinaryContent();
        var length = (int)Math.Min(32, raw.Length - rawAddress);
        if (length <= 0)
            return 0;

        var decoder = Decoder.Create(binary.is32Bit ? 32 : 64, new ByteArrayCodeReader(raw.Slice((int)rawAddress, length).ToArray()), thunkAddress);
        var headerSize = (ulong)(2 * binary.PointerSizeBytes);
        var sawAdjust = false;

        // Only follow genuine IL2CPP adjustor thunks: optional NOPs, at most one `add/lea thisReg, 2*ptrSize`
        // (unboxing offset adjustment), followed immediately by a near unconditional `jmp`.
        // Reject tail-call forwarding wrappers (e.g. `mov rcx, rdx; mov rax, [r8+38h]; ...; jmp otherMethod`)
        // so MethodsByAddress is never polluted with a different method's entry point.
        for (var i = 0; i < 4; i++)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid) return 0;

            if (instruction.FlowControl == FlowControl.UnconditionalBranch && instruction.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                return instruction.NearBranchTarget;

            if (instruction.Mnemonic == Mnemonic.Nop)
                continue;

            if (!sawAdjust && IsAdjustorOffsetInstruction(instruction, headerSize, binary.is32Bit))
            {
                sawAdjust = true;
                continue;
            }

            return 0;
        }

        return 0;

        static bool IsAdjustorOffsetInstruction(Instruction ins, ulong expectedDelta, bool is32Bit)
        {
            if (ins.Op0Kind != OpKind.Register) return false;
            var r = ins.Op0Register;
            var validReg = is32Bit ? r is Register.ECX or Register.EDX : r is Register.RCX or Register.RDX or Register.RDI or Register.RSI;
            if (!validReg) return false;
            if (ins.Mnemonic == Mnemonic.Add && ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == expectedDelta)
                return true;
            if (ins.Mnemonic == Mnemonic.Sub && ins.Op1Kind.IsImmediate() && unchecked((long)ins.GetImmediate(1)) == -(long)expectedDelta)
                return true;
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op1Kind == OpKind.Memory && ins.MemoryBase == r
                && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == expectedDelta)
                return true;
            return false;
        }
    }

    public override ulong GetPureJumpTarget(ApplicationAnalysisContext context, ulong address)
    {
        if (address == 0) return 0;
        var binary = context.Binary;
        if (!binary.TryMapVirtualAddressToRaw(address, out var rawAddress)) return 0;
        var raw = binary.GetRawBinaryContent();
        var length = (int)Math.Min(16, raw.Length - rawAddress);
        if (length <= 0) return 0;
        var decoder = Decoder.Create(binary.is32Bit ? 32 : 64, new ByteArrayCodeReader(raw.Slice((int)rawAddress, length).ToArray()), address);
        var instruction = decoder.Decode();
        if (!instruction.IsInvalid
            && instruction.FlowControl == FlowControl.UnconditionalBranch
            && instruction.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
            return instruction.NearBranchTarget;
        return 0;
    }

    public override ulong GetInternalCallTarget(MethodAnalysisContext method)
    {
        var start = GetPointerForMethod(method);
        var length = method.RawBytes.Length;

        if (start == 0 || length == 0)
            return 0;

        var decoder = Decoder.Create(method.AppContext.Binary.is32Bit ? 32 : 64, new ByteArrayCodeReader(method.RawBytes.ToArray()), start);
        var target = 0ul;

        while (decoder.IP < start + (ulong)length)
        {
            var instruction = decoder.Decode();

            if (instruction.FlowControl != FlowControl.UnconditionalBranch || instruction.Op0Kind is not (OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64))
                continue;

            var branch = instruction.NearBranchTarget;

            if (branch >= start && branch < start + (ulong)length)
                continue; // ordinary control flow within the stub

            if (target != 0 && target != branch)
                return 0;

            target = branch;
        }

        return target;
    }

    public override (IReadOnlyList<ulong> DataReferences, IReadOnlyList<ulong> CallTargets) InspectPotentialThrowHelper(ApplicationAnalysisContext context, ulong address)
    {
        Iced.Intel.InstructionList body;
        try
        {
            body = X86Utils.GetMethodBodyAtVirtAddressNew(address, true, context);
        }
        catch
        {
            return ([], []);
        }

        var dataReferences = new List<ulong>();
        var callTargets = new List<ulong>();

        foreach (var insn in body)
        {
            if (insn.Mnemonic == Mnemonic.Lea && insn.IsIPRelativeMemoryOperand)
                dataReferences.Add(insn.IPRelativeMemoryAddress);
            else if (insn.Mnemonic == Mnemonic.Call && insn.Op0Kind == OpKind.NearBranch64)
                callTargets.Add(insn.NearBranchTarget);
        }

        return (dataReferences, callTargets);
    }

    internal List<ISIL.Instruction> GetIsilFromInstruction(Instruction instruction)
    {
        var instructions = new List<ISIL.Instruction>();
        var addresses = new List<ulong>();
        ConvertInstructionStatement(instruction, instructions, addresses, null!);
        NormalizeDwordArithmetic(instruction, instructions, addresses);
        return instructions;
    }

    private static bool IndirectCallMayReturnXmm0(IReadOnlyList<Instruction> body, int callIndex, MethodAnalysisContext context)
    {
        if (callIndex + 1 >= body.Count) return false;
        var byIp = new Dictionary<ulong, int>(body.Count);
        for (var i = 0; i < body.Count; i++) byIp[body[i].IP] = i;
        var xmm0Full = Register.XMM0.GetFullRegister();
        var info = new InstructionInfoFactory();
        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        queue.Enqueue(callIndex + 1);
        var visits = 0;
        while (queue.Count > 0 && ++visits <= 256)
        {
            var idx = queue.Dequeue();
            if (idx < 0 || idx >= body.Count || !visited.Add(idx)) continue;
            var ins = body[idx];
            if (ins.IsInvalid) continue;
            if (ins.FlowControl == FlowControl.Return)
            {
                if (context.ReturnType.FullName is "System.Single" or "System.Double") return true;
                continue;
            }
            if (ins.Mnemonic is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register && ins.Op0Register.GetFullRegister() == xmm0Full)
                continue;
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (ins.FlowControl == FlowControl.Call && ins.Op0Kind == OpKind.NearBranch64
                    && context.AppContext.MethodsByAddress.TryGetValue(ins.NearBranchTarget, out var targets))
                {
                    foreach (var t in targets)
                        if (context.AppContext.InstructionSet.GetParameterOperandsFromMethod(t)
                            .Any(op => op is ISIL.Register r && r.Name == "xmm0"))
                            return true;
                }
                continue;
            }
            var reads = false;
            var fullWrite = false;
            foreach (var used in info.GetInfo(ins).GetUsedRegisters())
            {
                if (used.Register.GetFullRegister() != xmm0Full) continue;
                var preservesUpper = ins.Mnemonic is Mnemonic.Movss or Mnemonic.Movsd && ins.Op1Kind == OpKind.Register;
                if (used.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                {
                    if (!(preservesUpper && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == xmm0Full
                        && ins.Op1Register.GetFullRegister() != xmm0Full))
                        reads = true;
                }
                else if (used.Access == OpAccess.Write && used.Register.GetSize() >= 16
                    && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == xmm0Full)
                {
                    fullWrite = true;
                }
            }
            if (reads) return true;
            if (fullWrite) continue;
            if (ins.FlowControl == FlowControl.Next)
            {
                queue.Enqueue(idx + 1);
            }
            else if (ins.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (ins.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64 && byIp.TryGetValue(ins.NearBranchTarget, out var t))
                    queue.Enqueue(t);
            }
            else if (ins.FlowControl == FlowControl.ConditionalBranch)
            {
                queue.Enqueue(idx + 1);
                if (ins.Op0Kind is OpKind.NearBranch32 or OpKind.NearBranch64 && byIp.TryGetValue(ins.NearBranchTarget, out var t))
                    queue.Enqueue(t);
            }
        }
        return false;
    }

    private void NormalizeDwordArithmetic(Instruction instruction, List<ISIL.Instruction> instructions, List<ulong> addresses)
    {
        if (instruction.Op0Kind != OpKind.Register || instruction.Op0Register.GetSize() != 4
            || instruction.Mnemonic != Mnemonic.Lea
            || instructions.Count == 0 || instructions[^1].OpCode == ISIL.OpCode.NotImplemented)
            return;
        // These native EAX-family writes replace the low dword and clear the
        // high half even when a later instruction observes the full register.
        var destination = ConvertOperand(instruction, 0);
        addresses.Add(instruction.IP);
        instructions.Add(new ISIL.Instruction(instructions.Count, ISIL.OpCode.IntegerInsert,
            destination, destination, destination, Imm(32), Imm(0)));
    }

    private void ConvertInstructionStatement(Instruction instruction, List<ISIL.Instruction> instructions, List<ulong> addresses, MethodAnalysisContext context, bool emitIndirectXmm0Placeholder = false)
    {
        var callNoReturn = false;
        int operandSize;

        ISIL.Instruction Add(ulong address, ISIL.OpCode opCode, params List<ISIL.IOperand> operands)
        {
            addresses.Add(address);
            var newInstruction = new ISIL.Instruction(instructions.Count, opCode, operands);
            instructions.Add(newInstruction);
            return newInstruction;
        }

        // Preserve all the argument registers as we don't know which ones are used
        void AddIndirectCall(Instruction source)
        {
            var call = Add(source.IP, ISIL.OpCode.IndirectCall, ConvertOperand(source, 0), new ISIL.Register(null, "rax") /* return value */);
            CallingConventions.AddUnmanagedArguments(call, context.AppContext, source.IP);
            if (emitIndirectXmm0Placeholder)
            {
                // On 64-bit x86, xmm0 is volatile and holds floating-point return values.
                // Emitting a linked UnknownValue only when xmm0 is actually read downstream gives
                // SSA a distinct xmm0 version for float/double indirect calls without polluting non-float calls.
                Add(source.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, "xmm0"),
                    new ISIL.StringLiteral("floating return register of an indirect call")).NativeValueProducer = call;
            }
        }
        
        // Preserve all the argument registers as we don't know which ones are used
        void AddIndirectJmp(Instruction source)
        {
            var call = Add(source.IP, ISIL.OpCode.IndirectJump, ConvertOperand(source, 0), new ISIL.Register(null, "rax") /* return value */);
            CallingConventions.AddUnmanagedArguments(call, context.AppContext, source.IP);
        }

        // Never lower an unimplemented locked operation as an ordinary store.
        if (instruction.HasLockPrefix && instruction.Mnemonic is not (Mnemonic.Or or Mnemonic.Cmpxchg))
        {
            Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral("Unsupported locked operation: " + FormatInstruction(instruction)));
            return;
        }

        switch (instruction.Mnemonic)
        {
            case Mnemonic.Mov:
            case Mnemonic.Movaps: // Movaps is basically just a mov but with the potential future detail that the size is dependent on reg size
            case Mnemonic.Movups: // Movaps but unaligned
            case Mnemonic.Movd: // Mov but specifically dword
            case Mnemonic.Movq: // Mov but specifically qword
            case Mnemonic.Movdqa: // Movaps but multiple integers at once in theory
            case Mnemonic.Cvtdq2pd: // int to double
            case Mnemonic.Movdqu: // DEST[127:0] := SRC[127:0]
                if (instruction.Mnemonic == Mnemonic.Movq && instruction.Op0Kind == OpKind.Register
                    && instruction.Op0Register.IsGPR64() && instruction.Op1Kind == OpKind.Register && instruction.Op1Register.GetSize() == 16)
                {
                    Add(instruction.IP, ISIL.OpCode.IntegerExtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), Imm(64), Imm(0), Imm(0));
                    break;
                }
                if (instruction.Mnemonic == Mnemonic.Movd && instruction.Op0Kind == OpKind.Register
                    && instruction.Op0Register.IsGPR32() && instruction.Op1Kind == OpKind.Register && instruction.Op1Register.GetSize() == 16)
                {
                    Add(instruction.IP, ISIL.OpCode.IntegerExtract, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), Imm(32), Imm(0), Imm(0));
                    break;
                }
                if (instruction.Mnemonic == Mnemonic.Mov && (instruction.Op0Kind == OpKind.Register
                        && (instruction.Op0Register.IsGPR8() || instruction.Op0Register.IsGPR16())
                    || instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register
                        && instruction.Op1Register is Register.AH or Register.BH or Register.CH or Register.DH))
                {
                    var width = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() * 8 : 8;
                    var moveDestination = ConvertOperand(instruction, 0);
                    var moveSource = ConvertOperand(instruction, 1);
                    if (moveSource is ISIL.MemoryOperand or ISIL.StackOffset)
                    {
                        var read = new ISIL.Register(null, "TEMP_MOV_READ");
                        Add(instruction.IP, ISIL.OpCode.Move, read, moveSource);
                        moveSource = read;
                    }
                    var moveBits = new ISIL.Register(null, "TEMP_MOV_BITS");
                    var moveSourceOffset = instruction.Op1Kind == OpKind.Register
                        && instruction.Op1Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
                    Add(instruction.IP, ISIL.OpCode.IntegerExtract, moveBits, moveSource, Imm(width), Imm(moveSourceOffset), Imm(0));
                    if (instruction.Op0Kind == OpKind.Register)
                    {
                        var moveDestinationOffset = instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
                        Add(instruction.IP, ISIL.OpCode.IntegerInsert, moveDestination, moveDestination, moveBits, Imm(width), Imm(moveDestinationOffset));
                    }
                    else Add(instruction.IP, ISIL.OpCode.Move, moveDestination, moveBits);
                    break;
                }
                if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.IsGPR32()
                    && (instruction.Op1Kind.IsImmediate() || instruction.Op1Kind == OpKind.Memory
                        || instruction.Op1Kind == OpKind.Register && instruction.Op1Register.IsGPR32()))
                {
                    var wordDestination = ConvertOperand(instruction, 0);
                    Add(instruction.IP, ISIL.OpCode.IntegerInsert, wordDestination, wordDestination, ConvertOperand(instruction, 1), Imm(32), Imm(0));
                    break;
                }
                Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1));
                break;
            case Mnemonic.Movzx:
            case Mnemonic.Movsx:
            case Mnemonic.Movsxd:
                AddIntegerExtension();
                break;
            case Mnemonic.Movss: // scalar single - as a move, but a load from a constant address is a float literal
            case Mnemonic.Movsd: // scalar double
                Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertScalarFloatOperand(instruction, 1, instruction.Mnemonic == Mnemonic.Movss, context));
                break;
            case Mnemonic.Cvtsi2ss:
            case Mnemonic.Cvtsi2sd:
            case Mnemonic.Vcvtsi2ss:
            case Mnemonic.Vcvtsi2sd:
                var integerSource = instruction.OpCount - 1;
                var integerWidth = instruction.GetOpKind(integerSource) == OpKind.Register
                    ? instruction.GetOpRegister(integerSource).GetSize() * 8 : instruction.MemorySize.GetSize() * 8;
                Add(instruction.IP, ISIL.OpCode.IntegerToFloat, ConvertOperand(instruction, 0), ConvertOperand(instruction, integerSource),
                    Imm(integerWidth), Imm(instruction.Mnemonic is Mnemonic.Cvtsi2ss or Mnemonic.Vcvtsi2ss ? 32 : 64));
                break;
            case Mnemonic.Cvtss2sd:
            case Mnemonic.Cvtsd2ss:
            case Mnemonic.Vcvtss2sd:
            case Mnemonic.Vcvtsd2ss:
                var widening = instruction.Mnemonic is Mnemonic.Cvtss2sd or Mnemonic.Vcvtss2sd;
                Add(instruction.IP, ISIL.OpCode.FloatConvert, ConvertOperand(instruction, 0),
                    ConvertScalarFloatOperand(instruction, instruction.OpCount - 1, widening, context),
                    Imm(widening ? 32 : 64), Imm(widening ? 64 : 32));
                break;
            case Mnemonic.Cvtps2pd:
            case Mnemonic.Vcvtps2pd:
            case Mnemonic.Cvtpd2ps:
            case Mnemonic.Vcvtpd2ps:
                if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                    && instruction.Op0Register.GetSize() == 16 && instruction.Op1Register.GetSize() == 16)
                {
                    var packedWidening = instruction.Mnemonic is Mnemonic.Cvtps2pd or Mnemonic.Vcvtps2pd;
                    Add(instruction.IP, ISIL.OpCode.FloatConvert, ConvertOperand(instruction, 0),
                        ConvertOperand(instruction, instruction.OpCount - 1),
                        Imm(packedWidening ? 32 : 64), Imm(packedWidening ? 64 : 32));
                }
                else
                {
                    Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                }
                break;
            case Mnemonic.Cvttss2si:
            case Mnemonic.Cvttsd2si:
            case Mnemonic.Vcvttss2si:
            case Mnemonic.Vcvttsd2si:
                var singleConversion = instruction.Mnemonic is Mnemonic.Cvttss2si or Mnemonic.Vcvttss2si;
                Add(instruction.IP, ISIL.OpCode.FloatToInteger, ConvertOperand(instruction, 0),
                    ConvertScalarFloatOperand(instruction, 1, singleConversion, context),
                    Imm(singleConversion ? 32 : 64), Imm(instruction.Op0Register.GetSize() * 8));
                break;
            case Mnemonic.Cbw: // AX := sign-extend AL
                AddAccumulatorSignExtension(8, 16);
                break;
            case Mnemonic.Cwde: // EAX := sign-extend AX
                AddAccumulatorSignExtension(16, 32);
                break;
            case Mnemonic.Cdqe: // RAX := sign-extend EAX
                AddAccumulatorSignExtension(32, 64);
                break;
            case Mnemonic.Cwd: // DX:AX := sign-extend AX
                AddDividendSignExtension(16);
                break;
            case Mnemonic.Cdq: // EDX:EAX := sign-extend EAX
                AddDividendSignExtension(32);
                break;
            case Mnemonic.Cqo: // RDX:RAX := sign-extend RAX
                AddDividendSignExtension(64);
                break;
            case Mnemonic.Lea:
                var destination = ConvertOperand(instruction, 0);

                // RIP-relative LEA is effectively loading the absolute address.
                if (instruction.IsIPRelativeMemoryOperand)
                {
                    Add(instruction.IP, ISIL.OpCode.Move, destination, Imm((long)instruction.IPRelativeMemoryAddress));
                    return;
                }

                // Stack-address LEA keeps stack semantics represented as address-of stack slot.
                if (instruction is { MemoryBase: Register.RSP, MemoryIndex: Register.None })
                {
                    Add(instruction.IP, ISIL.OpCode.Move, destination, ConvertOperand(instruction, 1, true));
                    return;
                }

                // Absolute-address LEA also computes a value rather than loading from memory.
                if (instruction.MemoryBase == Register.None && instruction.MemoryIndex == Register.None)
                {
                    Add(instruction.IP, ISIL.OpCode.Move, destination, Imm((long)instruction.MemoryDisplacement64));
                    return;
                }

                if (instruction.MemoryIndex != Register.None)
                {
                    ISIL.IOperand? baseRegister = instruction.MemoryBase != Register.None
                        ? new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase))
                        : null;
                    var indexRegister = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryIndex));
                    var source = (ISIL.IOperand)indexRegister;

                    if (instruction.MemoryIndexScale > 1)
                    {
                        if (baseRegister != null)
                        {
                            var temp = new ISIL.Register(null, "TEMP");
                            Add(instruction.IP, ISIL.OpCode.Multiply, temp, indexRegister, Imm(instruction.MemoryIndexScale));
                            source = temp;
                        }
                        else
                        {
                            Add(instruction.IP, ISIL.OpCode.Multiply, destination, indexRegister, Imm(instruction.MemoryIndexScale));
                            source = destination;
                        }
                    }

                    if (baseRegister != null)
                        Add(instruction.IP, ISIL.OpCode.Add, destination, baseRegister, source);
                    else if (!ReferenceEquals(source, destination))
                        Add(instruction.IP, ISIL.OpCode.Move, destination, source);

                    var displacement = unchecked((long)instruction.MemoryDisplacement64);
                    if (displacement > 0)
                        Add(instruction.IP, ISIL.OpCode.Add, destination, destination, Imm(displacement));
                    else if (displacement < 0)
                        Add(instruction.IP, ISIL.OpCode.Subtract, destination, destination, Imm(-displacement));

                    return;
                }

                if (instruction.MemoryBase != Register.None && instruction.MemoryBase != Register.RSP)
                {
                    var baseRegister = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase));
                    var displacement = unchecked((long)instruction.MemoryDisplacement64);

                    if (displacement == 0)
                        Add(instruction.IP, ISIL.OpCode.Move, destination, baseRegister);
                    else if (displacement > 0)
                        Add(instruction.IP, ISIL.OpCode.Add, destination, baseRegister, Imm(displacement));
                    else
                        Add(instruction.IP, ISIL.OpCode.Subtract, destination, baseRegister, Imm(-displacement));

                    return;
                }

                Add(instruction.IP, ISIL.OpCode.Move, destination, ConvertOperand(instruction, 1, true));
                break;
            case Mnemonic.Xor:
                AddIntegerLogical(ISIL.OpCode.Xor);
                break;
            case Mnemonic.Xorps: //xorps is just floating point xor
            case Mnemonic.Xorpd:
            case Mnemonic.Pxor:
                if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
                    Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), instruction.Op0Register.GetSize() == 16
                        ? new ISIL.VectorZeroLiteral() : Imm(0));
                else
                    goto default;
                break;
            case Mnemonic.Shl: // unsigned shift
            case Mnemonic.Sal: // signed shift
            case Mnemonic.Shr: // unsigned shift
            case Mnemonic.Sar: // signed shift
                AddIntegerShift();
                break;
            case Mnemonic.And:
                AddIntegerLogical(ISIL.OpCode.And);
                break;
            case Mnemonic.Andps:
            case Mnemonic.Andpd:
            case Mnemonic.Orps:
            case Mnemonic.Orpd:
                // Packed consumers require their original lanes and memory access.
                goto default;
            case Mnemonic.Or:
                if (instruction.HasLockPrefix)
                {
                    var width = instruction.MemorySize.GetSize() * 8;
                    if (instruction.Op0Kind != OpKind.Memory || width is not (32 or 64))
                    {
                        Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral("Unsupported atomic OR: " + FormatInstruction(instruction)));
                        break;
                    }
                    var updated = new ISIL.Register(null, "TEMP_ATOMIC_OR_RESULT");
                    Add(instruction.IP, ISIL.OpCode.AtomicOr, updated, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1), Imm(width));
                    EmitIntegerFlags(updated, updated, width, true);
                    break;
                }
                AddIntegerLogical(ISIL.OpCode.Or);
                break;
            case Mnemonic.Mfence:
                Add(instruction.IP, ISIL.OpCode.MemoryBarrier);
                break;
            case Mnemonic.Sqrtss:
            case Mnemonic.Vsqrtss:
                {
                    var srcIdx = instruction.OpCount == 3 ? 2 : 1;
                    Add(instruction.IP, ISIL.OpCode.FloatSqrt, ConvertOperand(instruction, 0), ConvertScalarFloatOperand(instruction, srcIdx, true, context), Imm(32));
                    break;
                }
            case Mnemonic.Sqrtsd:
            case Mnemonic.Vsqrtsd:
            case Mnemonic.Sqrtpd:
                {
                    var srcIdx = instruction.OpCount == 3 ? 2 : 1;
                    Add(instruction.IP, ISIL.OpCode.FloatSqrt, ConvertOperand(instruction, 0), ConvertScalarFloatOperand(instruction, srcIdx, false, context), Imm(64));
                    break;
                }
            case Mnemonic.Bt:
            case Mnemonic.Btc:
                if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() is 2 or 4 or 8)
                {
                    var width = instruction.Op0Register.GetSize() * 8;
                    var dest = ConvertOperand(instruction, 0);
                    var bit = ConvertOperand(instruction, 1);
                    var srcBits = new ISIL.Register(null, "TEMP_BT_SRC");
                    var shift = new ISIL.Register(null, "TEMP_BT_SHIFT");
                    var shifted = new ISIL.Register(null, "TEMP_BT_VAL");
                    Add(instruction.IP, ISIL.OpCode.IntegerExtract, srcBits, dest, Imm(width), Imm(0), Imm(0));
                    Add(instruction.IP, ISIL.OpCode.And, shift, bit, Imm(width - 1));
                    Add(instruction.IP, ISIL.OpCode.ShiftRightUnsigned, shifted, srcBits, shift);
                    Add(instruction.IP, ISIL.OpCode.And, new ISIL.Register(null, "CF"), shifted, Imm(1));
                    Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, "OF"));
                    Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, "SF"));
                    Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, "ZF"));
                    Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, "PF"));
                    if (instruction.Mnemonic == Mnemonic.Btc)
                    {
                        var mask = new ISIL.Register(null, "TEMP_BTC_MASK");
                        var updated = new ISIL.Register(null, "TEMP_BTC_NEW");
                        Add(instruction.IP, ISIL.OpCode.ShiftLeft, mask, Imm(1), shift);
                        Add(instruction.IP, ISIL.OpCode.Xor, updated, srcBits, mask);
                        Add(instruction.IP, ISIL.OpCode.IntegerInsert, dest, dest, updated, Imm(width), Imm(0));
                    }
                    break;
                }
                goto default;
            case Mnemonic.Bts: // CF = old bit, then set it
                {
                    var dest = ConvertOperand(instruction, 0);
                    var bit = ConvertOperand(instruction, 1);
                    var temp = new ISIL.Register(null, "TEMP");
                    Add(instruction.IP, ISIL.OpCode.ShiftRight, temp, dest, bit);
                    Add(instruction.IP, ISIL.OpCode.And, new ISIL.Register(null, "CF"), temp, Imm(1));
                    Add(instruction.IP, ISIL.OpCode.ShiftLeft, temp, Imm(1), bit);
                    Add(instruction.IP, ISIL.OpCode.Or, dest, dest, temp);
                    break;
                }
            case Mnemonic.Btr: // CF = old bit, then clear it
                {
                    var dest = ConvertOperand(instruction, 0);
                    var bit = ConvertOperand(instruction, 1);
                    var temp = new ISIL.Register(null, "TEMP");
                    Add(instruction.IP, ISIL.OpCode.ShiftRight, temp, dest, bit);
                    Add(instruction.IP, ISIL.OpCode.And, new ISIL.Register(null, "CF"), temp, Imm(1));
                    Add(instruction.IP, ISIL.OpCode.ShiftLeft, temp, Imm(1), bit);
                    Add(instruction.IP, ISIL.OpCode.BitwiseNot, temp, temp); // temp = ~(1 << bit)
                    Add(instruction.IP, ISIL.OpCode.And, dest, dest, temp);
                    break;
                }
            case Mnemonic.Not:
                AddIntegerUnary(false);
                break;
            case Mnemonic.Neg: // dest := -dest
                AddIntegerUnary(true);
                break;
            case Mnemonic.Imul:
            case Mnemonic.Mul:
                if (instruction.OpCount == 1)
                {
                    var size = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();
                    if (size is not (1 or 2 or 4 or 8)) goto default;
                    AddWideMultiply(size * 8, instruction.Mnemonic == Mnemonic.Imul);
                    break;
                }
                else if (instruction.Mnemonic == Mnemonic.Imul && instruction.OpCount is 2 or 3)
                    AddTruncatedMultiply();
                else
                    goto default;

                break;
            case Mnemonic.Idiv:
            case Mnemonic.Div:
                {
                    var divisorSize = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();

                    if (divisorSize is not (1 or 2 or 4 or 8))
                        goto default;
                    AddWideDivide(divisorSize * 8, instruction.Mnemonic == Mnemonic.Idiv);
                    break;
                }
            case Mnemonic.Addss:
            case Mnemonic.Subss:
            case Mnemonic.Mulss:
            case Mnemonic.Divss:
            case Mnemonic.Vaddss:
            case Mnemonic.Vsubss:
            case Mnemonic.Vmulss:
            case Mnemonic.Vdivss:
            case Mnemonic.Addsd:
            case Mnemonic.Subsd:
            case Mnemonic.Mulsd:
            case Mnemonic.Divsd:
            case Mnemonic.Vaddsd:
            case Mnemonic.Vsubsd:
            case Mnemonic.Vmulsd:
            case Mnemonic.Vdivsd:
                var arithmeticPrecision = X86ScalarFloatResults.OutputPrecision(instruction.Mnemonic)!.Value;
                var singleArithmetic = arithmeticPrecision == 32;
                var floatOperation = instruction.Mnemonic is Mnemonic.Addss or Mnemonic.Vaddss or Mnemonic.Addsd or Mnemonic.Vaddsd ? 0
                    : instruction.Mnemonic is Mnemonic.Subss or Mnemonic.Vsubss or Mnemonic.Subsd or Mnemonic.Vsubsd ? 1
                    : instruction.Mnemonic is Mnemonic.Mulss or Mnemonic.Vmulss or Mnemonic.Mulsd or Mnemonic.Vmulsd ? 2 : 3;
                var floatLeft = instruction.OpCount == 3 ? ConvertScalarFloatOperand(instruction, 1, singleArithmetic, context) : ConvertOperand(instruction, 0);
                Add(instruction.IP, ISIL.OpCode.FloatArithmetic, ConvertOperand(instruction, 0), floatLeft,
                    ConvertScalarFloatOperand(instruction, instruction.OpCount - 1, singleArithmetic, context), Imm(floatOperation), Imm(arithmeticPrecision));
                break;

            case Mnemonic.Ret:
                // TODO: Verify correctness of operation with Vectors.

                // On x32, this will require better engineering since ulongs are handled somehow differently (return in 2 registers, I think?)
                // The x64 prototype should work.
                // Are st* registers even used in il2cpp games?

                if (context.IsVoid)
                    Add(instruction.IP, ISIL.OpCode.Return);
                else if (context.ReturnType.FullName == "System.Single")
                {
                    // A packed qword still returns only its low float bits.
                    var returned = new ISIL.Register(null, "TEMP_SINGLE_RETURN");
                    Add(instruction.IP, ISIL.OpCode.FloatConvert, returned, new ISIL.Register(null, "xmm0"), Imm(32), Imm(32));
                    Add(instruction.IP, ISIL.OpCode.Return, returned);
                }
                else if (context.ReturnType.FullName == "System.Double")
                    Add(instruction.IP, ISIL.OpCode.Return, new ISIL.Register(null, "xmm0"));
                else if (context.AppContext.Binary.PointerSizeBytes == 8
                    && (IntegerSignature.WidthOf(context.ReturnType) ?? NativeScalarValueLayout.AbiRegisterWidth(context.ReturnType)) is { } returnWidth)
                {
                    // The ABI consumes AL/AX/EAX for these signatures. Project
                    // that slice before SSA so unrelated, unwritten high bits
                    // cannot keep a partial-register producer alive.
                    var returned = new ISIL.Register(null, "TEMP_INTEGER_RETURN");
                    Add(instruction.IP, ISIL.OpCode.IntegerExtract, returned, new ISIL.Register(null, "rax"),
                        Imm(returnWidth), Imm(0), Imm(0));
                    Add(instruction.IP, ISIL.OpCode.Return, returned);
                }
                else
                    Add(instruction.IP, ISIL.OpCode.Return, new ISIL.Register(null, "rax"));
                break;
            case Mnemonic.Push:
                operandSize = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();
                Add(instruction.IP, ISIL.OpCode.ShiftStack, Imm(-operandSize));
                Add(instruction.IP, ISIL.OpCode.Move, new ISIL.StackOffset(0), ConvertOperand(instruction, 0));
                break;
            case Mnemonic.Pop:
                operandSize = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize();
                Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), new ISIL.StackOffset(0));
                Add(instruction.IP, ISIL.OpCode.ShiftStack, Imm(operandSize));
                break;
            case Mnemonic.Sub:
            case Mnemonic.Add:
                if (instruction.Op0Register == Register.RSP && instruction.Op1Kind.IsImmediate())
                {
                    var amount = unchecked((long)instruction.GetImmediate(1));
                    var stackShift = Add(instruction.IP, ISIL.OpCode.ShiftStack, Imm(instruction.Mnemonic == Mnemonic.Sub ? -amount : amount));
                    // Relative stack positions do not identify the absolute
                    // native stack address. Never reuse earlier arithmetic flags.
                    foreach (var name in new[] { "ZF", "CF", "OF", "SF", "PF" })
                        Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, name),
                            new ISIL.StringLiteral("native stack arithmetic flag " + name)).NativeValueProducer = stackShift;
                    break;
                }
                if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == Register.RSP)
                    goto default;
                AddIntegerArithmetic(instruction.Mnemonic == Mnemonic.Sub);
                break;
            case Mnemonic.Sbb:
                // MSVC materializes a carry condition as a 0/-1 mask with sbb r,r.
                if (instruction.Op0Kind != OpKind.Register || instruction.Op1Kind != OpKind.Register
                    || instruction.Op0Register != instruction.Op1Register)
                    goto default;
                var maskDestination = ConvertOperand(instruction, 0);
                var maskWidth = instruction.Op0Register.GetSize() * 8;
                var maskOffset = instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
                var maskCarry = new ISIL.Register(null, "TEMP_MASK_CARRY");
                var maskResult = new ISIL.Register(null, "TEMP_MASK_RESULT");
                // Capture carry as integer bits before computing the mask. A full
                // register write never reads its old value; partial writes retain
                // the remaining bits and dword writes clear the upper half.
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, maskCarry, new ISIL.Register(null, "CF"), Imm(8), Imm(0), Imm(0));
                Add(instruction.IP, ISIL.OpCode.Subtract, maskResult, Imm(0), maskCarry);
                Add(instruction.IP, ISIL.OpCode.IntegerInsert, maskDestination, maskDestination, maskResult, Imm(maskWidth), Imm(maskOffset));
                // x - x - carry preserves CF, never overflows, and produces
                // either zero or all one bits at the native operand width.
                Add(instruction.IP, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "ZF"), maskCarry, Imm(0));
                Add(instruction.IP, ISIL.OpCode.CheckNotEqual, new ISIL.Register(null, "SF"), maskCarry, Imm(0));
                Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, "OF"), Imm(0));
                Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, "PF"), Imm(1));
                break;
            // The following pair of instructions does not update the Carry Flag (CF):
            case Mnemonic.Dec:
                AddIncrementOrDecrement(false);
                break;
            case Mnemonic.Inc:
                AddIncrementOrDecrement(true);
                break;

            case Mnemonic.Shufps: // Packed Interleave Shuffle of Quadruplets of Single Precision Floating-Point Values
                // Handled by X86ScalarVectorLanes, X86ScalarShuffleInputs, or X86ScalarLaneShuffle
                // when proven; disconnected synthetic XMM_TEMP lane moves would read an undefined register.
                goto default;

            case Mnemonic.Unpcklps: // Unpack and Interleave Low Packed Single Precision Floating-Point Values
                // Other consumers require an actual packed-vector value;
                // disconnected synthetic lane registers cannot represent it.
                goto default;

            case Mnemonic.Call:
                // We don't try and resolve which method is being called, but we do need to know how many parameters it has
                // I would hope that all of these methods have the same number of arguments, else how can they be inlined?

                var target = instruction.NearBranchTarget;

                if (instruction.Op0Kind == OpKind.Register || instruction.Op0Kind == OpKind.Memory)
                {
                    AddIndirectCall(instruction);
                }
                else if (context.AppContext.MethodsByAddress.TryGetValue(target, out var possibleMethods))
                {
                    if (NativeGenericMethodCallRecovery.IsSupported(context.AppContext)
                        && possibleMethods.Any(method => method is ConcreteGenericMethodAnalysisContext))
                    {
                        // Even a unique shared registration has the canonical
                        // signature. Preserve physical inputs for the actual
                        // MethodInfo, including floating and outgoing stack slots.
                        var returns = possibleMethods.Where(method => !method.IsVoid).Select(CallingConventions.ReturnRegister).ToArray();
                        var result = returns.Length != 0 && returns.All(register => register.Name == returns[0].Name)
                            ? returns[0] : new ISIL.Register(null, "rax");
                        var call = returns.Length == 0 ? Add(instruction.IP, ISIL.OpCode.CallVoid, Imm(target))
                            : Add(instruction.IP, ISIL.OpCode.Call, Imm(target), result);
                        CallingConventions.AddUnmanagedArguments(call, context.AppContext, target);
                        if (returns.Length == 0)
                            Add(instruction.IP, ISIL.OpCode.UnknownValue, result, new ISIL.StringLiteral("return register of a void call")).NativeValueProducer = call;
                    }
                    else if (possibleMethods.Count == 1)
                    {
                        ISIL.Instruction call;

                        if (possibleMethods[0].IsVoid)
                            call = Add(instruction.IP, ISIL.OpCode.CallVoid, Imm(target));
                        else
                            call = Add(instruction.IP, ISIL.OpCode.Call, Imm(target), CallingConventions.ReturnRegister(possibleMethods[0]));

                        call.AddOperands(callNoReturn ? CallingConventions.ResolveForManagedAtEntry(possibleMethods[0])
                            : CallingConventions.ResolveForManaged(possibleMethods[0]));
                        CallingConventions.AddNativeReturnBuffer(call, possibleMethods[0]);
                        if (possibleMethods[0].IsVoid)
                            Add(instruction.IP, ISIL.OpCode.UnknownValue, CallingConventions.ReturnRegister(possibleMethods[0]), new ISIL.StringLiteral("return register of a void call")).NativeValueProducer = call;
                    }
                    else
                    {
                        MethodAnalysisContext ctx = null!;
                        var lpars = -1;

                        // Very naive approach, folds with structs in parameters if GCC is used:
                        foreach (var method in possibleMethods)
                        {
                            var pars = method.Parameters.Count;
                            if (method.IsStatic) pars++;
                            if (pars > lpars)
                            {
                                lpars = pars;
                                ctx = method;
                            }
                        }

                        // On post-analysis, you can discard methods according to the registers used, see CallingConventions.
                        // This is less effective on GCC because MSVC doesn't overlap registers.

                        ISIL.Instruction call;

                        if (ctx.IsVoid)
                            call = Add(instruction.IP, ISIL.OpCode.CallVoid, Imm(target));
                        else
                            call = Add(instruction.IP, ISIL.OpCode.Call, Imm(target), CallingConventions.ReturnRegister(ctx));

                        call.AddOperands(callNoReturn ? CallingConventions.ResolveForManagedAtEntry(ctx)
                            : CallingConventions.ResolveForManaged(ctx));
                        CallingConventions.AddNativeReturnBuffer(call, ctx);
                        if (ctx.IsVoid)
                            Add(instruction.IP, ISIL.OpCode.UnknownValue, CallingConventions.ReturnRegister(ctx), new ISIL.StringLiteral("return register of a void call")).NativeValueProducer = call;
                    }
                }
                else
                {
                    // This isn't a managed method, so for now we don't know its parameter count.
                    // This will need to be rewritten if we ever stumble upon an unmanaged method that accepts more than 4 parameters.
                    // These can be converted to dedicated ISIL instructions for specific API functions at a later stage. (by a post-processing step)

                    var knownRet = NativeOutlinedHelperRecovery.GetKnownReturnRegister(context.AppContext, target)
                        ?? new ISIL.Register(null, "rax");
                    var call = Add(instruction.IP, ISIL.OpCode.Call, Imm(target), knownRet /* return value */);
                    CallingConventions.AddUnmanagedArguments(call, context.AppContext, target);
                }

                if (callNoReturn)
                {
                    // Our function decided to jump into a thunk or do a funny return.
                    // We will insert a return after the call.
                    // According to common sense, such callee must have the same return value as the caller, unless it's __noreturn.
                    // I hope someone else will catch up on this and figure out non-returning functions.

                    // TODO: Determine whether a function is an actual thunk and it's *technically better* to duplicate code for it, or if it's a regular retcall.
                    // Basic implementation may use context.AppContext.MethodsByAddress, but this doesn't catch thunks only.
                    // For example, SWDT often calls gc::GarbageCollector::SetWriteBarrier through a long jmp chain. That's a whole function, not just a thunk.

                    goto case Mnemonic.Ret;
                }

                break;
            case Mnemonic.Test:
            case Mnemonic.Cmp:
                AddIntegerFlags(instruction.Mnemonic == Mnemonic.Test);
                break;
            case Mnemonic.Comiss:
            case Mnemonic.Ucomiss:
            case Mnemonic.Comisd:
            case Mnemonic.Ucomisd:
                {
                    var single = instruction.Mnemonic is Mnemonic.Comiss or Mnemonic.Ucomiss;
                    var floatingLeft = ConvertOperand(instruction, 0);
                    var floatingRight = ConvertScalarFloatOperand(instruction, 1, single, context);
                    if (floatingRight is ISIL.MemoryOperand)
                    {
                        var captured = new ISIL.Register(null, "TEMP_FLOAT_COMPARE_SOURCE");
                        Add(instruction.IP, ISIL.OpCode.Move, captured, floatingRight);
                        floatingRight = captured;
                    }
                    foreach (var (name, flag) in new[] { ("ZF", ISIL.IntegerFlag.Zero), ("CF", ISIL.IntegerFlag.Carry),
                                 ("OF", ISIL.IntegerFlag.Overflow), ("SF", ISIL.IntegerFlag.Sign), ("PF", ISIL.IntegerFlag.Parity) })
                        Add(instruction.IP, ISIL.OpCode.FloatCompareFlag, new ISIL.Register(null, name), floatingLeft, floatingRight, Imm(single ? 32 : 64), Imm((int)flag));
                    break;
                }

            case Mnemonic.Cmove:
            case Mnemonic.Cmovne:
            case Mnemonic.Cmova:
            case Mnemonic.Cmovg:
            case Mnemonic.Cmovae:
            case Mnemonic.Cmovge:
            case Mnemonic.Cmovb:
            case Mnemonic.Cmovl:
            case Mnemonic.Cmovbe:
            case Mnemonic.Cmovle:
            case Mnemonic.Cmovs:
            case Mnemonic.Cmovns:
            case Mnemonic.Cmovo:
            case Mnemonic.Cmovno:
            case Mnemonic.Cmovp:
            case Mnemonic.Cmovnp:
                {
                    var source = ConvertOperand(instruction, 1);
                    var conditionalDestination = ConvertOperand(instruction, 0);
                    var width = instruction.Op0Register.GetSize() * 8;
                    // CMOV reads a memory source even if the condition is false.
                    if (source is ISIL.MemoryOperand)
                    {
                        var captured = new ISIL.Register(null, "TEMP_CMOV_SOURCE");
                        Add(instruction.IP, ISIL.OpCode.Move, captured, source);
                        source = captured;
                    }
                    // A 32-bit CMOV clears the high half even when not taken.
                    if (width == 32)
                        Add(instruction.IP, ISIL.OpCode.IntegerInsert, conditionalDestination, conditionalDestination, conditionalDestination, Imm(32), Imm(0));
                    var condition = AddCondition(instruction.ConditionCode);
                    var skip = new ISIL.Register(null, "TEMP_CMOV_SKIP");
                    Add(instruction.IP, ISIL.OpCode.CheckEqual, skip, condition, Imm(0));
                    Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), skip);
                    if (width == 64)
                        Add(instruction.IP, ISIL.OpCode.Move, conditionalDestination, source);
                    else
                        Add(instruction.IP, ISIL.OpCode.IntegerInsert, conditionalDestination, conditionalDestination, source, Imm(width), Imm(0));
                    Add(instruction.IP + 1, ISIL.OpCode.Nop);
                    break;
                }

            case Mnemonic.Sete:
            case Mnemonic.Setne:
            case Mnemonic.Seta:
            case Mnemonic.Setae:
            case Mnemonic.Setb:
            case Mnemonic.Setbe:
            case Mnemonic.Setg:
            case Mnemonic.Setge:
            case Mnemonic.Setl:
            case Mnemonic.Setle:
            case Mnemonic.Sets:
            case Mnemonic.Setns:
            case Mnemonic.Seto:
            case Mnemonic.Setno:
            case Mnemonic.Setp:
            case Mnemonic.Setnp:
                {
                    var condition = AddCondition(instruction.ConditionCode);
                    var byteDestination = ConvertOperand(instruction, 0);
                    if (instruction.Op0Kind == OpKind.Register)
                    {
                        var offset = instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
                        Add(instruction.IP, ISIL.OpCode.IntegerInsert, byteDestination, byteDestination, condition, Imm(8), Imm(offset));
                    }
                    else
                        Add(instruction.IP, ISIL.OpCode.Move, byteDestination, condition);
                    break;
                }

            case Mnemonic.Maxss:
            case Mnemonic.Minss:
            case Mnemonic.Maxsd:
            case Mnemonic.Minsd:
                {
                    var scalarDestination = ConvertOperand(instruction, 0);
                    var scalarSource = ConvertScalarFloatOperand(instruction, 1,
                        instruction.Mnemonic is Mnemonic.Maxss or Mnemonic.Minss, context);
                    if (scalarSource is ISIL.MemoryOperand)
                    {
                        var captured = new ISIL.Register(null, "TEMP_MIN_MAX_SOURCE");
                        Add(instruction.IP, ISIL.OpCode.Move, captured, scalarSource);
                        scalarSource = captured;
                    }
                    // SSE chooses the source for equal values (including signed
                    // zeros) and unordered inputs. MIN/MAX do not change EFLAGS.
                    var keepDestination = new ISIL.Register(null, "TEMP_MIN_MAX_KEEP");
                    Add(instruction.IP, instruction.Mnemonic is Mnemonic.Minss or Mnemonic.Minsd ? ISIL.OpCode.CheckLess : ISIL.OpCode.CheckGreater,
                        keepDestination, scalarDestination, scalarSource);
                    Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), keepDestination);
                    Add(instruction.IP, ISIL.OpCode.Move, scalarDestination, scalarSource);
                    Add(instruction.IP + 1, ISIL.OpCode.Nop);
                    break;
                }

            case Mnemonic.Cmpxchg: // compare and exchange
                {
                    var accumulator = new ISIL.Register(null, instruction.Op1Register.GetSize() switch
                    {
                        8 => X86Utils.GetRegisterName(Register.RAX),
                        4 => X86Utils.GetRegisterName(Register.EAX),
                        2 => X86Utils.GetRegisterName(Register.AX),
                        1 => X86Utils.GetRegisterName(Register.AL),
                        _ => throw new NotSupportedException("unexpected behavior")
                    });
                    var dest = ConvertOperand(instruction, 0);
                    var src = ConvertOperand(instruction, 1);
                    var exchangeWidth = instruction.Op1Register.GetSize() * 8;
                    if (dest is ISIL.MemoryOperand && instruction.HasLockPrefix)
                    {
                        if (exchangeWidth is not (32 or 64))
                        {
                            Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral("Unsupported atomic width: " + FormatInstruction(instruction)));
                            break;
                        }
                        var observed = new ISIL.Register(null, "TEMP_CMPXCHG_OLD");
                        Add(instruction.IP, ISIL.OpCode.CompareExchange, observed, dest, src, accumulator, Imm(exchangeWidth));
                        EmitIntegerFlags(accumulator, observed, exchangeWidth, false);
                        // A failed dword exchange writes EAX and clears its upper
                        // half. Success leaves the entire original RAX unchanged.
                        if (exchangeWidth == 32)
                        {
                            Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "ZF"));
                            Add(instruction.IP, ISIL.OpCode.IntegerInsert, accumulator, accumulator, observed, Imm(32), Imm(0));
                            Add(instruction.IP + 1, ISIL.OpCode.Nop);
                        }
                        else
                            Add(instruction.IP, ISIL.OpCode.Move, accumulator, observed);
                        break;
                    }
                    var comparedValue = dest;
                    if (dest is ISIL.MemoryOperand)
                    {
                        var captured = new ISIL.Register(null, "TEMP_CMPXCHG_OLD");
                        Add(instruction.IP, ISIL.OpCode.Move, captured, dest);
                        comparedValue = captured;
                    }
                    EmitIntegerFlags(accumulator, comparedValue, exchangeWidth, false);
                    Add(instruction.IP, ISIL.OpCode.Not, new ISIL.Register(null, "TEMP"), new ISIL.Register(null, "ZF")); // TEMP = !ZF
                    Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.IP + 1), new ISIL.Register(null, "TEMP")); // if accumulator == dest
                                                                                                                           // SET ZF = 1
                    if (dest is ISIL.Register && exchangeWidth != 64)
                        Add(instruction.IP, ISIL.OpCode.IntegerInsert, dest, dest, src, Imm(exchangeWidth), Imm(0));
                    else
                        Add(instruction.IP, ISIL.OpCode.Move, dest, src); // DEST = SRC
                    Add(instruction.IP, ISIL.OpCode.Jump, Imm(instruction.IP + 2)); // END IF
                                                                               // ELSE
                                                                               // SET ZF = 0
                    if (exchangeWidth != 64)
                        Add(instruction.IP + 1, ISIL.OpCode.IntegerInsert, accumulator, accumulator, comparedValue, Imm(exchangeWidth), Imm(0));
                    else
                        Add(instruction.IP + 1, ISIL.OpCode.Move, accumulator, comparedValue); // accumulator = original destination

                    Add(instruction.IP + 2, ISIL.OpCode.Nop); // exit for IF
                    break;
                }

            case Mnemonic.Jmp:
                if (instruction.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                {
                    var jumpTarget = instruction.NearBranchTarget;
                    var methodStart = context.UnderlyingPointer;

                    // The body ends exclusively at entry + length, regardless
                    // of this jump's position. Subtraction avoids end overflow.
                    if (context.RawBytes.Length <= 0 || jumpTarget < methodStart
                        || jumpTarget - methodStart >= (ulong)context.RawBytes.Length)
                    {
                        callNoReturn = true;
                        goto case Mnemonic.Call;
                    }
                    else
                    {
                        Add(instruction.IP, ISIL.OpCode.Jump, Imm(jumpTarget));
                        break;
                    }
                }
                if (instruction.Op0Kind is OpKind.Register or OpKind.Memory)
                {
                    AddIndirectJmp(instruction);
                    break;
                }

                goto default;
            case Mnemonic.Je:
            case Mnemonic.Jne:
            case Mnemonic.Js:
            case Mnemonic.Jns:
            case Mnemonic.Jg:
            case Mnemonic.Ja:
            case Mnemonic.Jl:
            case Mnemonic.Jb:
            case Mnemonic.Jge:
            case Mnemonic.Jae:
            case Mnemonic.Jle:
            case Mnemonic.Jbe:
            case Mnemonic.Jo:
            case Mnemonic.Jno:
            case Mnemonic.Jp:
            case Mnemonic.Jnp:
                Add(instruction.IP, ISIL.OpCode.ConditionalJump, Imm(instruction.NearBranchTarget), AddCondition(instruction.ConditionCode));
                break;
            case Mnemonic.Xchg:
                Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, "TEMP"), ConvertOperand(instruction, 0)); // TEMP = op0
                Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 0), ConvertOperand(instruction, 1)); // op0 = op1
                Add(instruction.IP, ISIL.OpCode.Move, ConvertOperand(instruction, 1), new ISIL.Register(null, "TEMP")); // op1 = TEMP
                break;
            case Mnemonic.Int:
            case Mnemonic.Int3:
                Add(instruction.IP, ISIL.OpCode.Interrupt); // We'll add it but eliminate later, can be used as a hint since compilers only emit it in normally unreachable code or in error handlers
                break;
            case Mnemonic.Prefetchw: // Fetches the cache line containing the specified byte from memory to the 1st or 2nd level cache, invalidating other cached copies.
            case Mnemonic.Nop:
                // While this is literally a nop and there's in theory no point emitting anything for it, it could be used as a jump target.
                // So we'll emit an ISIL nop for it.
                Add(instruction.IP, ISIL.OpCode.Nop);
                break;
            default:
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                break;
        }

        ISIL.Register AddCondition(ConditionCode code)
        {
            var result = new ISIL.Register(null, "TEMP_CC");
            var temp = new ISIL.Register(null, "TEMP_CC_SECOND");
            var cf = new ISIL.Register(null, "CF");
            var of = new ISIL.Register(null, "OF");
            var zf = new ISIL.Register(null, "ZF");
            var sf = new ISIL.Register(null, "SF");
            var pf = new ISIL.Register(null, "PF");
            switch (code)
            {
                case ConditionCode.o: Move(of); break;
                case ConditionCode.no: Invert(of); break;
                case ConditionCode.b: Move(cf); break;
                case ConditionCode.ae: Invert(cf); break;
                case ConditionCode.e: Move(zf); break;
                case ConditionCode.ne: Invert(zf); break;
                case ConditionCode.be: Add(instruction.IP, ISIL.OpCode.Or, result, cf, zf); break;
                case ConditionCode.a:
                    Invert(cf);
                    Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, zf, Imm(0));
                    Add(instruction.IP, ISIL.OpCode.And, result, result, temp);
                    break;
                case ConditionCode.s: Move(sf); break;
                case ConditionCode.ns: Invert(sf); break;
                case ConditionCode.p: Move(pf); break;
                case ConditionCode.np: Invert(pf); break;
                case ConditionCode.l: Add(instruction.IP, ISIL.OpCode.CheckNotEqual, result, sf, of); break;
                case ConditionCode.ge: Add(instruction.IP, ISIL.OpCode.CheckEqual, result, sf, of); break;
                case ConditionCode.le:
                    Add(instruction.IP, ISIL.OpCode.CheckNotEqual, result, sf, of);
                    Add(instruction.IP, ISIL.OpCode.Or, result, result, zf);
                    break;
                case ConditionCode.g:
                    Add(instruction.IP, ISIL.OpCode.CheckEqual, result, sf, of);
                    Add(instruction.IP, ISIL.OpCode.CheckEqual, temp, zf, Imm(0));
                    Add(instruction.IP, ISIL.OpCode.And, result, result, temp);
                    break;
                default: throw new NotSupportedException($"Unknown condition code {code}");
            }
            return result;
            void Move(ISIL.Register flag) => Add(instruction.IP, ISIL.OpCode.Move, result, flag);
            void Invert(ISIL.Register flag) => Add(instruction.IP, ISIL.OpCode.CheckEqual, result, flag, Imm(0));
        }

        void AddIntegerFlags(bool test)
        {
            var width = (instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize()) * 8;
            var left = Read(0, "TEMP_FLAGS_LEFT");
            var right = Read(1, "TEMP_FLAGS_RIGHT");
            EmitIntegerFlags(left, right, width, test);

            ISIL.IOperand Read(int index, string name)
            {
                var value = ConvertOperand(instruction, index);
                if (value is ISIL.MemoryOperand)
                {
                    var captured = new ISIL.Register(null, name);
                    Add(instruction.IP, ISIL.OpCode.Move, captured, value);
                    return captured;
                }
                if (instruction.GetOpKind(index) == OpKind.Register && instruction.GetOpRegister(index) is Register.AH or Register.BH or Register.CH or Register.DH)
                {
                    var highByte = new ISIL.Register(null, name);
                    Add(instruction.IP, ISIL.OpCode.IntegerExtract, highByte, value, Imm(8), Imm(8), Imm(0));
                    return highByte;
                }
                return value;
            }
        }

        void EmitIntegerFlags(ISIL.IOperand left, ISIL.IOperand right, int width, bool test)
        {
            foreach (var (name, flag) in new[] { ("ZF", ISIL.IntegerFlag.Zero), ("CF", ISIL.IntegerFlag.Carry),
                         ("OF", ISIL.IntegerFlag.Overflow), ("SF", ISIL.IntegerFlag.Sign), ("PF", ISIL.IntegerFlag.Parity) })
                Add(instruction.IP, test ? ISIL.OpCode.IntegerTestFlag : ISIL.OpCode.IntegerCompareFlag,
                    new ISIL.Register(null, name), left, right, Imm(width), Imm((int)flag));
        }

        void AddIntegerLogical(ISIL.OpCode operation)
        {
            var width = (instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize()) * 8;
            if (width is not (8 or 16 or 32 or 64))
            {
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                return;
            }
            var destination = ConvertOperand(instruction, 0);
            ISIL.IOperand result;
            if (operation == ISIL.OpCode.Xor && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register)
                result = Imm(0);
            else
            {
                var first = Read(0, "TEMP_LOGICAL_LEFT");
                var second = Read(1, "TEMP_LOGICAL_RIGHT");
                result = new ISIL.Register(null, "TEMP_LOGICAL_RESULT");
                Add(instruction.IP, operation, result, first, second);
            }
            var offset = instruction.Op0Kind == OpKind.Register && instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
            if (operation == ISIL.OpCode.Xor && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind == OpKind.Register && instruction.Op0Register == instruction.Op1Register
                && width >= 32)
                Add(instruction.IP, ISIL.OpCode.Move, destination, Imm(0));
            else if (instruction.Op0Kind == OpKind.Register)
                Add(instruction.IP, ISIL.OpCode.IntegerInsert, destination, destination, result, Imm(width), Imm(offset));
            else
                Add(instruction.IP, ISIL.OpCode.Move, destination, result);
            // A faulting memory write leaves EFLAGS unchanged. All successful
            // logical operations clear CF/OF and set ZF/SF/PF from this result.
            EmitIntegerFlags(result, result, width, true);

            ISIL.IOperand Read(int operand, string name)
            {
                var value = ConvertOperand(instruction, operand);
                if (value is ISIL.MemoryOperand or ISIL.StackOffset)
                {
                    var captured = new ISIL.Register(null, name + "_READ");
                    Add(instruction.IP, ISIL.OpCode.Move, captured, value);
                    value = captured;
                }
                var bits = new ISIL.Register(null, name);
                var shift = instruction.GetOpKind(operand) == OpKind.Register
                    && instruction.GetOpRegister(operand) is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, bits, value, Imm(width), Imm(shift), Imm(0));
                return bits;
            }
        }

        void AddIntegerArithmetic(bool subtract)
        {
            var width = (instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize()) * 8;
            if (width is not (8 or 16 or 32 or 64))
            {
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                return;
            }
            var destination = ConvertOperand(instruction, 0);
            var offset = instruction.Op0Kind == OpKind.Register && instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
            if (subtract && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == instruction.Op1Register)
            {
                if (width >= 32) Add(instruction.IP, ISIL.OpCode.Move, destination, Imm(0));
                else Add(instruction.IP, ISIL.OpCode.IntegerInsert, destination, destination, Imm(0), Imm(width), Imm(offset));
                EmitIntegerFlags(Imm(0), Imm(0), width, true);
                return;
            }
            var first = Read(0, "TEMP_ARITHMETIC_LEFT");
            var second = Read(1, "TEMP_ARITHMETIC_RIGHT");
            // Keep full-width address additions recognizable to the metadata
            // resolver. Narrow results are integral slices, with exact wrapping.
            ISIL.IOperand result = width == 64 && instruction.Op0Kind == OpKind.Register ? destination
                : new ISIL.Register(null, "TEMP_ARITHMETIC_RESULT");
            Add(instruction.IP, subtract ? ISIL.OpCode.Subtract : ISIL.OpCode.Add, result, first, second);
            if (width < 64)
            {
                var wrapped = new ISIL.Register(null, "TEMP_ARITHMETIC_WRAPPED");
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, wrapped, result, Imm(width), Imm(0), Imm(0));
                result = wrapped;
                if (instruction.Op0Kind == OpKind.Register)
                    Add(instruction.IP, ISIL.OpCode.IntegerInsert, destination, destination, result, Imm(width), Imm(offset));
            }
            if (instruction.Op0Kind == OpKind.Memory) Add(instruction.IP, ISIL.OpCode.Move, destination, result);
            // Captured inputs precede the write. Only a successful memory store
            // updates EFLAGS; ZF/SF/PF describe the wrapped native result.
            foreach (var (name, flag) in new[] { ("ZF", ISIL.IntegerFlag.Zero), ("SF", ISIL.IntegerFlag.Sign), ("PF", ISIL.IntegerFlag.Parity) })
                Add(instruction.IP, ISIL.OpCode.IntegerTestFlag, new ISIL.Register(null, name), result, result, Imm(width), Imm((int)flag));
            foreach (var (name, flag) in new[] { ("CF", ISIL.IntegerFlag.Carry), ("OF", ISIL.IntegerFlag.Overflow) })
                Add(instruction.IP, ISIL.OpCode.IntegerCompareFlag, new ISIL.Register(null, name), subtract ? first : result,
                    subtract ? second : first, Imm(width), Imm((int)flag));

            ISIL.IOperand Read(int operand, string name)
            {
                var value = ConvertOperand(instruction, operand);
                if (value is not ISIL.Immediate)
                {
                    var captured = new ISIL.Register(null, name + "_VALUE");
                    Add(instruction.IP, ISIL.OpCode.Move, captured, value);
                    value = captured;
                }
                if (width == 64) return value;
                var bits = new ISIL.Register(null, name);
                var shift = instruction.GetOpKind(operand) == OpKind.Register
                    && instruction.GetOpRegister(operand) is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, bits, value, Imm(width), Imm(shift), Imm(0));
                return bits;
            }
        }

        void AddIntegerUnary(bool negate)
        {
            var width = (instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize()) * 8;
            if (width is not (8 or 16 or 32 or 64))
            {
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                return;
            }
            var destination = ConvertOperand(instruction, 0);
            var offset = instruction.Op0Kind == OpKind.Register && instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
            var input = new ISIL.Register(null, "TEMP_UNARY_INPUT");
            var old = new ISIL.Register(null, "TEMP_UNARY_OLD");
            var result = new ISIL.Register(null, "TEMP_UNARY_RESULT");
            // The original memory access happens once. A register read also
            // precedes its partial write, including an AH-family byte slice.
            Add(instruction.IP, ISIL.OpCode.Move, input, destination);
            Add(instruction.IP, ISIL.OpCode.IntegerExtract, old, input, Imm(width), Imm(offset), Imm(0));
            Add(instruction.IP, negate ? ISIL.OpCode.Negate : ISIL.OpCode.BitwiseNot, result, old);
            if (instruction.Op0Kind == OpKind.Register)
                Add(instruction.IP, ISIL.OpCode.IntegerInsert, destination, input, result, Imm(width), Imm(offset));
            else
                Add(instruction.IP, ISIL.OpCode.Move, destination, result);
            if (!negate) return;
            // NEG has subtraction flags from 0 - old. Only a successful
            // native write updates them; NOT leaves every flag untouched.
            foreach (var (name, flag) in new[] { ("ZF", ISIL.IntegerFlag.Zero), ("SF", ISIL.IntegerFlag.Sign), ("PF", ISIL.IntegerFlag.Parity) })
                Add(instruction.IP, ISIL.OpCode.IntegerTestFlag, new ISIL.Register(null, name), result, result, Imm(width), Imm((int)flag));
            foreach (var (name, flag) in new[] { ("CF", ISIL.IntegerFlag.Carry), ("OF", ISIL.IntegerFlag.Overflow) })
                // At full width, carry only tests whether the captured value
                // is nonzero. Keep that input available for reference-null
                // tests when the negated address itself is never observed.
                Add(instruction.IP, ISIL.OpCode.IntegerCompareFlag, new ISIL.Register(null, name), Imm(0),
                    flag == ISIL.IntegerFlag.Carry && width == 64 ? input : old, Imm(width), Imm((int)flag));
        }

        void AddIntegerExtension()
        {
            var sourceWidth = (instruction.Op1Kind == OpKind.Register ? instruction.Op1Register.GetSize() : instruction.MemorySize.GetSize()) * 8;
            var destinationWidth = instruction.Op0Register.GetSize() * 8;
            if (sourceWidth is not (8 or 16 or 32) || destinationWidth is not (16 or 32 or 64) || sourceWidth > destinationWidth)
            {
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                return;
            }
            var destination = ConvertOperand(instruction, 0);
            var source = ConvertOperand(instruction, 1);
            if (instruction.Op1Kind == OpKind.Memory)
            {
                // Typed native loads already apply their original width and
                // sign/zero extension. A word destination additionally keeps
                // the untouched upper register bits.
                if (destinationWidth != 16)
                    Add(instruction.IP, ISIL.OpCode.Move, destination, source);
                else
                {
                    var loaded = new ISIL.Register(null, "TEMP_EXTENSION_SOURCE");
                    Add(instruction.IP, ISIL.OpCode.Move, loaded, source);
                    Add(instruction.IP, ISIL.OpCode.IntegerInsert, destination, destination, loaded, Imm(16), Imm(0));
                }
                return;
            }
            var offset = instruction.Op1Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
            var extended = new ISIL.Register(null, "TEMP_EXTENSION_RESULT");
            Add(instruction.IP, ISIL.OpCode.IntegerExtract, extended, source, Imm(sourceWidth), Imm(offset),
                Imm(instruction.Mnemonic == Mnemonic.Movzx ? 0 : 1));
            Add(instruction.IP, ISIL.OpCode.IntegerInsert, destination, destination, extended, Imm(destinationWidth), Imm(0));
        }

        void AddIntegerShift()
        {
            var width = (instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize()) * 8;
            if (width is not (8 or 16 or 32 or 64))
            {
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                return;
            }
            var target = ConvertOperand(instruction, 0);
            var nativeCount = ConvertOperand(instruction, 1);
            var mask = width == 64 ? 63 : 31;
            var knownCount = nativeCount is ISIL.Immediate immediate ? (int?)(immediate.Value & mask) : null;
            ISIL.IOperand count = knownCount is { } constant ? Imm(constant) : new ISIL.Register(null, "TEMP_SHIFT_COUNT");
            var old = new ISIL.Register(null, "TEMP_SHIFT_INPUT");
            var result = new ISIL.Register(null, "TEMP_SHIFT_RESULT");
            var condition = new ISIL.Register(null, "TEMP_SHIFT_CONDITION");
            var carry = new ISIL.Register(null, "TEMP_SHIFT_CARRY");
            var shift = new ISIL.Register(null, "TEMP_SHIFT_CARRY_COUNT");
            var signed = instruction.Mnemonic == Mnemonic.Sar;
            var left = instruction.Mnemonic is Mnemonic.Shl or Mnemonic.Sal;
            var offset = instruction.Op0Kind == OpKind.Register && instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
            // Capture CL before writing its containing register, and capture a
            // faulting memory read exactly once, even for a masked zero count.
            if (knownCount == null)
                Add(instruction.IP, ISIL.OpCode.And, count, nativeCount, Imm(mask));
            var input = target;
            if (target is ISIL.MemoryOperand)
            {
                input = new ISIL.Register(null, "TEMP_SHIFT_MEMORY");
                Add(instruction.IP, ISIL.OpCode.Move, input, target);
            }
            Add(instruction.IP, ISIL.OpCode.IntegerExtract, old, input, Imm(width), Imm(offset), Imm(signed ? 1 : 0));
            Add(instruction.IP, left ? ISIL.OpCode.ShiftLeft : signed ? ISIL.OpCode.ShiftRight : ISIL.OpCode.ShiftRightUnsigned,
                result, old, count);
            if (instruction.Op0Kind == OpKind.Register)
                Add(instruction.IP, ISIL.OpCode.IntegerInsert, target, target, result, Imm(width), Imm(offset));
            else
                Add(instruction.IP, ISIL.OpCode.Move, target, result);
            if (knownCount == 0) return;

            // A zero count preserves every incoming flag. Branch around the
            // new definitions so SSA keeps their exact old values at the join.
            var end = new ISIL.Instruction(-1, ISIL.OpCode.Nop);
            if (knownCount == null)
            {
                Add(instruction.IP, ISIL.OpCode.CheckEqual, condition, count, Imm(0));
                Add(instruction.IP, ISIL.OpCode.ConditionalJump, end, condition);
            }
            foreach (var (name, flag) in new[] { ("ZF", ISIL.IntegerFlag.Zero), ("SF", ISIL.IntegerFlag.Sign), ("PF", ISIL.IntegerFlag.Parity) })
                Add(instruction.IP, ISIL.OpCode.IntegerTestFlag, new ISIL.Register(null, name), result, result, Imm(width), Imm((int)flag));
            if (width < 32 && !signed && knownCount is >= 8 && knownCount >= width)
                Unknown("CF");
            else if (width < 32 && !signed && knownCount == null)
            {
                var validCarry = new ISIL.Instruction(-1, ISIL.OpCode.Nop);
                var carryEnd = new ISIL.Instruction(-1, ISIL.OpCode.Nop);
                Add(instruction.IP, ISIL.OpCode.CheckLess, condition, count, Imm(width));
                Add(instruction.IP, ISIL.OpCode.ConditionalJump, validCarry, condition);
                Unknown("CF");
                Add(instruction.IP, ISIL.OpCode.Jump, carryEnd);
                Append(validCarry);
                Carry();
                Append(carryEnd);
            }
            else
                Carry();
            var oneBit = new ISIL.Instruction(-1, ISIL.OpCode.Nop);
            if (knownCount != 1)
            {
                if (knownCount == null)
                {
                    Add(instruction.IP, ISIL.OpCode.CheckEqual, condition, count, Imm(1));
                    Add(instruction.IP, ISIL.OpCode.ConditionalJump, oneBit, condition);
                }
                Unknown("OF");
                Add(instruction.IP, ISIL.OpCode.Jump, end);
                Append(oneBit);
            }
            if (signed)
                Add(instruction.IP, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "OF"), Imm(0), Imm(1));
            else if (!left)
                Add(instruction.IP, ISIL.OpCode.IntegerTestFlag, new ISIL.Register(null, "OF"), old, old, Imm(width), Imm((int)ISIL.IntegerFlag.Sign));
            else
            {
                Add(instruction.IP, ISIL.OpCode.IntegerTestFlag, condition, result, result, Imm(width), Imm((int)ISIL.IntegerFlag.Sign));
                Add(instruction.IP, ISIL.OpCode.Xor, new ISIL.Register(null, "OF"), condition, new ISIL.Register(null, "CF"));
            }
            Append(end);

            void Carry()
            {
                Add(instruction.IP, ISIL.OpCode.Subtract, shift, left ? Imm(width) : count, left ? count : Imm(1));
                Add(instruction.IP, ISIL.OpCode.ShiftRight, carry, old, shift);
                Add(instruction.IP, ISIL.OpCode.And, new ISIL.Register(null, "CF"), carry, Imm(1));
            }
            void Unknown(string name) => Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, name),
                new ISIL.StringLiteral("Undefined integer shift flag " + name));
            void Append(ISIL.Instruction generated)
            {
                generated.Index = instructions.Count;
                instructions.Add(generated);
                addresses.Add(instruction.IP);
            }
        }

        void AddIncrementOrDecrement(bool increment)
        {
            var width = (instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() : instruction.MemorySize.GetSize()) * 8;
            if (width is not (8 or 16 or 32 or 64))
            {
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                return;
            }
            var target = ConvertOperand(instruction, 0);
            var old = new ISIL.Register(null, "TEMP_INCREMENT_OLD");
            var result = new ISIL.Register(null, "TEMP_INCREMENT_RESULT");
            var offset = instruction.Op0Kind == OpKind.Register && instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH ? 8 : 0;
            // Consume only the actual operand bits. A byte/word increment
            // does not read the unwritten remainder of its native register.
            // Capture memory once before either the store or flag updates.
            if (target is ISIL.MemoryOperand or ISIL.StackOffset)
            {
                var captured = new ISIL.Register(null, "TEMP_INCREMENT_READ");
                Add(instruction.IP, ISIL.OpCode.Move, captured, target);
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, old, captured, Imm(width), Imm(0), Imm(0));
            }
            else
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, old, target, Imm(width), Imm(offset), Imm(0));
            Add(instruction.IP, increment ? ISIL.OpCode.Add : ISIL.OpCode.Subtract, result, old, Imm(1));
            if (instruction.Op0Kind == OpKind.Register)
                Add(instruction.IP, ISIL.OpCode.IntegerInsert, target, target, result, Imm(width), Imm(offset));
            else
                Add(instruction.IP, ISIL.OpCode.Move, target, result);
            foreach (var (name, flag) in new[] { ("ZF", ISIL.IntegerFlag.Zero), ("SF", ISIL.IntegerFlag.Sign), ("PF", ISIL.IntegerFlag.Parity) })
                Add(instruction.IP, increment ? ISIL.OpCode.IntegerTestFlag : ISIL.OpCode.IntegerCompareFlag,
                    new ISIL.Register(null, name), increment ? result : old, increment ? result : Imm(1), Imm(width), Imm((int)flag));
            if (increment)
                Add(instruction.IP, ISIL.OpCode.CheckEqual, new ISIL.Register(null, "OF"), old, Imm(width == 64 ? long.MaxValue : (1L << (width - 1)) - 1));
            else
                Add(instruction.IP, ISIL.OpCode.IntegerCompareFlag, new ISIL.Register(null, "OF"), old, Imm(1), Imm(width), Imm((int)ISIL.IntegerFlag.Overflow));
            // INC and DEC preserve the incoming carry flag.
        }

        void AddAccumulatorSignExtension(int sourceWidth, int destinationWidth)
        {
            var accumulator = new ISIL.Register(null, "rax");
            var extended = new ISIL.Register(null, "TEMP_SIGN_EXTENDED_ACCUMULATOR");
            var sign = 1L << (sourceWidth - 1);
            Add(instruction.IP, ISIL.OpCode.And, extended, accumulator, Imm((1L << sourceWidth) - 1));
            Add(instruction.IP, ISIL.OpCode.Xor, extended, extended, Imm(sign));
            Add(instruction.IP, ISIL.OpCode.Subtract, extended, extended, Imm(sign));
            Add(instruction.IP, ISIL.OpCode.IntegerInsert, accumulator, accumulator, extended, Imm(destinationWidth), Imm(0));
        }

        void AddDividendSignExtension(int width)
        {
            var accumulator = new ISIL.Register(null, "rax");
            var high = new ISIL.Register(null, "rdx");
            var sign = new ISIL.Register(null, "TEMP_SIGN_EXTENDED_DIVIDEND");
            Add(instruction.IP, ISIL.OpCode.ShiftRight, sign, accumulator, Imm(width - 1));
            Add(instruction.IP, ISIL.OpCode.And, sign, sign, Imm(1));
            Add(instruction.IP, ISIL.OpCode.Subtract, sign, Imm(0), sign);
            Add(instruction.IP, ISIL.OpCode.IntegerInsert, high, high, sign, Imm(width), Imm(0));
        }

        void AddWideDivide(int width, bool signed)
        {
            var accumulator = new ISIL.Register(null, "rax");
            var highRegister = new ISIL.Register(null, "rdx");
            var low = new ISIL.Register(null, "TEMP_DIV_LOW");
            var high = new ISIL.Register(null, "TEMP_DIV_HIGH");
            var divisor = new ISIL.Register(null, "TEMP_DIVISOR");
            var quotient = new ISIL.Register(null, "TEMP_DIV_QUOTIENT");
            var remainder = new ISIL.Register(null, "TEMP_DIV_REMAINDER");
            var product = new ISIL.Register(null, "TEMP_DIV_PRODUCT");
            // Snapshot both halves and the divisor before changing either
            // output, including AL/AH, AX/DX and aliased divisor registers.
            Add(instruction.IP, ISIL.OpCode.Move, low, accumulator);
            if (width == 8) Add(instruction.IP, ISIL.OpCode.ShiftRight, high, low, Imm(8));
            else Add(instruction.IP, ISIL.OpCode.Move, high, highRegister);
            Add(instruction.IP, ISIL.OpCode.Move, divisor, ConvertOperand(instruction, 0));
            if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register is Register.AH or Register.BH or Register.CH or Register.DH)
                Add(instruction.IP, ISIL.OpCode.ShiftRight, divisor, divisor, Imm(8));
            if (width != 64)
            {
                // Read only the defined dividend/divisor bits. An untyped
                // AND can otherwise consume undefined aggregate padding or
                // narrow argument high bits before division sees its width.
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, low, low, Imm(width), Imm(0), Imm(0));
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, high, high, Imm(width), Imm(0), Imm(0));
                Add(instruction.IP, ISIL.OpCode.IntegerExtract, divisor, divisor, Imm(width), Imm(0), Imm(0));
            }
            Add(instruction.IP, signed ? ISIL.OpCode.DivideWideSigned : ISIL.OpCode.DivideWideUnsigned,
                quotient, low, high, divisor, Imm(width));
            // N = Q*D + R. The low word alone determines R modulo 2^width;
            // the checked quotient has already proved that R fits this word.
            Add(instruction.IP, ISIL.OpCode.Multiply, product, quotient, divisor);
            Add(instruction.IP, ISIL.OpCode.Subtract, remainder, low, product);
            Add(instruction.IP, ISIL.OpCode.IntegerInsert, accumulator, accumulator, quotient, Imm(width), Imm(0));
            Add(instruction.IP, ISIL.OpCode.IntegerInsert, width == 8 ? accumulator : highRegister,
                width == 8 ? accumulator : highRegister, remainder, Imm(width), Imm(width == 8 ? 8 : 0));
            // DIV/IDIV do not define arithmetic flags. A live read must remain
            // explicitly unrecovered instead of reusing pre-division flags.
            foreach (var flag in new[] { "CF", "OF", "SF", "ZF", "AF", "PF" })
                Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, flag),
                    new ISIL.StringLiteral("Undefined integer division flag " + flag));
        }

        void AddTruncatedMultiply()
        {
            var width = instruction.Op0Kind == OpKind.Register ? instruction.Op0Register.GetSize() * 8 : 0;
            if (width is not (16 or 32 or 64))
            {
                Add(instruction.IP, ISIL.OpCode.NotImplemented, new ISIL.StringLiteral(FormatInstruction(instruction)));
                return;
            }
            var destination = ConvertOperand(instruction, 0);
            var previous = new ISIL.Register(null, "TEMP_IMUL_PREVIOUS");
            var first = Capture(instruction.OpCount == 2 ? 0 : 1, "TEMP_IMUL_FIRST");
            var second = Capture(instruction.OpCount - 1, "TEMP_IMUL_SECOND");
            if (width == 16)
                Add(instruction.IP, ISIL.OpCode.Move, previous, destination);
            var low = new ISIL.Register(null, "TEMP_IMUL_LOW");
            var high = new ISIL.Register(null, "TEMP_IMUL_HIGH");
            var sign = new ISIL.Register(null, "TEMP_IMUL_SIGN");
            var expected = new ISIL.Register(null, "TEMP_IMUL_EXPECTED_HIGH");
            // Both products consume the same captured inputs, including one
            // faulting memory read. The high half proves signed overflow.
            Add(instruction.IP, ISIL.OpCode.MultiplyLow, low, first, second, Imm(width));
            Add(instruction.IP, ISIL.OpCode.MultiplyHighSigned, high, first, second, Imm(width));
            Add(instruction.IP, ISIL.OpCode.IntegerInsert, destination, width == 16 ? previous : destination,
                low, Imm(width), Imm(0));
            Add(instruction.IP, ISIL.OpCode.ShiftRightUnsigned, sign, low, Imm(width - 1));
            Add(instruction.IP, ISIL.OpCode.And, sign, sign, Imm(1));
            Add(instruction.IP, ISIL.OpCode.Subtract, expected, Imm(0), sign);
            if (width != 64)
                Add(instruction.IP, ISIL.OpCode.And, expected, expected, Imm((1L << width) - 1));
            Add(instruction.IP, ISIL.OpCode.CheckNotEqual, new ISIL.Register(null, "CF"), high, expected);
            Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, "OF"), new ISIL.Register(null, "CF"));
            foreach (var flag in new[] { "SF", "ZF", "AF", "PF" })
                Add(instruction.IP, ISIL.OpCode.UnknownValue, new ISIL.Register(null, flag),
                    new ISIL.StringLiteral("Undefined truncated multiplication flag " + flag));

            ISIL.IOperand Capture(int index, string name)
            {
                var operand = ConvertOperand(instruction, index);
                if (operand is ISIL.Immediate) return operand;
                var captured = new ISIL.Register(null, name);
                Add(instruction.IP, ISIL.OpCode.Move, captured, operand);
                return captured;
            }
        }

        void AddWideMultiply(int width, bool signed)
        {
            var accumulator = new ISIL.Register(null, "rax");
            var highRegister = new ISIL.Register(null, "rdx");
            var left = new ISIL.Register(null, "TEMP_MUL_LEFT");
            var right = new ISIL.Register(null, "TEMP_MUL_RIGHT");
            var oldHigh = new ISIL.Register(null, "TEMP_MUL_OLD_HIGH");
            var low = new ISIL.Register(null, "TEMP_MUL_LOW");
            var high = new ISIL.Register(null, "TEMP_MUL_HIGH");
            var sign = new ISIL.Register(null, "TEMP_MUL_SIGN");
            var expectedHigh = new ISIL.Register(null, "TEMP_MUL_EXPECTED_HIGH");
            var merged = new ISIL.Register(null, "TEMP_MUL_MERGED");
            var mask = width == 64 ? -1L : (1L << width) - 1;

            // Read both operands before changing either implicit output register.
            Add(instruction.IP, ISIL.OpCode.Move, left, accumulator);
            Add(instruction.IP, ISIL.OpCode.Move, right, ConvertOperand(instruction, 0));
            if (width == 16) Add(instruction.IP, ISIL.OpCode.Move, oldHigh, highRegister);
            Add(instruction.IP, signed ? ISIL.OpCode.MultiplyHighSigned : ISIL.OpCode.MultiplyHighUnsigned, high, left, right, Imm(width));
            Add(instruction.IP, ISIL.OpCode.MultiplyLow, low, left, right, Imm(width));

            if (signed)
            {
                Add(instruction.IP, ISIL.OpCode.ShiftRight, sign, low, Imm(width - 1));
                Add(instruction.IP, ISIL.OpCode.And, sign, sign, Imm(1));
                Add(instruction.IP, ISIL.OpCode.Subtract, expectedHigh, Imm(0), sign);
                if (width != 64) Add(instruction.IP, ISIL.OpCode.And, expectedHigh, expectedHigh, Imm(mask));
                Add(instruction.IP, ISIL.OpCode.CheckNotEqual, new ISIL.Register(null, "CF"), high, expectedHigh);
            }
            else
                Add(instruction.IP, ISIL.OpCode.CheckNotEqual, new ISIL.Register(null, "CF"), high, Imm(0));
            Add(instruction.IP, ISIL.OpCode.Move, new ISIL.Register(null, "OF"), new ISIL.Register(null, "CF"));

            if (width == 8)
            {
                // The byte form writes AX, while the word form writes DX:AX.
                Add(instruction.IP, ISIL.OpCode.ShiftLeft, high, high, Imm(8));
                Add(instruction.IP, ISIL.OpCode.Or, low, low, high);
                Add(instruction.IP, ISIL.OpCode.And, merged, left, Imm(~0xffffL));
                Add(instruction.IP, ISIL.OpCode.Or, accumulator, merged, low);
            }
            else if (width == 16)
            {
                Add(instruction.IP, ISIL.OpCode.And, merged, left, Imm(~mask));
                Add(instruction.IP, ISIL.OpCode.Or, accumulator, merged, low);
                Add(instruction.IP, ISIL.OpCode.And, merged, oldHigh, Imm(~mask));
                Add(instruction.IP, ISIL.OpCode.Or, highRegister, merged, high);
            }
            else
            {
                // EAX/EDX writes clear the upper half, RAX/RDX writes replace it.
                Add(instruction.IP, ISIL.OpCode.Move, accumulator, low);
                Add(instruction.IP, ISIL.OpCode.Move, highRegister, high);
            }
        }

    }

    private ISIL.IOperand ConvertScalarFloatOperand(Instruction instruction, int operand, bool single, MethodAnalysisContext? context)
    {
        if (context == null || instruction.GetOpKind(operand) != OpKind.Memory)
            return ConvertOperand(instruction, operand);

        if (!instruction.IsIPRelativeMemoryOperand && instruction is not { MemoryBase: Register.None, MemoryIndex: Register.None })
            return ConvertOperand(instruction, operand);

        var address = instruction.IsIPRelativeMemoryOperand ? instruction.IPRelativeMemoryAddress : instruction.MemoryDisplacement64;

        return ReadFloatConstant(context.AppContext.Binary, address, single) ?? ConvertOperand(instruction, operand);
    }

    private static ISIL.IOperand? ReadFloatConstant(LibCpp2IL.Il2CppBinary binary, ulong addr, bool single)
    {
        var size = single ? 4 : 8;
        byte[] bytes;
        if (binary is LibCpp2IL.PE.PE pe)
        {
            // A mapped float in writable data is a runtime load, even when its
            // on-disk initial bits look like a useful constant.
            if (!pe.TryReadReadOnlyUnrelocatedBytes(addr, size, out bytes)) return null;
        }
        else
        {
            if (!binary.TryMapVirtualAddressToRaw(addr, out var raw)) return null;
            var content = binary.GetRawBinaryContent();
            if (raw < 0 || raw + size > content.Length) return null;
            bytes = content.Slice((int)raw, size).ToArray();
        }

        return single
            ? new ISIL.FloatLiteral(BitConverter.ToSingle(bytes, 0))
            : new ISIL.DoubleLiteral(BitConverter.ToDouble(bytes, 0));
    }

    private ISIL.IOperand ConvertOperand(Instruction instruction, int operand, bool isLeaAddress = false)
    {
        var kind = instruction.GetOpKind(operand);

        if (kind == OpKind.Register)
            return new ISIL.Register(null, X86Utils.GetRegisterName(instruction.GetOpRegister(operand)));
        if (kind.IsImmediate())
            return new ISIL.Immediate((long)instruction.GetImmediate(operand));
        if (kind == OpKind.Memory && instruction.MemoryBase == Register.RSP)
        {
            var slot = new ISIL.StackOffset((int)instruction.MemoryDisplacement32)
            {
                WidthBits = isLeaAddress ? 0 : instruction.MemorySize.GetSize() * 8,
                RequiredAlignment = !isLeaAddress && instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movdqa ? 16 : 0,
                IsFloatingPoint = instruction.MemorySize is MemorySize.Float32 or MemorySize.Float64,
                SignExtend = instruction.Mnemonic is Mnemonic.Movsx or Mnemonic.Movsxd,
                ClearUpper32 = instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 4,
            };
            return isLeaAddress ? new ISIL.AddressOf(slot) : slot;
        }

        ISIL.MemoryOperand Memory(ISIL.IOperand? baseRegister = null, ISIL.IOperand? indexRegister = null, long addend = 0, int scale = 0)
            => new(baseRegister, indexRegister, addend, scale)
            {
                WidthBits = isLeaAddress ? 0 : instruction.MemorySize.GetSize() * 8,
                RequiredAlignment = !isLeaAddress && instruction.Mnemonic is Mnemonic.Movaps or Mnemonic.Movdqa ? 16 : 0,
                IsFloatingPoint = instruction.MemorySize is MemorySize.Float32 or MemorySize.Float64,
                SignExtend = instruction.Mnemonic is Mnemonic.Movsx or Mnemonic.Movsxd,
                ClearUpper32 = instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetSize() == 4,
            };

        //Memory
        //Most complex to least complex

        if (instruction.IsIPRelativeMemoryOperand)
            return Memory(addend: (long)instruction.IPRelativeMemoryAddress);

        //All four components
        if (instruction.MemoryIndex != Register.None && instruction.MemoryBase != Register.None && instruction.MemoryDisplacement64 != 0)
        {
            var mBase = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase));
            var mIndex = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryIndex));
            return Memory(mBase, mIndex, unchecked((long)instruction.MemoryDisplacement64), instruction.MemoryIndexScale);
        }

        //No addend
        if (instruction.MemoryIndex != Register.None && instruction.MemoryBase != Register.None)
        {
            var mBase = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase));
            var mIndex = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryIndex));
            return Memory(mBase, mIndex, scale: instruction.MemoryIndexScale);
        }

        //No base
        if (instruction.MemoryIndex != Register.None && instruction.MemoryDisplacement64 != 0)
        {
            var mIndex = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryIndex));
            return Memory(null, mIndex, unchecked((long)instruction.MemoryDisplacement64), instruction.MemoryIndexScale);
        }

        //No index (and so no scale)
        if (instruction.MemoryBase != Register.None && instruction.MemoryDisplacement64 > 0)
        {
            var mBase = new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase));
            return Memory(mBase, addend: (long)instruction.MemoryDisplacement64);
        }

        //Only base
        if (instruction.MemoryBase != Register.None)
        {
            return Memory(new ISIL.Register(null, X86Utils.GetRegisterName(instruction.MemoryBase)));
        }

        //Only addend
        return Memory(addend: (long)instruction.MemoryDisplacement64);
    }
}
