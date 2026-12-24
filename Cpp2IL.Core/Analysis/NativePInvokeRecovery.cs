using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using Decoder = Iced.Intel.Decoder;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using NativeInstruction = Iced.Intel.Instruction;
using NativeRegister = Iced.Intel.Register;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Analysis;

// Recovers canonical IL2CPP inlined [DllImport] P/Invoke lazy-resolution diamonds:
//   checkBlock:  ptrReg = [cacheAddr]; if (ptrReg != 0) goto callBlock; else goto slowBlock;
//   slowBlock:   init PInvokeArguments on private stack; rax = il2cpp_codegen_resolve_pinvoke(&args);
//   storeBlock:  [cacheAddr] = rax; [ptrReg = rax]; goto callBlock;
//   callBlock:   ... IndirectCall/IndirectJump ptrReg, cAbiArgs...
// Only rewrites complete, proven diamonds matching a unique blittable PinvokeImpl method
// discovered structurally from the binary's own PinvokeImpl wrappers (zero hardcoded VAs).
internal static class NativePInvokeRecovery
{
    private const int MaxStringLength = 512;

    private sealed record PInvokeDescriptor(
        ulong CacheAddr,
        string ModuleName,
        string EntryPoint,
        int CallConv,
        int CharSet,
        int ParamSize,
        bool IsNoMangle,
        MethodAnalysisContext Method,
        bool IsBlittableDirect);

    private sealed class PInvokeIndex
    {
        internal ulong ResolvePInvokeVa;
        internal Dictionary<ulong, List<PInvokeDescriptor>> ByCacheAddr { get; } = [];
        internal Dictionary<(string Module, string Entry, int CallConv, int CharSet, int ParamSize, bool NoMangle), List<PInvokeDescriptor>> BySignature { get; } = [];
    }

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, PInvokeIndex> IndexCache = new();

    internal static void Run(MethodAnalysisContext method, Action<Instruction, Instruction> copyStackState)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false } pe
            || method.AppContext.InstructionSet is not X86InstructionSet)
            return;

        var graph = method.ControlFlowGraph;
        if (graph == null) return;

        var index = IndexCache.GetValue(method.AppContext, BuildIndex);
        if (index.ResolvePInvokeVa == 0 || index.ByCacheAddr.Count == 0)
            return;

        // Fast skip: only methods that directly call il2cpp_codegen_resolve_pinvoke.
        var hasResolveCall = false;
        foreach (var ins in graph.Instructions)
        {
            if (ins.OpCode == OpCode.Call && ins.Operands.Count >= 3
                && ins.Operands[0] is Immediate { UnsignedValue: var va } && va == index.ResolvePInvokeVa)
            {
                hasResolveCall = true;
                break;
            }
        }
        if (!hasResolveCall) return;

        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        if (convention == null) return;

        var anyChanged = false;
        var hoistedLoads = new List<(Block LoadBlock, int LoadIdx, Register PtrReg)>();
        while (true)
        {
            var matched = false;
            foreach (var slowBlock in graph.Blocks.ToArray())
            {
                if (!graph.Blocks.Contains(slowBlock)) continue;
                if (TryRecoverDiamond(method, pe, graph, index, convention, slowBlock, copyStackState, hoistedLoads))
                {
                    matched = true;
                    anyChanged = true;
                }
            }
            if (!matched) break;
        }

        foreach (var (loadBlock, loadIdx, ptrReg) in hoistedLoads)
        {
            if (loadIdx >= 0 && loadIdx < loadBlock.Instructions.Count
                && loadBlock.Instructions[loadIdx].OpCode != OpCode.Nop
                && NativeInternalCallRecovery.IsRegisterDeadAfterCall(loadBlock, loadIdx, ptrReg, null))
            {
                loadBlock.Instructions[loadIdx].OpCode = OpCode.Nop;
                loadBlock.Instructions[loadIdx].SetOperands();
            }
        }

        if (anyChanged)
        {
            graph.RemoveUnreachableBlocks();
            graph.RemoveNops();
            graph.RemoveEmptyBlocks();
        }
    }

    private static bool TryRecoverDiamond(
        MethodAnalysisContext method,
        PE pe,
        ISILControlFlowGraph graph,
        PInvokeIndex index,
        BaseCallingConventionResolver convention,
        Block slowBlock,
        Action<Instruction, Instruction> copyStackState,
        List<(Block LoadBlock, int LoadIdx, Register PtrReg)> hoistedLoads)
    {
        if (slowBlock.Predecessors.Count != 1)
            return false;

        var checkBlock = slowBlock.Predecessors[0];
        if (checkBlock.Successors.Count != 2)
            return false;

        if (!TryMatchSlowAndStore(pe, slowBlock, index.ResolvePInvokeVa,
                out var args, out var cacheAddr, out var storePtrReg, out var storeBlock, out var callBlock))
            return false;

        var target = ResolveUniqueTarget(index, cacheAddr, args);
        if (target == null || !target.IsBlittableDirect || ReferenceEquals(target.Method, method) || target.Method.IsAbstract)
            return false;
        var resolvedMethod = target.Method;

        if (!NativeInternalCallRecovery.TryMatchCheckBlock(graph, checkBlock, slowBlock, callBlock, (long)cacheAddr, storePtrReg,
                out var ptrReg, out var loadBlock, out var loadIdx, out var testStartIdx))
            return false;

        // Require simple 2-predecessor diamond into callBlock ({checkBlock, storeBlock}).
        if (callBlock.Predecessors.Count != 2
            || !callBlock.Predecessors.Contains(checkBlock)
            || !callBlock.Predecessors.Contains(storeBlock))
            return false;

        if (!NativeInternalCallRecovery.TryFindIndirectDispatch(callBlock, ptrReg, out var callIdx, out var dispatchIns, out var isTailCall))
            return false;

        Register? retReg = resolvedMethod.IsVoid ? null : convention.ReturnRegister(resolvedMethod);
        if (isTailCall)
        {
            if (method.IsVoid)
            {
                if (!resolvedMethod.IsVoid && convention.ReturnsViaHiddenBuffer(resolvedMethod))
                    return false;
            }
            else
            {
                if (resolvedMethod.IsVoid)
                    return false;
                if (retReg!.Value.Name != convention.ReturnRegister(method).Name)
                    return false;
                if (convention.ReturnsViaHiddenBuffer(resolvedMethod) != convention.ReturnsViaHiddenBuffer(method))
                    return false;
            }
            if (callBlock.Successors.Count != 1 || callBlock.Successors[0] != graph.ExitBlock)
                return false;
        }
        else
        {
            if (!NativeInternalCallRecovery.IsRegisterDeadAfterCall(callBlock, callIdx, ptrReg, retReg))
                return false;
        }

        // Build exact Win64 C ABI arguments (no trailing MethodInfo* slot).
        var managedArgs = isTailCall
            ? convention.ResolveForManagedAtEntry(resolvedMethod)
            : convention.ResolveForManaged(resolvedMethod);
        if (managedArgs.Length == 0)
            return false;
        var pinvokeArgs = managedArgs.Take(managedArgs.Length - 1).ToArray();

        dispatchIns.NativeArgumentRegisters = null;
        dispatchIns.NativeStackArgumentOffsets = null;
        if (resolvedMethod.IsVoid)
        {
            dispatchIns.OpCode = OpCode.CallVoid;
            var ops = new List<IOperand>(1 + pinvokeArgs.Length) { resolvedMethod };
            ops.AddRange(pinvokeArgs);
            dispatchIns.SetOperands(ops);
        }
        else
        {
            dispatchIns.OpCode = OpCode.Call;
            var ops = new List<IOperand>(2 + pinvokeArgs.Length) { resolvedMethod, retReg!.Value };
            ops.AddRange(pinvokeArgs);
            dispatchIns.SetOperands(ops);
        }
        convention.AddNativeReturnBuffer(dispatchIns, resolvedMethod);

        // Remove any linked floating-return placeholder emitted after the original IndirectCall.
        if (!isTailCall && callIdx + 1 < callBlock.Instructions.Count
            && callBlock.Instructions[callIdx + 1] is { OpCode: OpCode.UnknownValue } linkedUnk
            && ReferenceEquals(linkedUnk.NativeValueProducer, dispatchIns))
        {
            linkedUnk.OpCode = OpCode.Nop;
            linkedUnk.SetOperands();
        }

        if (isTailCall)
        {
            Instruction retIns;
            if (method.IsVoid)
            {
                retIns = new Instruction(dispatchIns.Index, OpCode.Return);
            }
            else if ((IntegerSignature.WidthOf(method.ReturnType) ?? NativeScalarValueLayout.RegisterWidth(method.ReturnType)) is { } returnWidth
                && retReg!.Value.Name == "rax")
            {
                var returned = new Register(null, "TEMP_INTEGER_RETURN");
                var extract = new Instruction(dispatchIns.Index, OpCode.IntegerExtract, returned, retReg.Value,
                    new Immediate(returnWidth), new Immediate(0), new Immediate(0));
                copyStackState(extract, dispatchIns);
                callBlock.Instructions.Insert(callIdx + 1, extract);
                callIdx++;
                retIns = new Instruction(dispatchIns.Index, OpCode.Return, returned);
            }
            else
            {
                retIns = new Instruction(dispatchIns.Index, OpCode.Return, retReg!.Value);
            }
            copyStackState(retIns, dispatchIns);
            callBlock.Instructions.Insert(callIdx + 1, retIns);
            callBlock.CalculateBlockType();
        }

        // Remove cache load + null-test in checkBlock, rewiring directly to callBlock.
        if (loadBlock == checkBlock)
        {
            checkBlock.Instructions[loadIdx].OpCode = OpCode.Nop;
            checkBlock.Instructions[loadIdx].SetOperands();
        }
        else
        {
            hoistedLoads.Add((loadBlock, loadIdx, ptrReg));
        }
        for (var i = testStartIdx; i < checkBlock.Instructions.Count - 1; i++)
        {
            checkBlock.Instructions[i].OpCode = OpCode.Nop;
            checkBlock.Instructions[i].SetOperands();
        }

        var terminator = checkBlock.Instructions[^1];
        terminator.OpCode = OpCode.Jump;
        terminator.SetOperands(callBlock);

        checkBlock.Successors.Remove(slowBlock);
        slowBlock.Predecessors.Remove(checkBlock);
        if (!checkBlock.Successors.Contains(callBlock))
            checkBlock.Successors.Add(callBlock);
        if (!callBlock.Predecessors.Contains(checkBlock))
            callBlock.Predecessors.Add(checkBlock);
        checkBlock.CalculateBlockType();

        storeBlock.Successors.Remove(callBlock);
        callBlock.Predecessors.Remove(storeBlock);
        return true;
    }

    private readonly record struct ParsedPInvokeArgs(
        string ModuleName, string EntryPoint, int CallConv, int CharSet, int ParamSize, bool IsNoMangle);

    private static bool TryMatchSlowAndStore(
        PE pe,
        Block slowBlock,
        ulong resolvePInvokeVa,
        out ParsedPInvokeArgs args,
        out ulong cacheAddr,
        out Register ptrReg,
        out Block storeBlock,
        out Block callBlock)
    {
        args = default;
        cacheAddr = 0;
        ptrReg = new Register(null, "rax");
        storeBlock = null!;
        callBlock = null!;

        var insns = slowBlock.Instructions;
        var callIdx = -1;
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (ins.OpCode == OpCode.Call && ins.Operands.Count >= 3
                && ins.Operands[0] is Immediate { UnsignedValue: var va } && va == resolvePInvokeVa
                && ins.Operands[1] is Register { Name: "rax" })
            {
                if (callIdx >= 0) return false;
                callIdx = i;
            }
        }
        if (callIdx < 0) return false;

        // Track stack writes and register constants before Call resolvePInvokeVa.
        int? argBase = null;
        var regImm = new Dictionary<int, long>();
        var stackVals = new Dictionary<int, long>();
        for (var i = 0; i < callIdx; i++)
        {
            var ins = insns[i];
            if (ins.OpCode == OpCode.Nop) continue;
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                return false;
            if (ins.Destination is MemoryOperand) return false;

            if (ins is { OpCode: OpCode.Move, Operands: [Register dst, Immediate imm] })
            {
                regImm[dst.Number] = imm.Value;
                if (dst.Name == "rcx") argBase = null;
            }
            else if (ins is { OpCode: OpCode.Move, Operands: [Register dstR, Register srcR] })
            {
                if (regImm.TryGetValue(srcR.Number, out var v)) regImm[dstR.Number] = v;
                else regImm.Remove(dstR.Number);
                if (dstR.Name == "rcx") argBase = null;
            }
            else if (ins is { OpCode: OpCode.Move, Operands: [Register { Name: "rcx" }, AddressOf { Target: StackOffset baseSlot }] })
            {
                argBase = baseSlot.Offset;
                regImm.Remove(new Register(null, "rcx").Number);
            }
            else if (ins is { OpCode: OpCode.Move, Operands: [StackOffset slot, var val] })
            {
                long? num = val switch
                {
                    Immediate im => im.Value,
                    Register r when regImm.TryGetValue(r.Number, out var rv) => rv,
                    _ => null,
                };
                if (num != null)
                    stackVals[slot.Offset] = num.Value;
                else
                    stackVals.Remove(slot.Offset);
            }
            else if (ins is { OpCode: OpCode.IntegerInsert, Operands: [Register iDst, _, Immediate iVal, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
            {
                regImm[iDst.Number] = iVal.Value;
                if (iDst.Name == "rcx") argBase = null;
            }
            else if (ins.Destination is Register written)
            {
                regImm.Remove(written.Number);
                if (written.Name == "rcx") argBase = null;
            }
        }

        if (argBase == null) return false;
        var b = argBase.Value;
        if (!stackVals.TryGetValue(b + 0x00, out var modVa)
            || !stackVals.TryGetValue(b + 0x08, out var modLen)
            || !stackVals.TryGetValue(b + 0x10, out var entVa)
            || !stackVals.TryGetValue(b + 0x18, out var entLen)
            || !stackVals.TryGetValue(b + 0x20, out var callConv)
            || !stackVals.TryGetValue(b + 0x24, out var charSet)
            || !stackVals.TryGetValue(b + 0x28, out var paramSize)
            || !stackVals.TryGetValue(b + 0x2C, out var isNoMangle))
            return false;

        var modName = ReadReadOnlyUtf16(pe, unchecked((ulong)modVa), modLen);
        var entName = ReadReadOnlyAscii(pe, unchecked((ulong)entVa), entLen);
        if (modName == null || entName == null) return false;
        args = new ParsedPInvokeArgs(modName, entName, checked((int)callConv), checked((int)charSet), checked((int)paramSize), isNoMangle != 0);

        // Locate storeBlock (either remaining instructions of slowBlock or sole single-pred fallthrough block after Call).
        int startIdx;
        if (callIdx == insns.Count - 1)
        {
            if (slowBlock.Successors.Count != 1) return false;
            storeBlock = slowBlock.Successors[0];
            if (storeBlock.Predecessors.Count != 1 || storeBlock.Predecessors[0] != slowBlock || storeBlock.Successors.Count != 1)
                return false;
            startIdx = 0;
        }
        else
        {
            if (slowBlock.Successors.Count != 1) return false;
            storeBlock = slowBlock;
            startIdx = callIdx + 1;
        }

        callBlock = storeBlock.Successors[0];
        var foundStore = false;
        for (var i = startIdx; i < storeBlock.Instructions.Count; i++)
        {
            var ins = storeBlock.Instructions[i];
            if (ins.OpCode is OpCode.Nop or OpCode.Jump) continue;
            if (!foundStore && ins is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem, Register { Name: "rax" }] })
            {
                cacheAddr = unchecked((ulong)mem.Addend);
                foundStore = true;
                continue;
            }
            if (ins is { OpCode: OpCode.Move, Operands: [Register dst, Register { Name: "rax" }] })
            {
                ptrReg = dst;
                continue;
            }
            return false;
        }
        return foundStore;
    }

    private static PInvokeDescriptor? ResolveUniqueTarget(PInvokeIndex index, ulong cacheAddr, ParsedPInvokeArgs args)
    {
        if (index.ByCacheAddr.TryGetValue(cacheAddr, out var byCache))
        {
            var matching = byCache.Where(d => d.ModuleName == args.ModuleName && d.EntryPoint == args.EntryPoint
                && d.CallConv == args.CallConv && d.CharSet == args.CharSet
                && d.ParamSize == args.ParamSize && d.IsNoMangle == args.IsNoMangle).ToList();
            if (matching.Count == 1) return matching[0];
            return null;
        }
        var sigKey = (args.ModuleName, args.EntryPoint, args.CallConv, args.CharSet, args.ParamSize, args.IsNoMangle);
        if (index.BySignature.TryGetValue(sigKey, out var bySig) && bySig.Count == 1)
            return bySig[0];
        return null;
    }

    private static PInvokeIndex BuildIndex(ApplicationAnalysisContext app)
    {
        var result = new PInvokeIndex();
        if (app.Binary is not PE { is32Bit: false } pe)
            return result;

        var pinvokes = app.AllTypes.SelectMany(t => t.Methods)
            .Where(m => (m.Attributes & MethodAttributes.PinvokeImpl) != 0 && m.UnderlyingPointer != 0)
            .ToArray();
        if (pinvokes.Length == 0)
            return result;

        // Step 1: Discover and structurally verify il2cpp_codegen_resolve_pinvoke from PinvokeImpl wrappers.
        var candidateTargets = new HashSet<ulong>();
        var parsedWrappers = new List<(MethodAnalysisContext Method, ulong ResolveTarget, ulong CacheAddr, ParsedPInvokeArgs Args, bool NoOtherCalls)>();

        foreach (var m in pinvokes)
        {
            if (TryParseWrapperNativeBody(pe, m.UnderlyingPointer, out var target, out var cacheAddr, out var parsedArgs, out var noOtherCalls))
            {
                candidateTargets.Add(target);
                parsedWrappers.Add((m, target, cacheAddr, parsedArgs, noOtherCalls));
            }
        }

        var verified = candidateTargets.Where(va => VerifyResolvePInvokeHelper(pe, va)).ToList();
        if (verified.Count != 1)
            return result;
        result.ResolvePInvokeVa = verified[0];

        // Step 2: Index every PinvokeImpl method whose wrapper calls the verified helper.
        foreach (var (m, target, cacheAddr, parsedArgs, noOtherCalls) in parsedWrappers)
        {
            if (target != result.ResolvePInvokeVa) continue;
            var blittable = noOtherCalls && IsBlittableSignature(m);
            var desc = new PInvokeDescriptor(cacheAddr, parsedArgs.ModuleName, parsedArgs.EntryPoint,
                parsedArgs.CallConv, parsedArgs.CharSet, parsedArgs.ParamSize, parsedArgs.IsNoMangle, m, blittable);

            if (!result.ByCacheAddr.TryGetValue(cacheAddr, out var cacheList))
                result.ByCacheAddr[cacheAddr] = cacheList = [];
            cacheList.Add(desc);

            var sigKey = (desc.ModuleName, desc.EntryPoint, desc.CallConv, desc.CharSet, desc.ParamSize, desc.IsNoMangle);
            if (!result.BySignature.TryGetValue(sigKey, out var sigList))
                result.BySignature[sigKey] = sigList = [];
            sigList.Add(desc);
        }

        return result;
    }

    private static bool TryParseWrapperNativeBody(PE pe, ulong entryVa,
        out ulong resolveTarget, out ulong cacheAddr, out ParsedPInvokeArgs args, out bool noOtherCalls)
    {
        resolveTarget = 0;
        cacheAddr = 0;
        args = default;
        noOtherCalls = false;

        if (!pe.TryReadReadOnlyExecutableBytes(entryVa, 320, out var bytes) || bytes.Length < 16)
            return false;

        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = entryVa;
        var insns = new List<NativeInstruction>(96);
        while (insns.Count < 96 && decoder.IP < entryVa + (ulong)bytes.Length)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) break;
            insns.Add(ins);
            if (ins.Mnemonic == Mnemonic.Int3) break;
        }

        var directCallIdx = -1;
        var otherDirectCalls = 0;
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (ins.FlowControl == FlowControl.Call && ins.Op0Kind == OpKind.NearBranch64)
            {
                // Look for `mov [rip+cache], rax` immediately after the call (within 3 insns).
                var foundCache = 0UL;
                for (var j = i + 1; j < insns.Count && j <= i + 4; j++)
                {
                    var nxt = insns[j];
                    if (nxt.Mnemonic == Mnemonic.Mov && nxt.Op0Kind == OpKind.Memory && nxt.IsIPRelativeMemoryOperand
                        && nxt.Op1Kind == OpKind.Register && nxt.Op1Register == NativeRegister.RAX)
                    {
                        foundCache = nxt.IPRelativeMemoryAddress;
                        break;
                    }
                    if (nxt.FlowControl != FlowControl.Next) break;
                }
                if (foundCache != 0 && directCallIdx < 0)
                {
                    directCallIdx = i;
                    resolveTarget = ins.NearBranchTarget;
                    cacheAddr = foundCache;
                }
                else
                {
                    otherDirectCalls++;
                }
            }
        }
        if (directCallIdx < 0 || cacheAddr == 0) return false;
        noOtherCalls = otherDirectCalls == 0;

        // Parse PInvokeArguments stores preceding directCallIdx.
        int? baseDisp = null;
        var regImm = new Dictionary<NativeRegister, long>();
        var rspVals = new Dictionary<int, long>();
        for (var i = 0; i < directCallIdx; i++)
        {
            var ins = insns[i];
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register)
            {
                var dst = ins.Op0Register.GetFullRegister();
                if (ins.IsIPRelativeMemoryOperand)
                    regImm[dst] = unchecked((long)ins.IPRelativeMemoryAddress);
                else if (dst == NativeRegister.RCX && ins.MemoryBase == NativeRegister.RSP && ins.MemoryIndex == NativeRegister.None)
                    baseDisp = checked((int)ins.MemoryDisplacement64);
                else
                    regImm.Remove(dst);
            }
            else if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register)
            {
                regImm[ins.Op0Register.GetFullRegister()] = 0;
            }
            else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register)
            {
                var dst = ins.Op0Register.GetFullRegister();
                if (ins.Op1Kind.IsImmediate())
                    regImm[dst] = unchecked((long)ins.GetImmediate(1));
                else if (ins.Op1Kind == OpKind.Register && regImm.TryGetValue(ins.Op1Register.GetFullRegister(), out var rv))
                    regImm[dst] = rv;
                else
                    regImm.Remove(dst);
            }
            else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory
                && ins.MemoryBase == NativeRegister.RSP && ins.MemoryIndex == NativeRegister.None)
            {
                var disp = checked((int)ins.MemoryDisplacement64);
                long? val = null;
                if (ins.Op1Kind.IsImmediate())
                    val = unchecked((long)ins.GetImmediate(1));
                else if (ins.Op1Kind == OpKind.Register && regImm.TryGetValue(ins.Op1Register.GetFullRegister(), out var rv))
                    val = rv;
                if (val != null) rspVals[disp] = val.Value;
                else rspVals.Remove(disp);
            }
        }
        if (baseDisp == null) return false;
        var b = baseDisp.Value;
        if (!rspVals.TryGetValue(b + 0x00, out var modVa)
            || !rspVals.TryGetValue(b + 0x08, out var modLen)
            || !rspVals.TryGetValue(b + 0x10, out var entVa)
            || !rspVals.TryGetValue(b + 0x18, out var entLen)
            || !rspVals.TryGetValue(b + 0x20, out var callConv)
            || !rspVals.TryGetValue(b + 0x24, out var charSet)
            || !rspVals.TryGetValue(b + 0x28, out var paramSize)
            || !rspVals.TryGetValue(b + 0x2C, out var isNoMangle))
            return false;

        var modName = ReadReadOnlyUtf16(pe, unchecked((ulong)modVa), modLen);
        var entName = ReadReadOnlyAscii(pe, unchecked((ulong)entVa), entLen);
        if (modName == null || entName == null) return false;
        args = new ParsedPInvokeArgs(modName, entName, checked((int)callConv), checked((int)charSet), checked((int)paramSize), isNoMangle != 0);
        return true;
    }

    private static bool VerifyResolvePInvokeHelper(PE pe, ulong helperVa)
    {
        if (!pe.TryReadReadOnlyExecutableBytes(helperVa, 320, out var bytes) || bytes.Length < 16)
            return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = helperVa;
        var sawInternalStr = false;
        var sawOffset24 = false;
        var sawOffset10 = false;
        for (var i = 0; i < 80 && decoder.IP < helperVa + (ulong)bytes.Length; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) break;
            if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand)
            {
                var s = ReadReadOnlyAscii(pe, ins.IPRelativeMemoryAddress, 10);
                if (s == "__Internal") sawInternalStr = true;
            }
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == NativeRegister.None && ins.MemoryBase != NativeRegister.RIP)
            {
                if (ins.MemoryDisplacement64 == 0x24) sawOffset24 = true;
                if (ins.MemoryDisplacement64 == 0x10) sawOffset10 = true;
            }
        }
        return sawInternalStr && (sawOffset24 || sawOffset10);
    }

    private static bool IsBlittableSignature(MethodAnalysisContext m)
    {
        if (!m.IsStatic) return false;
        if (!m.IsVoid && !IsBlittableType(m.ReturnType, allowBool: false))
            return false;
        foreach (var p in m.Parameters)
            if (!IsBlittableType(p.ParameterType, allowBool: false))
                return false;
        return true;
    }

    private static bool IsBlittableType(TypeAnalysisContext t, bool allowBool)
    {
        if (t is PointerTypeAnalysisContext) return true;
        if (t is ByRefTypeAnalysisContext br) return IsBlittableType(br.ElementType, allowBool: false);
        if (t.IsEnumType && t.EnumUnderlyingType is { } u) t = u;
        return t.FullName switch
        {
            "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                or "System.IntPtr" or "System.UIntPtr" or "System.Single" or "System.Double" => true,
            "System.Boolean" => allowBool,
            _ => false,
        };
    }

    private static string? ReadReadOnlyUtf16(PE pe, ulong va, long charCount)
    {
        if (charCount <= 0 || charCount > MaxStringLength) return null;
        var byteLen = checked((int)(charCount * 2));
        if (!pe.TryReadReadOnlyBytes(va, byteLen, out var raw) || raw.Length != byteLen) return null;
        return Encoding.Unicode.GetString(raw);
    }

    private static string? ReadReadOnlyAscii(PE pe, ulong va, long byteCount)
    {
        if (byteCount <= 0 || byteCount > MaxStringLength) return null;
        var len = checked((int)byteCount);
        if (!pe.TryReadReadOnlyBytes(va, len, out var raw) || raw.Length != len) return null;
        for (var i = 0; i < len; i++)
            if (raw[i] == 0) return null;
        return Encoding.UTF8.GetString(raw);
    }
}
