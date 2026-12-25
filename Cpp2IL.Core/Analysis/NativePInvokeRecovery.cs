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
        bool IsBlittableDirect,
        bool IsStringMarshaledDirect);

    private sealed class PInvokeIndex
    {
        internal ulong ResolvePInvokeVa;
        internal ulong MarshalStringVa;
        internal ulong MarshalFreeIatVa;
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
            var entryConsts = ComputeBlockEntryConstants(graph);
            var matched = false;
            foreach (var slowBlock in graph.Blocks.ToArray())
            {
                if (!graph.Blocks.Contains(slowBlock)) continue;
                if (TryRecoverDiamond(method, pe, graph, index, convention, slowBlock, entryConsts, copyStackState, hoistedLoads))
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
        Dictionary<Block, Dictionary<int, long>> entryConsts,
        Action<Instruction, Instruction> copyStackState,
        List<(Block LoadBlock, int LoadIdx, Register PtrReg)> hoistedLoads)
    {
        if (slowBlock.Predecessors.Count != 1)
            return false;

        var checkBlock = slowBlock.Predecessors[0];
        if (checkBlock.Successors.Count != 2)
            return false;

        var initialRegImm = entryConsts.TryGetValue(slowBlock, out var seeded)
            ? new Dictionary<int, long>(seeded)
            : new Dictionary<int, long>();
        if (TryFindZeroRegisterOnEdge(graph, checkBlock, slowBlock, out var zeroReg))
            initialRegImm[zeroReg.Number] = 0;

        if (!TryMatchSlowAndStore(pe, slowBlock, index.ResolvePInvokeVa, initialRegImm,
                out var args, out var cacheAddr, out var storePtrReg, out var storeBlock, out var callBlock))
            return false;

        var target = ResolveUniqueTarget(index, cacheAddr, args);
        if (target == null || (!target.IsBlittableDirect && !target.IsStringMarshaledDirect)
            || ReferenceEquals(target.Method, method) || target.Method.IsAbstract)
            return false;
        var resolvedMethod = target.Method;

        // Require simple 2-predecessor diamond into callBlock ({checkBlock, storeBlock}).
        if (callBlock.Predecessors.Count != 2
            || !callBlock.Predecessors.Contains(checkBlock)
            || !callBlock.Predecessors.Contains(storeBlock))
            return false;

        var directMemoryCheck = false;
        Register ptrReg;
        Block loadBlock;
        int loadIdx;
        int testStartIdx;
        if (NativeInternalCallRecovery.TryMatchCheckBlock(graph, checkBlock, slowBlock, callBlock, (long)cacheAddr, storePtrReg,
                out ptrReg, out loadBlock, out loadIdx, out testStartIdx))
        {
            directMemoryCheck = false;
        }
        else if (TryMatchDirectMemoryCheckBlock(graph, checkBlock, slowBlock, callBlock, (long)cacheAddr, out testStartIdx))
        {
            directMemoryCheck = true;
            ptrReg = default;
            loadBlock = checkBlock;
            loadIdx = testStartIdx;
        }
        else
        {
            return false;
        }

        // Handle string-marshaled P/Invoke (`il2cpp_codegen_marshal_string` + `IndirectCall [cacheAddr]|ptrReg` + `CoTaskMemFree` cleanup).
        if (target.IsStringMarshaledDirect && !target.IsBlittableDirect)
        {
            return TryRecoverStringMarshaledCall(method, graph, index, convention, resolvedMethod, cacheAddr,
                checkBlock, slowBlock, storeBlock, callBlock, directMemoryCheck, ptrReg, loadBlock, loadIdx, testStartIdx, hoistedLoads);
        }

        int callIdx;
        Instruction dispatchIns;
        bool isTailCall;
        if (directMemoryCheck)
        {
            if (!TryFindMemoryIndirectDispatch(callBlock, (long)cacheAddr, out callIdx, out dispatchIns, out isTailCall))
                return false;
        }
        else if (!NativeInternalCallRecovery.TryFindIndirectDispatch(callBlock, ptrReg, out callIdx, out dispatchIns, out isTailCall))
        {
            return false;
        }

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
        else if (!directMemoryCheck)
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
        if (!directMemoryCheck)
        {
            if (loadBlock == checkBlock)
            {
                checkBlock.Instructions[loadIdx].OpCode = OpCode.Nop;
                checkBlock.Instructions[loadIdx].SetOperands();
            }
            else
            {
                hoistedLoads.Add((loadBlock, loadIdx, ptrReg));
            }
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

    // Matches direct-memory cache check `cmp qword ptr [cacheAddr], 0; jne callBlock` (or `je slowBlock`).
    private static bool TryMatchDirectMemoryCheckBlock(ISILControlFlowGraph graph, Block checkBlock, Block slowBlock, Block callBlock, long cacheAddr, out int testStartIdx)
    {
        testStartIdx = -1;
        var insns = checkBlock.Instructions;
        if (insns.Count < 3 || insns[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [var takenOp, Register condReg] })
            return false;
        var taken = takenOp switch
        {
            Block b => b,
            Instruction ti => graph.FindBlockByInstruction(ti),
            _ => null,
        };
        if (taken == null || (taken != callBlock && taken != slowBlock)) return false;
        var expectZeroTaken = taken == slowBlock;

        var negated = false;
        var curReg = condReg;
        var idx = insns.Count - 2;
        while (idx >= 0)
        {
            if (insns[idx].OpCode == OpCode.Nop) { idx--; continue; }
            if (insns[idx] is { OpCode: OpCode.Not, Operands: [Register notDst, Register notSrc] } && notDst.Number == curReg.Number)
            {
                negated = !negated;
                curReg = notSrc;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.CheckEqual, Operands: [Register eqDst, Register eqSrc, Immediate { Value: 0 }] } && eqDst.Number == curReg.Number)
            {
                negated = !negated;
                curReg = eqSrc;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.CheckNotEqual, Operands: [Register neDst, Register neSrc, Immediate { Value: 0 }] } && neDst.Number == curReg.Number)
            {
                curReg = neSrc;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.Move, Operands: [Register mvDst, Register mvSrc] } && mvDst.Number == curReg.Number)
            {
                curReg = mvSrc;
                idx--;
                continue;
            }
            break;
        }
        // Scan back over unused flag definitions (CF/SF/OF/PF) produced by the same `cmp`.
        var cmpIdx = -1;
        Register cmpTmp = default;
        for (var k = idx; k >= 0; k--)
        {
            var cur = insns[k];
            if (cur is { OpCode: OpCode.IntegerCompareFlag, Operands: [Register flagDst, Register lhs, Immediate { Value: 0 }, Immediate { Value: 64 }, Immediate flagKind] })
            {
                if (flagDst.Number == curReg.Number && flagKind.Value == (int)IntegerFlag.Zero)
                {
                    cmpIdx = k;
                    cmpTmp = lhs;
                }
                continue;
            }
            if (cmpIdx >= 0 && cur is { OpCode: OpCode.Move, Operands: [Register loadDst, MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem] }
                && loadDst.Number == cmpTmp.Number && mem.Addend == cacheAddr)
            {
                // `IntegerCompareFlag(..., Zero)` is true when [cacheAddr] == 0.
                // With `negated == false`, taken branch is taken when [cacheAddr] == 0 (`je`).
                // With `negated == true`, taken branch is taken when [cacheAddr] != 0 (`jne`).
                var zeroIsTaken = !negated;
                if (zeroIsTaken != expectZeroTaken) return false;
                testStartIdx = k;
                return true;
            }
            break;
        }
        return false;
    }

    private static bool TryFindMemoryIndirectDispatch(Block callBlock, long cacheAddr, out int callIdx, out Instruction dispatchIns, out bool isTailCall)
    {
        callIdx = -1;
        dispatchIns = null!;
        isTailCall = false;
        for (var i = 0; i < callBlock.Instructions.Count; i++)
        {
            var ins = callBlock.Instructions[i];
            if (ins.IsCall) return false;
            if (ins is { OpCode: OpCode.IndirectCall or OpCode.IndirectJump, Operands: [MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem, ..] }
                && mem.Addend == cacheAddr)
            {
                callIdx = i;
                dispatchIns = ins;
                isTailCall = ins.OpCode == OpCode.IndirectJump;
                return true;
            }
            if (ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump) return false;
        }
        return false;
    }

    // Recovers an inlined string-marshaling P/Invoke with verified `il2cpp_codegen_marshal_string`
    // and null-guarded `CoTaskMemFree` cleanup (supporting 1+ System.String in-parameters on Win64).
    private static bool TryRecoverStringMarshaledCall(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        PInvokeIndex index,
        BaseCallingConventionResolver convention,
        MethodAnalysisContext resolvedMethod,
        ulong cacheAddr,
        Block checkBlock,
        Block slowBlock,
        Block storeBlock,
        Block callBlock,
        bool directMemoryCheck,
        Register ptrReg,
        Block loadBlock,
        int loadIdx,
        int testStartIdx,
        List<(Block LoadBlock, int LoadIdx, Register PtrReg)> hoistedLoads)
    {
        if (index.MarshalStringVa == 0 || index.MarshalFreeIatVa == 0)
            return false;

        // Require non-tail-call with exactly 1 System.String parameter for clean 1:1 marshal+free matching.
        var strParamIndices = new List<int>();
        for (var p = 0; p < resolvedMethod.Parameters.Count; p++)
            if (resolvedMethod.Parameters[p].ParameterType.FullName == "System.String")
                strParamIndices.Add(p);
        if (strParamIndices.Count != 1)
            return false;
        var strParamIdx = strParamIndices[0];

        var managedArgs = convention.ResolveForManaged(resolvedMethod);
        if (managedArgs.Length == 0) return false;
        var pinvokeArgs = managedArgs.Take(managedArgs.Length - 1).ToArray();
        if (strParamIdx >= pinvokeArgs.Length || pinvokeArgs[strParamIdx] is not Register strAbiReg)
            return false;

        // Build a straight-line single-pred/single-succ block chain starting at `callBlock`
        // (because ISILControlFlowGraph splits blocks right after every Call / IndirectCall):
        //   marshalBlock (`Call MarshalStringVa`) -> dispatchBlock (`IndirectCall [cacheAddr]|ptrReg`) -> testBlock (`test savedPtrReg; je afterFree`).
        var chainBlocks = new List<Block> { callBlock };
        var curBlk = callBlock;
        while (chainBlocks.Count < 4 && curBlk.Successors.Count == 1)
        {
            var nextBlk = curBlk.Successors[0];
            if (nextBlk.Predecessors.Count != 1 || nextBlk.Predecessors[0] != curBlk || chainBlocks.Contains(nextBlk))
                break;
            chainBlocks.Add(nextBlk);
            curBlk = nextBlk;
            if (curBlk.Successors.Count == 2) break;
        }
        var flat = new List<(Block Blk, int Idx, Instruction Ins)>();
        foreach (var b in chainBlocks)
            for (var ii = 0; ii < b.Instructions.Count; ii++)
                flat.Add((b, ii, b.Instructions[ii]));

        var marshalFlatIdx = -1;
        var dispatchFlatIdx = -1;
        for (var i = 0; i < flat.Count; i++)
        {
            var ins = flat[i].Ins;
            if (ins.OpCode == OpCode.Call && ins.Operands.Count >= 3
                && ins.Operands[0] is Immediate { UnsignedValue: var va } && va == index.MarshalStringVa
                && ins.Operands[1] is Register { Name: "rax" })
            {
                if (marshalFlatIdx >= 0 || dispatchFlatIdx >= 0) return false;
                marshalFlatIdx = i;
                continue;
            }
            if (ins.IsCall) return false;
            if (ins.OpCode == OpCode.IndirectCall && ins.Operands.Count >= 2)
            {
                var matchesTarget = directMemoryCheck
                    ? ins.Operands[0] is MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } m && m.Addend == (long)cacheAddr
                    : ins.Operands[0] is Register r && r.Number == ptrReg.Number;
                if (!matchesTarget || marshalFlatIdx < 0 || dispatchFlatIdx >= 0) return false;
                dispatchFlatIdx = i;
                continue;
            }
            if (ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump) return false;
        }
        if (marshalFlatIdx < 0 || dispatchFlatIdx < 0) return false;

        var testBlock = chainBlocks[^1];
        if (testBlock.Successors.Count != 2) return false;

        // Find the original managed string operand fed into `rcx` of `MarshalStringVa`.
        IOperand? managedStrArg = null;
        var marshalRcxFlatIdx = -1;
        var rcxNum = new Register(null, "rcx").Number;
        for (var k = marshalFlatIdx - 1; k >= 0; k--)
        {
            var prev = flat[k].Ins;
            if (prev.OpCode is OpCode.Nop or OpCode.Jump) continue;
            if (prev.Destination is Register dr && dr.Number == rcxNum)
            {
                if (prev is { OpCode: OpCode.Move, Operands: [_, var src] } && src is Register or StackOffset or MemoryOperand or Immediate)
                {
                    managedStrArg = src;
                    marshalRcxFlatIdx = k;
                }
                break;
            }
        }
        if (managedStrArg == null) return false;

        // Track `rax` (the marshaled `char*`) from `marshalFlatIdx + 1` to `dispatchFlatIdx` and verify it reaches `strAbiReg`.
        var raxNum = new Register(null, "rax").Number;
        var marshaledAliases = new HashSet<int> { raxNum };
        Register? savedPtrReg = null;
        var savedMoveFlatIdx = -1;
        var strArgMoveFlatIdx = -1;
        for (var k = marshalFlatIdx + 1; k < dispatchFlatIdx; k++)
        {
            var cur = flat[k].Ins;
            if (cur.OpCode is OpCode.Nop or OpCode.Jump or OpCode.UnknownValue) continue;
            if (cur is { OpCode: OpCode.Move, Operands: [Register dst, Register src] } && marshaledAliases.Contains(src.Number))
            {
                marshaledAliases.Add(dst.Number);
                if (dst.Number == strAbiReg.Number) strArgMoveFlatIdx = k;
                else if (savedPtrReg == null) { savedPtrReg = dst; savedMoveFlatIdx = k; }
            }
            else if (cur.Destination is Register ov)
            {
                marshaledAliases.Remove(ov.Number);
            }
            else if (cur.Operands.Any(o => o is Register r && marshaledAliases.Contains(r.Number)))
            {
                return false; // marshaled pointer escaped to memory or arithmetic!
            }
        }
        if (!marshaledAliases.Contains(strAbiReg.Number) || savedPtrReg == null)
            return false;

        var retReg = resolvedMethod.IsVoid ? (Register?)null : convention.ReturnRegister(resolvedMethod);
        var (dispatchBlock, dispatchIdxInBlk, dispatchIns) = flat[dispatchFlatIdx];
        if (!directMemoryCheck && !NativeInternalCallRecovery.IsRegisterDeadAfterCall(dispatchBlock, dispatchIdxInBlk, ptrReg, retReg))
            return false;

        // Match the post-call null-guarded `CoTaskMemFree(savedPtrReg)` diamond at the end of `testBlock`:
        var testInsns = testBlock.Instructions;
        if (testInsns.Count == 0 || testInsns[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [var freeSkipOp, Register freeCondReg] })
            return false;
        var freeSkipTarget = freeSkipOp switch
        {
            Block b => b,
            Instruction ti => graph.FindBlockByInstruction(ti),
            _ => null,
        };
        if (freeSkipTarget == null) return false;
        var minTestIdx = testBlock == dispatchBlock ? dispatchIdxInBlk + 1 : 0;
        Block? freeBlock = null;
        Block? afterFree = null;
        var freeTestStart = -1;
        foreach (var candFree in testBlock.Successors)
        {
            var candAfter = testBlock.Successors.FirstOrDefault(s => s != candFree);
            if (candAfter == null || candFree.Predecessors.Count != 1 || candFree.Successors.Count != 1 || candFree.Successors[0] != candAfter)
                continue;
            if (!TryMatchNullTest(testBlock, minTestIdx, savedPtrReg.Value, freeCondReg, freeSkipTarget == candAfter, out var ts))
                continue;
            if (!TryMatchMarshalFreeBlock(candFree, savedPtrReg.Value, (long)index.MarshalFreeIatVa))
                continue;
            freeBlock = candFree;
            afterFree = candAfter;
            freeTestStart = ts;
            break;
        }
        if (freeBlock == null || afterFree == null || freeTestStart < 0)
            return false;

        // Ensure `savedPtrReg` is NOT read anywhere between `dispatchFlatIdx + 1` and `freeTestStart`,
        // AND is completely dead upon entering `afterFree` (so eliding `mov savedPtrReg, rax` and `CoTaskMemFree` is 100% sound!).
        var freeTestFlatStart = flat.FindIndex(e => e.Blk == testBlock && e.Idx == freeTestStart);
        if (freeTestFlatStart < 0) return false;
        for (var k = dispatchFlatIdx + 1; k < freeTestFlatStart; k++)
            if (flat[k].Ins.Operands.Any(o => o is Register r && r.Number == savedPtrReg.Value.Number))
                return false;
        if (!IsRegisterDeadAtBlockStart(afterFree, savedPtrReg.Value))
            return false;

        // Rewrite!
        // 1. Capture `managedStrArg` into a fresh temporary register right at `marshalFlatIdx` (before `savedPtrReg` may be overwritten).
        var (marshalBlock, marshalIdxInBlk, marshalIns) = flat[marshalFlatIdx];
        var capturedStr = new Register(null, "TEMP_PINVOKE_STR_" + marshalBlock.ID + "_" + marshalIdxInBlk);

        marshalIns.OpCode = OpCode.Move;
        marshalIns.SetOperands(capturedStr, managedStrArg);
        // Remove any linked floating-return placeholder emitted after the MarshalStringVa call.
        if (marshalFlatIdx + 1 < flat.Count
            && flat[marshalFlatIdx + 1].Ins is { OpCode: OpCode.UnknownValue } linkedMarshalUnk
            && ReferenceEquals(linkedMarshalUnk.NativeValueProducer, marshalIns))
        {
            linkedMarshalUnk.OpCode = OpCode.Nop;
            linkedMarshalUnk.SetOperands();
        }
        if (marshalRcxFlatIdx >= 0 && marshalRcxFlatIdx < marshalFlatIdx)
        {
            var rcxOverwritten = false;
            for (var k = marshalFlatIdx + 1; k < dispatchFlatIdx; k++)
                if (flat[k].Ins.Destination is Register dr && dr.Number == rcxNum) { rcxOverwritten = true; break; }
            if (rcxOverwritten) { flat[marshalRcxFlatIdx].Ins.OpCode = OpCode.Nop; flat[marshalRcxFlatIdx].Ins.SetOperands(); }
        }
        if (savedMoveFlatIdx >= 0) { flat[savedMoveFlatIdx].Ins.OpCode = OpCode.Nop; flat[savedMoveFlatIdx].Ins.SetOperands(); }
        if (strArgMoveFlatIdx >= 0) { flat[strArgMoveFlatIdx].Ins.OpCode = OpCode.Nop; flat[strArgMoveFlatIdx].Ins.SetOperands(); }

        // 2. Replace `IndirectCall` with managed `Call`/`CallVoid resolvedMethod` passing `capturedStr` in `strParamIdx`.
        pinvokeArgs[strParamIdx] = capturedStr;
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
        if (dispatchFlatIdx + 1 < flat.Count
            && flat[dispatchFlatIdx + 1].Ins is { OpCode: OpCode.UnknownValue } linkedUnk
            && ReferenceEquals(linkedUnk.NativeValueProducer, dispatchIns))
        {
            linkedUnk.OpCode = OpCode.Nop;
            linkedUnk.SetOperands();
        }

        // 3. Elide the null-guarded `CoTaskMemFree` diamond: nop test in `testBlock`, jump directly to `afterFree`.
        for (var k = freeTestStart; k < testInsns.Count - 1; k++)
        {
            testInsns[k].OpCode = OpCode.Nop;
            testInsns[k].SetOperands();
        }
        testInsns[^1].OpCode = OpCode.Jump;
        testInsns[^1].SetOperands(afterFree);
        testBlock.Successors.Remove(freeBlock);
        freeBlock.Predecessors.Remove(testBlock);
        freeBlock.Successors.Remove(afterFree);
        afterFree.Predecessors.Remove(freeBlock);
        if (!testBlock.Successors.Contains(afterFree)) testBlock.Successors.Add(afterFree);
        if (!afterFree.Predecessors.Contains(testBlock)) afterFree.Predecessors.Add(testBlock);
        testBlock.CalculateBlockType();

        // 4. Elide the lazy-resolution diamond (`checkBlock` -> `callBlock`), disconnecting `slowBlock`/`storeBlock`.
        if (!directMemoryCheck)
        {
            if (loadBlock == checkBlock)
            {
                checkBlock.Instructions[loadIdx].OpCode = OpCode.Nop;
                checkBlock.Instructions[loadIdx].SetOperands();
            }
            else
            {
                hoistedLoads.Add((loadBlock, loadIdx, ptrReg));
            }
        }
        for (var i = testStartIdx; i < checkBlock.Instructions.Count - 1; i++)
        {
            checkBlock.Instructions[i].OpCode = OpCode.Nop;
            checkBlock.Instructions[i].SetOperands();
        }
        var term = checkBlock.Instructions[^1];
        term.OpCode = OpCode.Jump;
        term.SetOperands(callBlock);

        checkBlock.Successors.Remove(slowBlock);
        slowBlock.Predecessors.Remove(checkBlock);
        if (!checkBlock.Successors.Contains(callBlock)) checkBlock.Successors.Add(callBlock);
        if (!callBlock.Predecessors.Contains(checkBlock)) callBlock.Predecessors.Add(checkBlock);
        checkBlock.CalculateBlockType();

        storeBlock.Successors.Remove(callBlock);
        callBlock.Predecessors.Remove(storeBlock);
        return true;
    }

    private static bool TryMatchNullTest(Block block, int minIdx, Register testedReg, Register condReg, bool expectZeroTaken, out int testStart)
    {
        testStart = -1;
        var insns = block.Instructions;
        var negated = false;
        var cur = condReg;
        var idx = insns.Count - 2;
        while (idx >= minIdx)
        {
            if (insns[idx].OpCode == OpCode.Nop) { idx--; continue; }
            if (insns[idx] is { OpCode: OpCode.Not, Operands: [Register nd, Register ns] } && nd.Number == cur.Number)
            {
                negated = !negated;
                cur = ns;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.CheckEqual, Operands: [Register eqd, Register eqs, Immediate { Value: 0 }] } && eqd.Number == cur.Number)
            {
                negated = !negated;
                cur = eqs;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.CheckNotEqual, Operands: [Register ned, Register nes, Immediate { Value: 0 }] } && ned.Number == cur.Number)
            {
                cur = nes;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.Move, Operands: [Register md, Register ms] } && md.Number == cur.Number)
            {
                cur = ms;
                idx--;
                continue;
            }
            break;
        }
        var matched = false;
        for (var k = idx; k >= minIdx; k--)
        {
            var ins = insns[k];
            if (ins is { OpCode: OpCode.IntegerTestFlag, Operands: [Register fd, Register l, Register r, Immediate { Value: 64 }, Immediate fk] }
                && l.Number == testedReg.Number && r.Number == testedReg.Number)
            {
                if (fd.Number == cur.Number && fk.Value == (int)IntegerFlag.Zero)
                    matched = true;
                testStart = k;
                continue;
            }
            break;
        }
        return matched && (!negated == expectZeroTaken);
    }

    private static bool TryMatchMarshalFreeBlock(Block freeBlock, Register ptrReg, long freeIatVa)
    {
        var rcxNum = new Register(null, "rcx").Number;
        var rcxHoldsPtr = ptrReg.Number == rcxNum;
        var sawFreeCall = false;
        foreach (var ins in freeBlock.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Jump) continue;
            if (!sawFreeCall && ins is { OpCode: OpCode.Move, Operands: [Register dst, Register src] }
                && dst.Number == rcxNum && src.Number == ptrReg.Number)
            {
                rcxHoldsPtr = true;
                continue;
            }
            if (!sawFreeCall && rcxHoldsPtr
                && ins is { OpCode: OpCode.IndirectCall, Operands: [MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } m, ..] }
                && m.Addend == freeIatVa)
            {
                sawFreeCall = true;
                continue;
            }
            if (sawFreeCall && ins.OpCode == OpCode.UnknownValue) continue;
            return false;
        }
        return sawFreeCall;
    }

    private static bool IsRegisterDeadAtBlockStart(Block startBlock, Register reg)
    {
        var visited = new HashSet<Block>();
        var queue = new Queue<Block>();
        if (visited.Add(startBlock)) queue.Enqueue(startBlock);
        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            var killed = false;
            foreach (var ins in cur.Instructions)
            {
                if (ins.OpCode == OpCode.Nop) continue;
                for (var oi = 0; oi < ins.Operands.Count; oi++)
                {
                    if (oi == 1 && ins is { OpCode: OpCode.IntegerInsert, Operands: [_, _, _, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                        continue;
                    var op = ins.Operands[oi];
                    if (ReferenceEquals(op, ins.Destination) && op is Register) continue;
                    if (op is Register r && r.Number == reg.Number) return false;
                    if (op is MemoryOperand m && ((m.Base is Register mb && mb.Number == reg.Number) || (m.Index is Register mi && mi.Number == reg.Number)))
                        return false;
                }
                if (ins.Destination is Register dr && dr.Number == reg.Number) { killed = true; break; }
                if (ins.OpCode == OpCode.Return) { killed = true; break; }
            }
            if (!killed)
            {
                foreach (var succ in cur.Successors)
                    if (visited.Add(succ)) queue.Enqueue(succ);
            }
        }
        return true;
    }

    private static readonly HashSet<int> Win64VolatileRegisterNumbers =
    [
        new Register(null, "rax").Number,
        new Register(null, "rcx").Number,
        new Register(null, "rdx").Number,
        new Register(null, "r8").Number,
        new Register(null, "r9").Number,
        new Register(null, "r10").Number,
        new Register(null, "r11").Number,
    ];

    private static long EvalIntegerExtract(long value, long width, long shift, long signExtend)
    {
        var raw = unchecked((ulong)value) >> (int)shift;
        var mask = width >= 64 ? ulong.MaxValue : ((1UL << (int)width) - 1UL);
        var masked = raw & mask;
        if (signExtend != 0 && width > 0 && width < 64)
        {
            var signBit = 1UL << ((int)width - 1);
            if ((masked & signBit) != 0)
                masked |= ~mask;
        }
        return unchecked((long)masked);
    }

    private static Dictionary<Block, Dictionary<int, long>> ComputeBlockEntryConstants(ISILControlFlowGraph graph)
    {
        var inMap = new Dictionary<Block, Dictionary<int, long>>();
        var outMap = new Dictionary<Block, Dictionary<int, long>>();
        var worklist = new Queue<Block>();
        var inQueue = new HashSet<Block>();

        foreach (var b in graph.Blocks)
        {
            if (b.Predecessors.Count == 0)
            {
                inMap[b] = new Dictionary<int, long>();
                if (inQueue.Add(b)) worklist.Enqueue(b);
            }
        }

        while (worklist.Count > 0)
        {
            var blk = worklist.Dequeue();
            inQueue.Remove(blk);

            Dictionary<int, long> curIn;
            if (blk.Predecessors.Count == 0)
            {
                curIn = new Dictionary<int, long>();
            }
            else
            {
                Dictionary<int, long>? merged = null;
                foreach (var pred in blk.Predecessors)
                {
                    if (!outMap.TryGetValue(pred, out var predOut))
                        continue;
                    if (merged == null)
                    {
                        merged = new Dictionary<int, long>(predOut);
                    }
                    else
                    {
                        var toRemove = new List<int>();
                        foreach (var kv in merged)
                            if (!predOut.TryGetValue(kv.Key, out var pv) || pv != kv.Value)
                                toRemove.Add(kv.Key);
                        foreach (var k in toRemove)
                            merged.Remove(k);
                    }
                }
                curIn = merged ?? new Dictionary<int, long>();
            }
            inMap[blk] = curIn;

            var state = new Dictionary<int, long>(curIn);
            foreach (var ins in blk.Instructions)
            {
                if (ins.OpCode == OpCode.Nop) continue;
                if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump)
                {
                    foreach (var vol in Win64VolatileRegisterNumbers)
                        state.Remove(vol);
                    if (ins.Destination is Register callDst)
                        state.Remove(callDst.Number);
                    continue;
                }
                if (ins is { OpCode: OpCode.Move, Operands: [Register dst, Immediate imm] })
                {
                    state[dst.Number] = imm.Value;
                }
                else if (ins is { OpCode: OpCode.Move, Operands: [Register dstR, Register srcR] })
                {
                    if (state.TryGetValue(srcR.Number, out var v)) state[dstR.Number] = v;
                    else state.Remove(dstR.Number);
                }
                else if (ins is { OpCode: OpCode.IntegerInsert, Operands: [Register iDst, _, Immediate iVal, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                {
                    state[iDst.Number] = iVal.Value;
                }
                else if (ins is { OpCode: OpCode.IntegerInsert, Operands: [Register iDstR, _, Register iSrcR, Immediate { Value: var iW and (32 or 64) }, Immediate { Value: 0 }] })
                {
                    if (state.TryGetValue(iSrcR.Number, out var v))
                        state[iDstR.Number] = iW == 32 ? unchecked((uint)v) : v;
                    else
                        state.Remove(iDstR.Number);
                }
                else if (ins is { OpCode: OpCode.IntegerExtract, Operands: [Register eDst, Register eSrc, Immediate eW, Immediate eSh, Immediate eSext] })
                {
                    if (state.TryGetValue(eSrc.Number, out var v))
                        state[eDst.Number] = EvalIntegerExtract(v, eW.Value, eSh.Value, eSext.Value);
                    else
                        state.Remove(eDst.Number);
                }
                else if (ins.Destination is Register written)
                {
                    state.Remove(written.Number);
                }
            }

            if (!outMap.TryGetValue(blk, out var prevOut) || !DictEquals(prevOut, state))
            {
                outMap[blk] = state;
                foreach (var succ in blk.Successors)
                    if (inQueue.Add(succ)) worklist.Enqueue(succ);
            }
        }

        return inMap;
    }

    private static bool DictEquals(Dictionary<int, long> a, Dictionary<int, long> b)
    {
        if (a.Count != b.Count) return false;
        foreach (var kv in a)
            if (!b.TryGetValue(kv.Key, out var bv) || bv != kv.Value)
                return false;
        return true;
    }

    // Proves whether entering `targetBlock` from `checkBlock` implies `zeroReg == 0` (from `test reg, reg` or `cmp reg, 0`).
    private static bool TryFindZeroRegisterOnEdge(ISILControlFlowGraph graph, Block checkBlock, Block targetBlock, out Register zeroReg)
    {
        zeroReg = default;
        var insns = checkBlock.Instructions;
        if (insns.Count < 2 || insns[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [var takenOp, Register condReg] })
            return false;
        var taken = takenOp switch
        {
            Block b => b,
            Instruction ti => graph.FindBlockByInstruction(ti),
            _ => null,
        };
        if (taken == null || !checkBlock.Successors.Contains(targetBlock))
            return false;
        var expectZeroTaken = taken == targetBlock;

        var negated = false;
        var cur = condReg;
        var idx = insns.Count - 2;
        while (idx >= 0)
        {
            if (insns[idx].OpCode == OpCode.Nop) { idx--; continue; }
            if (insns[idx] is { OpCode: OpCode.Not, Operands: [Register nd, Register ns] } && nd.Number == cur.Number)
            {
                negated = !negated;
                cur = ns;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.CheckEqual, Operands: [Register eqd, Register eqs, Immediate { Value: 0 }] } && eqd.Number == cur.Number)
            {
                negated = !negated;
                cur = eqs;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.CheckNotEqual, Operands: [Register ned, Register nes, Immediate { Value: 0 }] } && ned.Number == cur.Number)
            {
                cur = nes;
                idx--;
                continue;
            }
            if (insns[idx] is { OpCode: OpCode.Move, Operands: [Register md, Register ms] } && md.Number == cur.Number)
            {
                cur = ms;
                idx--;
                continue;
            }
            break;
        }

        if (!negated != expectZeroTaken)
            return false;

        for (var k = idx; k >= 0; k--)
        {
            var ins = insns[k];
            if (ins is { OpCode: OpCode.IntegerTestFlag, Operands: [Register fd, Register l, Register r, Immediate { Value: 64 }, Immediate fk] }
                && l.Number == r.Number)
            {
                if (fd.Number == cur.Number && fk.Value == (int)IntegerFlag.Zero)
                {
                    zeroReg = l;
                    return true;
                }
                continue;
            }
            if (ins is { OpCode: OpCode.IntegerCompareFlag, Operands: [Register cfd, Register lhs, Immediate { Value: 0 }, Immediate { Value: 64 }, Immediate cfk] })
            {
                if (cfd.Number == cur.Number && cfk.Value == (int)IntegerFlag.Zero)
                {
                    zeroReg = lhs;
                    return true;
                }
                continue;
            }
            break;
        }
        return false;
    }

    private readonly record struct ParsedPInvokeArgs(
        string ModuleName, string EntryPoint, int CallConv, int CharSet, int ParamSize, bool IsNoMangle);

    private static bool TryMatchSlowAndStore(
        PE pe,
        Block slowBlock,
        ulong resolvePInvokeVa,
        Dictionary<int, long> initialRegImm,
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
        var regImm = new Dictionary<int, long>(initialRegImm);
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
            else if (ins is { OpCode: OpCode.IntegerExtract, Operands: [Register eDst, Register eSrc, Immediate eW, Immediate eSh, Immediate eSext] })
            {
                if (regImm.TryGetValue(eSrc.Number, out var ev))
                    regImm[eDst.Number] = EvalIntegerExtract(ev, eW.Value, eSh.Value, eSext.Value);
                else
                    regImm.Remove(eDst.Number);
                if (eDst.Name == "rcx") argBase = null;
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
        var lastSignificant = insns.Count - 1;
        while (lastSignificant > callIdx && insns[lastSignificant].OpCode is OpCode.Nop or OpCode.UnknownValue)
            lastSignificant--;
        if (callIdx == lastSignificant)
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
            if (ins.OpCode is OpCode.Nop or OpCode.Jump or OpCode.UnknownValue) continue;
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

        // Step 1: Discover and structurally verify il2cpp_codegen_resolve_pinvoke, il2cpp_codegen_marshal_string,
        // and il2cpp_codegen_marshal_free (CoTaskMemFree IAT slot) from PinvokeImpl wrappers.
        var candidateTargets = new HashSet<ulong>();
        var parsedWrappers = new List<(MethodAnalysisContext Method, ulong ResolveTarget, ulong CacheAddr, ParsedPInvokeArgs Args, List<ulong> OtherDirectCalls, List<ulong> OtherIndirectMemCalls)>();

        foreach (var m in pinvokes)
        {
            if (TryParseWrapperNativeBody(pe, m.UnderlyingPointer, out var target, out var cacheAddr, out var parsedArgs, out var otherDirect, out var otherIndirectMem))
            {
                candidateTargets.Add(target);
                parsedWrappers.Add((m, target, cacheAddr, parsedArgs, otherDirect, otherIndirectMem));
            }
        }

        var verified = candidateTargets.Where(va => VerifyResolvePInvokeHelper(pe, va)).ToList();
        if (verified.Count != 1)
            return result;
        result.ResolvePInvokeVa = verified[0];

        // Discover unique `il2cpp_codegen_marshal_string` & `CoTaskMemFree` IAT slot from ANSI/UTF8 string P/Invoke wrappers.
        var marshalStrCands = new HashSet<ulong>();
        var marshalFreeCands = new HashSet<ulong>();
        foreach (var (m, target, _, parsedArgs, otherDirect, otherIndirectMem) in parsedWrappers)
        {
            if (target != result.ResolvePInvokeVa || parsedArgs.CharSet != 2) continue;
            if (!IsStringMarshaledSignature(m)) continue;
            var matchedMarshal = false;
            foreach (var dc in otherDirect)
                if (VerifyMarshalStringHelper(pe, dc))
                {
                    marshalStrCands.Add(dc);
                    matchedMarshal = true;
                }
            var distinctIndirect = otherIndirectMem.Distinct().ToList();
            if (matchedMarshal && distinctIndirect.Count == 1)
                marshalFreeCands.Add(distinctIndirect[0]);
        }
        if (marshalStrCands.Count == 1 && marshalFreeCands.Count == 1)
        {
            result.MarshalStringVa = marshalStrCands.First();
            result.MarshalFreeIatVa = marshalFreeCands.First();
        }

        // Step 2: Index every PinvokeImpl method whose wrapper calls the verified helper.
        foreach (var (m, target, cacheAddr, parsedArgs, otherDirect, otherIndirectMem) in parsedWrappers)
        {
            if (target != result.ResolvePInvokeVa) continue;
            var blittable = otherDirect.Count == 0 && otherIndirectMem.Count == 0 && IsBlittableSignature(m);
            var strMarshaled = !blittable && result.MarshalStringVa != 0 && result.MarshalFreeIatVa != 0
                && parsedArgs.CharSet == 2
                && IsStringMarshaledSignature(m)
                && otherDirect.All(va => va == result.MarshalStringVa)
                && otherDirect.Count > 0
                && otherIndirectMem.All(va => va == result.MarshalFreeIatVa);
            var desc = new PInvokeDescriptor(cacheAddr, parsedArgs.ModuleName, parsedArgs.EntryPoint,
                parsedArgs.CallConv, parsedArgs.CharSet, parsedArgs.ParamSize, parsedArgs.IsNoMangle, m, blittable, strMarshaled);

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
        out ulong resolveTarget, out ulong cacheAddr, out ParsedPInvokeArgs args,
        out List<ulong> otherDirectCalls, out List<ulong> otherIndirectMemCalls)
    {
        resolveTarget = 0;
        cacheAddr = 0;
        args = default;
        otherDirectCalls = [];
        otherIndirectMemCalls = [];

        if (!pe.TryReadReadOnlyExecutableBytes(entryVa, 400, out var bytes) || bytes.Length < 16)
            return false;

        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = entryVa;
        var insns = new List<NativeInstruction>(120);
        var maxTarget = entryVa;
        while (insns.Count < 120 && decoder.IP < entryVa + (ulong)bytes.Length)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid || ins.Mnemonic is Mnemonic.Int3 or Mnemonic.Ud2) break;
            insns.Add(ins);
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && ins.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                && ins.NearBranchTarget >= entryVa && ins.NearBranchTarget < entryVa + (ulong)bytes.Length
                && ins.NearBranchTarget > maxTarget)
                maxTarget = ins.NearBranchTarget;
            if (ins.FlowControl == FlowControl.Return && ins.NextIP > maxTarget)
                break;
            if (ins.FlowControl is FlowControl.UnconditionalBranch or FlowControl.IndirectBranch
                && !(ins.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                    && ins.NearBranchTarget >= entryVa && ins.NearBranchTarget < entryVa + (ulong)bytes.Length)
                && ins.NextIP > maxTarget)
                break;
        }

        var directCallIdx = -1;
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (ins.FlowControl == FlowControl.Call && ins.Op0Kind == OpKind.NearBranch64)
            {
                // Look for `mov [rip+cache], rax` immediately after the call (within 4 insns).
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
                    otherDirectCalls.Add(ins.NearBranchTarget);
                }
            }
            else if (ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch
                && ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand)
            {
                otherIndirectMemCalls.Add(ins.IPRelativeMemoryAddress);
            }
        }
        if (directCallIdx < 0 || cacheAddr == 0) return false;
        var resolvedCache = cacheAddr;
        otherIndirectMemCalls.RemoveAll(va => va == resolvedCache);

        // Parse PInvokeArguments stores preceding directCallIdx, normalizing RSP/R11/RBP frame offsets relative to entry RSP.
        int? baseDisp = null;
        var regImm = new Dictionary<NativeRegister, long>();
        var regFrameOff = new Dictionary<NativeRegister, int> { [NativeRegister.RSP] = 0 };
        var stackVals = new Dictionary<int, long>();
        for (var i = 0; i < directCallIdx; i++)
        {
            var ins = insns[i];
            if (ins.Mnemonic == Mnemonic.Push)
            {
                if (regFrameOff.TryGetValue(NativeRegister.RSP, out var rspOff))
                    regFrameOff[NativeRegister.RSP] = rspOff - 8;
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Pop)
            {
                if (regFrameOff.TryGetValue(NativeRegister.RSP, out var rspOff))
                    regFrameOff[NativeRegister.RSP] = rspOff + 8;
                if (ins.Op0Kind == OpKind.Register)
                {
                    var dst = ins.Op0Register.GetFullRegister();
                    regImm.Remove(dst);
                    if (dst != NativeRegister.RSP) regFrameOff.Remove(dst);
                }
                continue;
            }
            if (ins.Mnemonic is Mnemonic.Sub or Mnemonic.Add && ins.Op0Kind == OpKind.Register && ins.Op1Kind.IsImmediate())
            {
                var dst = ins.Op0Register.GetFullRegister();
                if (regFrameOff.TryGetValue(dst, out var off))
                {
                    var delta = checked((int)ins.GetImmediate(1));
                    regFrameOff[dst] = ins.Mnemonic == Mnemonic.Sub ? off - delta : off + delta;
                }
                regImm.Remove(dst);
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register)
            {
                var dst = ins.Op0Register.GetFullRegister();
                if (ins.IsIPRelativeMemoryOperand)
                {
                    regImm[dst] = unchecked((long)ins.IPRelativeMemoryAddress);
                    regFrameOff.Remove(dst);
                }
                else if (ins.MemoryIndex == NativeRegister.None
                    && regFrameOff.TryGetValue(ins.MemoryBase.GetFullRegister(), out var baseOff))
                {
                    var effectiveOff = baseOff + unchecked((int)ins.MemoryDisplacement64);
                    regFrameOff[dst] = effectiveOff;
                    regImm.Remove(dst);
                    if (dst == NativeRegister.RCX)
                        baseDisp = effectiveOff;
                }
                else
                {
                    regImm.Remove(dst);
                    regFrameOff.Remove(dst);
                }
            }
            else if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register)
            {
                var dst = ins.Op0Register.GetFullRegister();
                regImm[dst] = 0;
                regFrameOff.Remove(dst);
            }
            else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register)
            {
                var dst = ins.Op0Register.GetFullRegister();
                if (ins.Op1Kind.IsImmediate())
                {
                    regImm[dst] = unchecked((long)ins.GetImmediate(1));
                    regFrameOff.Remove(dst);
                }
                else if (ins.Op1Kind == OpKind.Register)
                {
                    var src = ins.Op1Register.GetFullRegister();
                    if (regImm.TryGetValue(src, out var rv)) regImm[dst] = rv;
                    else regImm.Remove(dst);
                    if (regFrameOff.TryGetValue(src, out var fo)) regFrameOff[dst] = fo;
                    else regFrameOff.Remove(dst);
                }
                else
                {
                    regImm.Remove(dst);
                    regFrameOff.Remove(dst);
                }
            }
            else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory
                && ins.MemoryIndex == NativeRegister.None
                && regFrameOff.TryGetValue(ins.MemoryBase.GetFullRegister(), out var memBaseOff))
            {
                var disp = memBaseOff + unchecked((int)ins.MemoryDisplacement64);
                long? val = null;
                if (ins.Op1Kind.IsImmediate())
                    val = unchecked((long)ins.GetImmediate(1));
                else if (ins.Op1Kind == OpKind.Register && regImm.TryGetValue(ins.Op1Register.GetFullRegister(), out var rv))
                    val = rv;
                if (val != null) stackVals[disp] = val.Value;
                else stackVals.Remove(disp);
            }
        }
        if (baseDisp == null) return false;
        var b = baseDisp.Value;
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

    // Structurally verifies `il2cpp_codegen_marshal_string(String_t* s)`:
    // checks null test on `rcx`, `lea reg, [rcx+14h]` (Il2CppString.chars), UTF-16 null scan (`cmp word ptr [r], 0`),
    // and an IAT indirect call (`CoTaskMemAlloc`).
    private static bool VerifyMarshalStringHelper(PE pe, ulong helperVa)
    {
        if (!pe.TryReadReadOnlyExecutableBytes(helperVa, 256, out var bytes) || bytes.Length < 24)
            return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = helperVa;
        var sawNullTest = false;
        var sawCharsOffset = false;
        var sawAllocIat = false;
        for (var i = 0; i < 64 && decoder.IP < helperVa + (ulong)bytes.Length; i++)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid) break;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == NativeRegister.RCX && ins.Op1Register == NativeRegister.RCX)
                sawNullTest = true;
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == NativeRegister.RCX && ins.MemoryIndex == NativeRegister.None
                && ins.MemoryDisplacement64 == 0x14)
                sawCharsOffset = true;
            if (ins.FlowControl == FlowControl.IndirectCall && ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand)
                sawAllocIat = true;
        }
        return sawNullTest && sawCharsOffset && sawAllocIat;
    }

    private static bool IsStringMarshaledSignature(MethodAnalysisContext m)
    {
        if (!m.IsStatic) return false;
        if (!m.IsVoid && !IsBlittableType(m.ReturnType, allowBool: false))
            return false;
        var strCount = 0;
        foreach (var p in m.Parameters)
        {
            if (p.ParameterType.FullName == "System.String")
                strCount++;
            else if (!IsBlittableType(p.ParameterType, allowBool: false))
                return false;
        }
        return strCount == 1;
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
