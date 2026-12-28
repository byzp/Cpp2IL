using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// Recovers canonical IL2CPP inlined Unity internal-call dispatch diamonds:
//   checkBlock:  reg = [cacheAddr]; if (reg != 0) goto callBlock; else goto slowBlock;
//   slowBlock:   rax = InternalCalls_Resolve(nameVa); if (rax == 0) goto throwBlock; else goto storeBlock;
//   throwBlock:  throw new MissingMethodException(nameVa);
//   storeBlock:  [cacheAddr] = rax; [reg = rax]; goto callBlock;
//   callBlock:   ... IndirectCall/IndirectJump reg, args...
// Rewrites ONLY complete, proven guarded diamonds whose target resolves to a unique
// [MethodImpl(InternalCall)] method and whose cached pointer has no escaping uses.
// Standalone InternalCalls_Resolve lookups / caches remain untouched.
internal static class NativeInternalCallRecovery
{
    private const int MaxIcallNameLength = 1024;

    internal static void Run(MethodAnalysisContext method, Action<Instruction, Instruction> copyStackState)
    {
        if (method.AppContext.Binary is not PE { is32Bit: false }
            || method.AppContext.InstructionSet is not X86InstructionSet)
            return;

        var graph = method.ControlFlowGraph;
        if (graph == null) return;

        var keys = method.AppContext.GetOrCreateKeyFunctionAddresses();
        if (keys.InternalCalls_Resolve == 0) return;

        var convention = method.AppContext.InstructionSet.CallingConventionResolver;
        if (convention == null) return;

        var anyChanged = false;
        // First rewrite calls to outlined internal-call thunks (e.g. `sub rsp, 28h; mov rax,[cache]; ...; jmp rax`)
        // pre-SSA so float/double return registers (`xmm0`) and `ByRef` stack arguments bind cleanly.
        foreach (var block in graph.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var ins = block.Instructions[i];
                if (ins.OpCode != OpCode.Call || ins.IsVirtualCall || ins.HasNativeReturnBuffer || ins.IsNonReturning
                    || ins.Operands.Count == 0 || ins.Operands[0] is not Immediate { UnsignedValue: var va } || va == 0
                    || method.AppContext.MethodsByAddress.TryGetValue(va, out var existing) && existing.Count == 1)
                    continue;
                var target = NativeOutlinedHelperRecovery.GetOutlinedInternalCall(method.AppContext, va);
                if (target == null || ReferenceEquals(target, method) || target.IsAbstract)
                    continue;

                var managedArgs = convention.ResolveForManaged(target);
                if (managedArgs.Length == 0) continue;
                var icallArgs = managedArgs.Take(managedArgs.Length - 1).ToArray();
                ins.NativeArgumentRegisters = null;
                ins.NativeStackArgumentOffsets = null;
                if (target.IsVoid)
                {
                    ins.OpCode = OpCode.CallVoid;
                    var ops = new List<IOperand>(1 + icallArgs.Length) { target };
                    ops.AddRange(icallArgs);
                    ins.SetOperands(ops);
                }
                else
                {
                    var ops = new List<IOperand>(2 + icallArgs.Length) { target, convention.ReturnRegister(target) };
                    ops.AddRange(icallArgs);
                    ins.SetOperands(ops);
                }
                convention.AddNativeReturnBuffer(ins, target);
                anyChanged = true;
            }
        }

        var hoistedLoads = new List<(Block LoadBlock, int LoadIdx, Register PtrReg)>();
        while (true)
        {
            var matched = false;
            foreach (var slowBlock in graph.Blocks.ToArray())
            {
                if (!graph.Blocks.Contains(slowBlock)) continue;
                if (TryRecoverDiamond(method, graph, keys, convention, slowBlock, copyStackState, hoistedLoads))
                {
                    matched = true;
                    anyChanged = true;
                }
            }
            if (!matched) break;
        }

        // After all diamonds are recovered, nop any CSE-hoisted cache loads whose destination register
        // is now completely dead along every outgoing path.
        foreach (var (loadBlock, loadIdx, ptrReg) in hoistedLoads)
        {
            if (loadIdx >= 0 && loadIdx < loadBlock.Instructions.Count
                && loadBlock.Instructions[loadIdx].OpCode != OpCode.Nop
                && IsRegisterDeadAfterCall(loadBlock, loadIdx, ptrReg, null))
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
        ISILControlFlowGraph graph,
        BaseKeyFunctionAddresses keys,
        Utils.BaseCallingConventionResolver convention,
        Block slowBlock,
        Action<Instruction, Instruction> copyStackState,
        List<(Block LoadBlock, int LoadIdx, Register PtrReg)> hoistedLoads)
    {
        // slowBlock must have exactly 1 predecessor (checkBlock).
        // Note: ISILControlFlowGraph splits a new block after every Call, so the post-call null test
        // may either be in slowBlock itself OR in its sole single-predecessor successor slowTestBlock.
        if (slowBlock.Predecessors.Count != 1)
            return false;

        var checkBlock = slowBlock.Predecessors[0];
        if (checkBlock.Successors.Count != 2)
            return false;

        // 1. Verify slowBlock (+ optional split slowTestBlock): sets rcx = nameVa, calls InternalCalls_Resolve into rax, tests rax == 0 -> throwBlock / storeBlock.
        if (!TryMatchSlowBlock(method, graph, keys, slowBlock, out var nameVa, out var resolvedMethod, out var storeBlock, out var throwBlock, out var slowPtrReg))
            return false;

        // 2. Verify throwBlock: constructs MissingMethodException(nameVa) and raises it with no other side effects.
        if (!IsCanonicalMissingMethodThrowBlock(method, graph, keys, throwBlock, nameVa))
            return false;

        // 3. Step through any pure Nop/Jump-only bridge blocks from storeBlock's entry to the actual cache store block.
        var bridgeBlocks = new HashSet<Block>();
        while (storeBlock.Predecessors.Count == 1 && storeBlock.Successors.Count == 1
            && IsPureJumpBridge(storeBlock) && bridgeBlocks.Add(storeBlock))
        {
            storeBlock = storeBlock.Successors[0];
        }

        // Verify storeBlock: stores rax to [cacheAddr], optionally copies rax -> ptrReg, jumps/falls through to callBlock.
        if (!TryMatchStoreBlock(storeBlock, out var cacheAddr, out var storePtrReg, out var callBlock, allowSharedStore: true, initialPtrReg: slowPtrReg))
            return false;

        // 4. Verify checkBlock: loads ptrReg = [cacheAddr] (in checkBlock or hoisted into a dominating block), tests ptrReg == 0 -> slowBlock / callBlock.
        if (!TryMatchCheckBlock(graph, checkBlock, slowBlock, callBlock, cacheAddr, storePtrReg,
                out var ptrReg, out var loadBlock, out var loadIdx, out var testStartIdx))
            return false;

        // 5. Verify callBlock: either a single 2-pred diamond OR a closed multi-arm tail-merged fan-in
        //    where EVERY predecessor of callBlock is either a checkBlock or a storeBlock for the EXACT SAME
        //    (cacheAddr, ptrReg, resolvedMethod).
        var matchedChecks = new List<(Block Check, Block Slow, Block LoadBlock, int LoadIdx, int TestStartIdx)>
        {
            (checkBlock, slowBlock, loadBlock, loadIdx, testStartIdx)
        };
        var matchedStores = new List<Block> { storeBlock };

        if (callBlock.Predecessors.Count == 2
            && callBlock.Predecessors.Contains(checkBlock)
            && callBlock.Predecessors.Contains(storeBlock)
            && storeBlock.Predecessors.Count == 1)
        {
            // Fast canonical 1-arm diamond.
        }
        else if (TryVerifyClosedFanIn(method, graph, keys, callBlock, cacheAddr, ptrReg, resolvedMethod,
                     out matchedChecks, out matchedStores))
        {
            // Single-target multi-arm closed fan-in.
        }
        else
        {
            return TryRecoverMultiTargetFanIn(method, graph, keys, convention, callBlock, ptrReg, copyStackState, hoistedLoads);
        }

        if (!TryFindIndirectDispatch(callBlock, ptrReg, out var callIdx, out var dispatchIns, out var isTailCall))
            return false;

        // 6. Verify tail-call compatibility and non-escaping ptrReg liveness.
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
                if (resolvedMethod.IsVoid || !CompatibleTailReturn(method, resolvedMethod))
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
            // Ensure ptrReg is NOT read after the IndirectCall before being overwritten.
            if (!IsRegisterDeadAfterCall(callBlock, callIdx, ptrReg, retReg))
                return false;
        }

        // 7. Build exact Win64 C++ internal-call arguments (no trailing MethodInfo* slot).
        var managedArgs = isTailCall
            ? convention.ResolveForManagedAtEntry(resolvedMethod)
            : convention.ResolveForManaged(resolvedMethod);
        if (managedArgs.Length == 0)
            return false;
        var icallArgs = managedArgs.Take(managedArgs.Length - 1).ToArray();

        // 8. Rewrite IndirectCall / IndirectJump in place.
        dispatchIns.NativeArgumentRegisters = null;
        dispatchIns.NativeStackArgumentOffsets = null;
        if (resolvedMethod.IsVoid)
        {
            dispatchIns.OpCode = OpCode.CallVoid;
            var ops = new List<IOperand>(1 + icallArgs.Length) { resolvedMethod };
            ops.AddRange(icallArgs);
            dispatchIns.SetOperands(ops);
        }
        else
        {
            dispatchIns.OpCode = OpCode.Call;
            var ops = new List<IOperand>(2 + icallArgs.Length) { resolvedMethod, retReg!.Value };
            ops.AddRange(icallArgs);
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
            // Append Return immediately after the converted tail call.
            Instruction retIns;
            if (method.IsVoid)
            {
                retIns = new Instruction(dispatchIns.Index, OpCode.Return);
            }
            else if (method.AppContext.Binary.PointerSizeBytes == 8
                && (IntegerSignature.WidthOf(method.ReturnType) ?? NativeScalarValueLayout.RegisterWidth(method.ReturnType)) is { } returnWidth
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

        // 9. Remove cache load + null-test + branch in every matched checkBlock, rewiring directly to callBlock.
        foreach (var (chk, slw, lBlk, lIdx, tIdx) in matchedChecks)
        {
            if (lBlk == chk)
            {
                chk.Instructions[lIdx].OpCode = OpCode.Nop;
                chk.Instructions[lIdx].SetOperands();
            }
            else
            {
                hoistedLoads.Add((lBlk, lIdx, ptrReg));
            }
            for (var i = tIdx; i < chk.Instructions.Count - 1; i++)
            {
                chk.Instructions[i].OpCode = OpCode.Nop;
                chk.Instructions[i].SetOperands();
            }

            var terminator = chk.Instructions[^1];
            terminator.OpCode = OpCode.Jump;
            terminator.SetOperands(callBlock);

            chk.Successors.Remove(slw);
            slw.Predecessors.Remove(chk);
            if (!chk.Successors.Contains(callBlock))
                chk.Successors.Add(callBlock);
            if (!callBlock.Predecessors.Contains(chk))
                callBlock.Predecessors.Add(chk);
            chk.CalculateBlockType();
        }

        // Detach all matched storeBlocks from callBlock so the merged slow-path subgraph becomes unreachable.
        foreach (var st in matchedStores)
        {
            st.Successors.Remove(callBlock);
            callBlock.Predecessors.Remove(st);
        }

        return true;
    }

    private static bool TryMatchSlowBlock(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        BaseKeyFunctionAddresses keys,
        Block slowBlock,
        out ulong nameVa,
        out MethodAnalysisContext resolvedMethod,
        out Block storeBlock,
        out Block throwBlock,
        out Register? slowPtrReg)
    {
        nameVa = 0;
        resolvedMethod = null!;
        storeBlock = null!;
        throwBlock = null!;
        slowPtrReg = null;

        var insns = slowBlock.Instructions;
        if (insns.Count == 0) return false;

        // Find the InternalCalls_Resolve call.
        var callIdx = -1;
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (ins.OpCode == OpCode.Call && ins.Operands.Count >= 3
                && (ins.Operands[0] is Immediate target && target.UnsignedValue == keys.InternalCalls_Resolve
                    || ins.Operands[0] is StringLiteral { Value: nameof(BaseKeyFunctionAddresses.InternalCalls_Resolve) })
                && ins.Operands[1] is Register { Name: "rax" })
            {
                if (callIdx >= 0) return false; // multiple resolve calls in one block
                callIdx = i;
            }
        }
        if (callIdx < 0) return false;

        // Every instruction before callIdx must be pure register/constant setup (no calls, no memory stores, no branches).
        ulong? foundNameVa = null;
        if (insns[callIdx].Operands[2] is Immediate directVa)
            foundNameVa = directVa.UnsignedValue;

        for (var i = 0; i < callIdx; i++)
        {
            var ins = insns[i];
            if (ins.OpCode == OpCode.Nop) continue;
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                return false;
            if (ins.Destination is MemoryOperand or StackOffset)
                return false;
            if (ins is { OpCode: OpCode.Move, Operands: [Register { Name: "rcx" }, Immediate imm] })
                foundNameVa = imm.UnsignedValue;
            else if (ins.Destination is Register { Name: "rcx" })
                foundNameVa = null;
        }
        if (foundNameVa is null or 0) return false;

        // The null test on rax -> throwBlock / storeBlock is either in slowBlock right after callIdx,
        // OR in slowBlock's sole single-predecessor successor (because ISILControlFlowGraph splits blocks after Call).
        Block testBlock;
        int testMinIdx;
        if (callIdx == insns.Count - 1 && slowBlock.Successors.Count == 1
            && slowBlock.Successors[0].Predecessors.Count == 1
            && slowBlock.Successors[0].Successors.Count == 2)
        {
            testBlock = slowBlock.Successors[0];
            testMinIdx = 0;
        }
        else if (slowBlock.Successors.Count == 2)
        {
            testBlock = slowBlock;
            testMinIdx = callIdx + 1;
        }
        else
        {
            return false;
        }

        var raxReg = new Register(null, "rax");
        Register? copiedPtrReg = null;
        if (!TryMatchZeroBranch(graph, testBlock, raxReg, testMinIdx,
                out throwBlock, out storeBlock, out var testStart))
        {
            // Also allow `mov ptrReg, rax; test ptrReg, ptrReg; je throwBlock`.
            if (testMinIdx < testBlock.Instructions.Count
                && testBlock.Instructions[testMinIdx] is { OpCode: OpCode.Move, Operands: [Register { Name: not "rsp" } earlyDst, Register { Name: "rax" }] }
                && TryMatchZeroBranch(graph, testBlock, earlyDst, testMinIdx + 1, out throwBlock, out storeBlock, out testStart))
            {
                copiedPtrReg = earlyDst;
            }
            else
            {
                return false;
            }
        }
        for (var i = testMinIdx; i < testStart; i++)
        {
            var preIns = testBlock.Instructions[i];
            if (preIns.OpCode == OpCode.Nop) continue;
            if (preIns is { OpCode: OpCode.Move, Operands: [Register { Name: not "rsp" } earlyDst, Register { Name: "rax" }] }
                && earlyDst.Name != "rax")
            {
                copiedPtrReg = earlyDst;
                continue;
            }
            return false;
        }
        slowPtrReg = copiedPtrReg;

        // Read the read-only icall name C-string and resolve it to a unique InternalCall method.
        var name = ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(method.AppContext, foundNameVa.Value, MaxIcallNameLength);
        if (name == null || name.Length == 0) return false;

        var targetMethod = KeyFunctionRecovery.ResolveInternalCallName(method.AppContext, name);
        // Never rewrite an icall's own wrapper body into an infinitely recursive self-call.
        if (targetMethod == null || ReferenceEquals(targetMethod, method) || targetMethod.IsAbstract)
            return false;

        nameVa = foundNameVa.Value;
        resolvedMethod = targetMethod;
        return true;
    }

    private static bool IsCanonicalMissingMethodThrowBlock(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        BaseKeyFunctionAddresses keys,
        Block throwBlock,
        ulong expectedNameVa)
    {
        // ISILControlFlowGraph splits a new block after every Call, so follow the linear
        // fallthrough chain from throwBlock until the proven non-returning raise call.
        var current = throwBlock;
        var visited = new HashSet<Block>();
        var seenFactory = false;
        ulong? rcxVa = null;
        Register? exceptionReg = null;

        for (var step = 0; step < 5 && current != graph.ExitBlock; step++)
        {
            if (!visited.Add(current)) return false;
            if (step > 0 && current.Predecessors.Count != 1) return false;

            foreach (var ins in current.Instructions)
            {
                if (ins.OpCode is OpCode.Nop or OpCode.UnknownValue or OpCode.Interrupt)
                    continue;

                if (!seenFactory)
                {
                    if (ins.Destination is MemoryOperand or StackOffset)
                        return false;
                    if (ins is { OpCode: OpCode.Move, Operands: [Register { Name: "rcx" }, Immediate imm] })
                    {
                        rcxVa = imm.UnsignedValue;
                        continue;
                    }
                    if (ins.OpCode == OpCode.Call && ins.Operands.Count >= 3 && ins.Operands[0] is Immediate factoryAddr
                        && X86ExceptionHelpers.GetMessageFactory(method.AppContext, factoryAddr.UnsignedValue) is
                        {
                            FullTypeName: "System.MissingMethodException",
                            Kind: X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage
                        })
                    {
                        var argVa = ins.Operands[2] is Immediate direct ? direct.UnsignedValue : rcxVa;
                        if (argVa != expectedNameVa)
                            return false;
                        seenFactory = true;
                        exceptionReg = ins.Operands[1] is Register factoryRet ? factoryRet : null;
                        continue;
                    }
                    if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                        return false;
                    continue;
                }

                // After factory, before raise: only pure register setup (moving exception into rcx, zeroing rdx/r8, flags).
                if (ins.Destination is MemoryOperand or StackOffset)
                    return false;
                if (ins is { OpCode: OpCode.Move, Operands: [Register dst, Register src] } && exceptionReg is { } curEx && src.Number == curEx.Number)
                {
                    exceptionReg = dst;
                    continue;
                }
                if (ins.IsCall && ins.Operands.Count >= 2)
                {
                    var isRaise = false;
                    if (ins.Operands[0] is Immediate raiseImm && raiseImm.UnsignedValue != 0)
                    {
                        var va = raiseImm.UnsignedValue;
                        isRaise = va == keys.il2cpp_raise_exception
                            || va == keys.il2cpp_vm_exception_raise
                            || va == keys.il2cpp_codegen_raise_exception
                            || X86ExceptionHelpers.GetStackResetRaiser(method.AppContext, va) != null;
                    }
                    else if (ins.Operands[0] is StringLiteral { Value: var keyName })
                    {
                        isRaise = keyName is nameof(BaseKeyFunctionAddresses.il2cpp_raise_exception)
                            or nameof(BaseKeyFunctionAddresses.il2cpp_vm_exception_raise)
                            or nameof(BaseKeyFunctionAddresses.il2cpp_codegen_raise_exception);
                    }
                    if (!isRaise) return false;
                    var exArgIdx = ins.OpCode == OpCode.CallVoid ? 1 : 2;
                    if (ins.Operands.Count <= exArgIdx || ins.Operands[exArgIdx] is not Register exArg
                        || exceptionReg is not { } exRegVal || exArg.Number != exRegVal.Number)
                        return false;
                    // Proven non-returning MissingMethodException(expectedNameVa) raise with no other side effects.
                    return true;
                }
                if (ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                    return false;
            }

            if (current.Successors.Count != 1) return false;
            current = current.Successors[0];
        }

        return false;
    }

    private static bool IsPureJumpBridge(Block block) =>
        block.Instructions.All(ins => ins.OpCode is OpCode.Nop or OpCode.Jump);

    private static bool TryVerifyClosedFanIn(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        BaseKeyFunctionAddresses keys,
        Block callBlock,
        long cacheAddr,
        Register ptrReg,
        MethodAnalysisContext resolvedMethod,
        out List<(Block Check, Block Slow, Block LoadBlock, int LoadIdx, int TestStartIdx)> checks,
        out List<Block> stores)
    {
        checks = [];
        stores = [];
        var checkMap = new Dictionary<Block, (Block Slow, Block LoadBlock, int LoadIdx, int TestStartIdx)>();
        var storeSet = new HashSet<Block>();

        foreach (var pred in callBlock.Predecessors)
        {
            if (TryMatchStoreBlock(pred, out var stCache, out var stPtr, out var stCall, allowSharedStore: true)
                && stCache == cacheAddr && stPtr.Number == ptrReg.Number && stCall == callBlock)
            {
                storeSet.Add(pred);
                continue;
            }
            if (pred.Successors.Count == 2)
            {
                var otherSucc = pred.Successors.FirstOrDefault(s => s != callBlock);
                if (otherSucc != null
                    && TryMatchCheckBlock(graph, pred, otherSucc, callBlock, cacheAddr, ptrReg, out var chkPtr, out var lBlk, out var lIdx, out var tIdx)
                    && chkPtr.Number == ptrReg.Number)
                {
                    checkMap[pred] = (otherSucc, lBlk, lIdx, tIdx);
                    continue;
                }
            }
            return false;
        }

        if (checkMap.Count == 0 || storeSet.Count == 0) return false;

        // Every checkBlock's slowBlock must resolve to the exact same resolvedMethod, have a valid MissingMethodException throwBlock,
        // and reach one of storeSet (possibly through pure Jump bridges).
        var slowToStoreSource = new HashSet<Block>();
        foreach (var kv in checkMap)
        {
            var chk = kv.Key;
            var (slw, lBlk, lIdx, tIdx) = kv.Value;
            if (slw.Predecessors.Count != 1 || slw.Predecessors[0] != chk) return false;
            if (!TryMatchSlowBlock(method, graph, keys, slw, out var armNameVa, out var armMethod, out var armStore, out var armThrow, out _))
                return false;
            if (!ReferenceEquals(armMethod, resolvedMethod)) return false;
            if (!IsCanonicalMissingMethodThrowBlock(method, graph, keys, armThrow, armNameVa)) return false;

            var lastBeforeStore = slw.Successors.Count == 1 ? slw.Successors[0] : slw;
            var cur = armStore;
            var seenBridge = new HashSet<Block>();
            while (!storeSet.Contains(cur))
            {
                if (!seenBridge.Add(cur) || cur.Predecessors.Count != 1 || cur.Successors.Count != 1 || !IsPureJumpBridge(cur))
                    return false;
                lastBeforeStore = cur;
                cur = cur.Successors[0];
            }
            slowToStoreSource.Add(lastBeforeStore);
            checks.Add((chk, slw, lBlk, lIdx, tIdx));
        }

        // Every predecessor of every storeBlock in storeSet must come exclusively from one of the verified slow arms.
        foreach (var st in storeSet)
        {
            if (st.Predecessors.Count == 0 || st.Predecessors.Any(p => !slowToStoreSource.Contains(p)))
                return false;
            stores.Add(st);
        }

        return true;
    }

    // Recovers a tail-merged indirect call fan-in whose predecessors belong to >=2 distinct verified icall diamonds
    // (e.g. `Camera.get_current` and `Camera.get_main` tail-merged onto a single `call rax`) by splitting per target.
    private static bool TryRecoverMultiTargetFanIn(
        MethodAnalysisContext method,
        ISILControlFlowGraph graph,
        BaseKeyFunctionAddresses keys,
        BaseCallingConventionResolver convention,
        Block callBlock,
        Register ptrReg,
        Action<Instruction, Instruction> copyStackState,
        List<(Block LoadBlock, int LoadIdx, Register PtrReg)> hoistedLoads)
    {
        if (!TryFindIndirectDispatch(callBlock, ptrReg, out var callIdx, out var dispatchIns, out var isTailCall))
            return false;

        // A moved dispatch pointer would leave a cloned assignment reading the removed cache load.
        if (dispatchIns.Operands[0] is not Register dispatchReg || dispatchReg.Number != ptrReg.Number)
            return false;

        // Pre-call instructions inside callBlock (if any) must be pure and safely clonable per arm.
        for (var i = 0; i < callIdx; i++)
        {
            var pre = callBlock.Instructions[i];
            if (pre.OpCode is OpCode.Nop or OpCode.ShiftStack) continue;
            if (pre.Operands.Any(operand => ReferencesRegister(operand, ptrReg))
                || pre.Destination is not Register || pre.NativeValueProducer != null || pre.ImplicitDefinition != null
                || pre.OpCode is not (OpCode.Move or OpCode.IntegerExtract or OpCode.IntegerInsert
                    or OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned))
                return false;
        }

        // Pass 1: classify all storeBlock predecessors of callBlock.
        var storesByBlock = new Dictionary<Block, long>();
        var checkPreds = new List<Block>();
        foreach (var pred in callBlock.Predecessors)
        {
            if (TryMatchStoreBlock(pred, out var stCache, out var stPtr, out var stCall, allowSharedStore: true)
                && stPtr.Number == ptrReg.Number && stCall == callBlock)
            {
                storesByBlock[pred] = stCache;
            }
            else
            {
                checkPreds.Add(pred);
            }
        }
        if (storesByBlock.Count < 2 || checkPreds.Count < 2)
            return false;

        // Pass 2: verify every remaining predecessor is a complete icall checkBlock whose slowBlock resolves
        // to a valid InternalCall method, throws canonically on null, and feeds one of storesByBlock.
        var groups = new Dictionary<(long CacheAddr, MethodAnalysisContext Method), List<(Block Check, Block Slow, Block LoadBlock, int LoadIdx, int TestStartIdx)>>();
        var verifiedStorePreds = new Dictionary<Block, HashSet<Block>>();
        foreach (var chk in checkPreds)
        {
            if (chk.Successors.Count != 2) return false;
            var slw = chk.Successors.FirstOrDefault(s => s != callBlock);
            if (slw == null || slw.Predecessors.Count != 1 || slw.Predecessors[0] != chk) return false;

            if (!TryMatchSlowBlock(method, graph, keys, slw, out var armNameVa, out var armMethod, out var armStore, out var armThrow, out _))
                return false;
            if (!IsCanonicalMissingMethodThrowBlock(method, graph, keys, armThrow, armNameVa))
                return false;

            var lastBeforeStore = slw.Successors.Count == 1 ? slw.Successors[0] : slw;
            var cur = armStore;
            var seenBridge = new HashSet<Block>();
            while (!storesByBlock.ContainsKey(cur))
            {
                if (!seenBridge.Add(cur) || cur.Predecessors.Count != 1 || cur.Successors.Count != 1 || !IsPureJumpBridge(cur))
                    return false;
                lastBeforeStore = cur;
                cur = cur.Successors[0];
            }

            var armCache = storesByBlock[cur];
            if (!TryMatchCheckBlock(graph, chk, slw, callBlock, armCache, ptrReg, out var chkPtr, out var lBlk, out var lIdx, out var tIdx)
                || chkPtr.Number != ptrReg.Number)
                return false;

            if (!verifiedStorePreds.TryGetValue(cur, out var srcSet))
                verifiedStorePreds[cur] = srcSet = [];
            srcSet.Add(lastBeforeStore);

            var gKey = (armCache, armMethod);
            if (!groups.TryGetValue(gKey, out var list))
                groups[gKey] = list = [];
            list.Add((chk, slw, lBlk, lIdx, tIdx));
        }

        if (groups.Count < 2 || groups.Keys.GroupBy(key => key.CacheAddr).Any(group => group.Count() != 1))
            return false;
        var firstTarget = groups.Keys.First().Method;
        if (groups.Keys.Any(key => !NativeMethodInfoDispatchRecovery.SameType(key.Method.ReturnType, firstTarget.ReturnType)
            || convention.ReturnsViaHiddenBuffer(key.Method) != convention.ReturnsViaHiddenBuffer(firstTarget)))
            return false;

        // Pass 3: every storeBlock in storesByBlock must come exclusively from verified slow arms.
        foreach (var st in storesByBlock.Keys)
        {
            if (!verifiedStorePreds.TryGetValue(st, out var allowed) || st.Predecessors.Count == 0
                || st.Predecessors.Any(p => !allowed.Contains(p)))
                return false;
        }

        // Pass 4: verify tail-call / liveness / calling-convention validity for EVERY target group before mutating CFG.
        var groupPlans = new List<(MethodAnalysisContext Method, Register? RetReg, IOperand[] IcallArgs, List<(Block Check, Block Slow, Block LoadBlock, int LoadIdx, int TestStartIdx)> Checks)>();
        foreach (var kv in groups)
        {
            var armMethod = kv.Key.Method;
            Register? retReg = armMethod.IsVoid ? null : convention.ReturnRegister(armMethod);
            if (isTailCall)
            {
                if (method.IsVoid)
                {
                    if (!armMethod.IsVoid && convention.ReturnsViaHiddenBuffer(armMethod))
                        return false;
                }
                else
                {
                    if (armMethod.IsVoid || !CompatibleTailReturn(method, armMethod)) return false;
                    if (retReg!.Value.Name != convention.ReturnRegister(method).Name) return false;
                    if (convention.ReturnsViaHiddenBuffer(armMethod) != convention.ReturnsViaHiddenBuffer(method)) return false;
                }
                if (callBlock.Successors.Count != 1 || callBlock.Successors[0] != graph.ExitBlock)
                    return false;
            }
            else if (!IsRegisterDeadAfterCall(callBlock, callIdx, ptrReg, retReg))
            {
                return false;
            }

            var managedArgs = isTailCall
                ? convention.ResolveForManagedAtEntry(armMethod)
                : convention.ResolveForManaged(armMethod);
            if (managedArgs.Length == 0)
                return false;
            var icallArgs = managedArgs.Take(managedArgs.Length - 1).ToArray();
            groupPlans.Add((armMethod, retReg, icallArgs, kv.Value));
        }

        // Pass 5: split callBlock right after callIdx (reusing callBlock as postCallBlock for non-tail calls)
        // and emit one dedicated armCallBlock per icall target group.
        var preInsns = callBlock.Instructions.Take(callIdx).ToList();
        var removeCount = callIdx + 1;
        if (!isTailCall && callIdx + 1 < callBlock.Instructions.Count
            && callBlock.Instructions[callIdx + 1] is { OpCode: OpCode.UnknownValue } linkedUnk
            && ReferenceEquals(linkedUnk.NativeValueProducer, dispatchIns))
        {
            removeCount++;
        }
        callBlock.Instructions.RemoveRange(0, removeCount);

        // Detach all storeBlocks and checkBlocks from callBlock.
        foreach (var st in storesByBlock.Keys)
        {
            st.Successors.Remove(callBlock);
            callBlock.Predecessors.Remove(st);
        }
        foreach (var chk in checkPreds)
        {
            chk.Successors.Remove(callBlock);
            callBlock.Predecessors.Remove(chk);
        }

        var nextId = graph.Blocks.Count == 0 ? 1 : graph.Blocks.Max(b => b.ID) + 1;
        foreach (var (armMethod, retReg, icallArgs, armChecks) in groupPlans)
        {
            var armBlock = new Block { ID = nextId++ };
            graph.Blocks.Add(armBlock);

            foreach (var pre in preInsns)
            {
                var cloned = new Instruction(pre.Index, pre.OpCode, pre.Operands.ToList());
                copyStackState(cloned, pre);
                armBlock.Instructions.Add(cloned);
            }

            Instruction callIns;
            if (armMethod.IsVoid)
            {
                var ops = new List<IOperand>(1 + icallArgs.Length) { armMethod };
                ops.AddRange(icallArgs);
                callIns = new Instruction(dispatchIns.Index, OpCode.CallVoid, ops);
            }
            else
            {
                var ops = new List<IOperand>(2 + icallArgs.Length) { armMethod, retReg!.Value };
                ops.AddRange(icallArgs);
                callIns = new Instruction(dispatchIns.Index, OpCode.Call, ops);
            }
            convention.AddNativeReturnBuffer(callIns, armMethod);
            copyStackState(callIns, dispatchIns);
            armBlock.Instructions.Add(callIns);

            if (isTailCall)
            {
                Instruction retIns;
                if (method.IsVoid)
                {
                    retIns = new Instruction(dispatchIns.Index, OpCode.Return);
                }
                else if (method.AppContext.Binary.PointerSizeBytes == 8
                    && (IntegerSignature.WidthOf(method.ReturnType) ?? NativeScalarValueLayout.RegisterWidth(method.ReturnType)) is { } returnWidth
                    && retReg!.Value.Name == "rax")
                {
                    var returned = new Register(null, "TEMP_INTEGER_RETURN");
                    var extract = new Instruction(dispatchIns.Index, OpCode.IntegerExtract, returned, retReg.Value,
                        new Immediate(returnWidth), new Immediate(0), new Immediate(0));
                    copyStackState(extract, dispatchIns);
                    armBlock.Instructions.Add(extract);
                    retIns = new Instruction(dispatchIns.Index, OpCode.Return, returned);
                }
                else
                {
                    retIns = new Instruction(dispatchIns.Index, OpCode.Return, retReg!.Value);
                }
                copyStackState(retIns, dispatchIns);
                armBlock.Instructions.Add(retIns);
                armBlock.Successors.Add(graph.ExitBlock);
                if (!graph.ExitBlock.Predecessors.Contains(armBlock))
                    graph.ExitBlock.Predecessors.Add(armBlock);
            }
            else
            {
                var jmp = new Instruction(dispatchIns.Index, OpCode.Jump, callBlock);
                copyStackState(jmp, dispatchIns);
                armBlock.Instructions.Add(jmp);
                armBlock.Successors.Add(callBlock);
                callBlock.Predecessors.Add(armBlock);
            }
            armBlock.CalculateBlockType();

            foreach (var (chk, slw, lBlk, lIdx, tIdx) in armChecks)
            {
                if (lBlk == chk)
                {
                    chk.Instructions[lIdx].OpCode = OpCode.Nop;
                    chk.Instructions[lIdx].SetOperands();
                }
                else
                {
                    hoistedLoads.Add((lBlk, lIdx, ptrReg));
                }
                for (var i = tIdx; i < chk.Instructions.Count - 1; i++)
                {
                    chk.Instructions[i].OpCode = OpCode.Nop;
                    chk.Instructions[i].SetOperands();
                }
                var terminator = chk.Instructions[^1];
                terminator.OpCode = OpCode.Jump;
                terminator.SetOperands(armBlock);

                chk.Successors.Remove(slw);
                slw.Predecessors.Remove(chk);
                if (!chk.Successors.Contains(armBlock))
                    chk.Successors.Add(armBlock);
                if (!armBlock.Predecessors.Contains(chk))
                    armBlock.Predecessors.Add(chk);
                chk.CalculateBlockType();
            }
        }

        if (isTailCall)
        {
            callBlock.Successors.Remove(graph.ExitBlock);
            graph.ExitBlock.Predecessors.Remove(callBlock);
        }
        else
        {
            callBlock.CalculateBlockType();
        }
        return true;
    }

    private static bool CompatibleTailReturn(MethodAnalysisContext caller, MethodAnalysisContext target) =>
        NativeMethodInfoDispatchRecovery.SameType(caller.ReturnType, target.ReturnType)
        || IntegerSignature.WidthOf(caller.ReturnType) != null && IntegerSignature.WidthOf(target.ReturnType) != null;

    private static bool TryMatchStoreBlock(
        Block storeBlock,
        out long cacheAddr,
        out Register ptrReg,
        out Block callBlock,
        bool allowSharedStore = false,
        Register? initialPtrReg = null)
    {
        cacheAddr = 0;
        ptrReg = initialPtrReg ?? new Register(null, "rax");
        callBlock = null!;

        if ((!allowSharedStore && storeBlock.Predecessors.Count != 1) || storeBlock.Predecessors.Count == 0 || storeBlock.Successors.Count != 1)
            return false;

        callBlock = storeBlock.Successors[0];
        var foundStore = false;
        foreach (var ins in storeBlock.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Jump)
                continue;
            if (!foundStore && ins is
                {
                    OpCode: OpCode.Move,
                    Operands: [MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem, Register { Name: "rax" }]
                })
            {
                cacheAddr = mem.Addend;
                foundStore = true;
                continue;
            }
            // Allow copying rax to another register (e.g. mov rbx, rax) before joining callBlock.
            if (ins is { OpCode: OpCode.Move, Operands: [Register dst, Register { Name: "rax" }] })
            {
                ptrReg = dst;
                continue;
            }
            return false;
        }

        return foundStore;
    }

    internal static bool TryMatchCheckBlock(
        ISILControlFlowGraph graph,
        Block checkBlock,
        Block slowBlock,
        Block callBlock,
        long cacheAddr,
        Register expectedPtrReg,
        out Register ptrReg,
        out Block loadBlock,
        out int loadIdx,
        out int testStartIdx)
    {
        ptrReg = default;
        loadBlock = checkBlock;
        loadIdx = -1;
        testStartIdx = -1;

        var insns = checkBlock.Instructions;
        // Find the last load from [cacheAddr] in checkBlock.
        for (var i = insns.Count - 1; i >= 0; i--)
        {
            if (insns[i] is
                {
                    OpCode: OpCode.Move,
                    Operands: [Register dst, MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem]
                } && mem.Addend == cacheAddr)
            {
                loadIdx = i;
                ptrReg = dst;
                break;
            }
        }
        if (loadIdx >= 0)
        {
            if (ptrReg.Number != expectedPtrReg.Number) return false;
            if (!TryMatchZeroBranch(graph, checkBlock, ptrReg, loadIdx + 1, out var zeroBlock, out var nonZeroBlock, out testStartIdx))
                return false;
            if (zeroBlock != slowBlock || nonZeroBlock != callBlock) return false;

            // Any instructions between loadIdx and testStartIdx must NOT read or write ptrReg and must not call/branch.
            var foundPtrReg = ptrReg;
            for (var i = loadIdx + 1; i < testStartIdx; i++)
            {
                var ins = insns[i];
                if (ins.OpCode == OpCode.Nop) continue;
                if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                    return false;
                if (ins.Operands.Any(o => ReferencesRegister(o, foundPtrReg)))
                    return false;
            }
            return true;
        }

        // Fallback: CSE-hoisted `mov ptrReg, [cacheAddr]` in a dominating predecessor block!
        if (!TryMatchZeroBranch(graph, checkBlock, expectedPtrReg, 0, out var hZero, out var hNonZero, out testStartIdx))
            return false;
        if (hZero != slowBlock || hNonZero != callBlock)
            return false;

        // Nothing in checkBlock before testStartIdx may read/write expectedPtrReg or call/store to [cacheAddr].
        for (var i = 0; i < testStartIdx; i++)
        {
            var ins = insns[i];
            if (ins.OpCode == OpCode.Nop) continue;
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                return false;
            if (ins.Operands.Any(o => ReferencesRegister(o, expectedPtrReg)))
                return false;
            if (ins.Destination is MemoryOperand { Base: null, Index: null, Scale: 0 } wm && wm.Addend == cacheAddr)
                return false;
        }

        var dom = new DominatorInfo(graph);
        var cur = checkBlock;
        var hops = 0;
        while (hops++ < 16 && dom.ImmediateDominators.TryGetValue(cur, out var idom) && idom != null && idom != cur && idom != graph.EntryBlock)
        {
            cur = idom;
            for (var i = cur.Instructions.Count - 1; i >= 0; i--)
            {
                var ins = cur.Instructions[i];
                if (ins is { OpCode: OpCode.Move, Operands: [Register dst, MemoryOperand { Base: null, Index: null, Scale: 0, WidthBits: 64, IsFloatingPoint: false } mem] }
                    && dst.Number == expectedPtrReg.Number && mem.Addend == cacheAddr)
                {
                    if (HoistedLoadReachesUnmodified(cur, i, checkBlock, expectedPtrReg, cacheAddr))
                    {
                        ptrReg = expectedPtrReg;
                        loadBlock = cur;
                        loadIdx = i;
                        return true;
                    }
                    return false;
                }
                if (ins.Destination is Register wd && wd.Number == expectedPtrReg.Number) return false;
                if (ins.IsCall || ins.OpCode is OpCode.IndirectCall) return false;
            }
        }
        return false;
    }

    private static bool HoistedLoadReachesUnmodified(Block loadBlock, int loadIdx, Block checkBlock, Register ptrReg, long cacheAddr)
    {
        for (var i = loadIdx + 1; i < loadBlock.Instructions.Count; i++)
            if (ClobbersHoisted(loadBlock.Instructions[i], ptrReg, cacheAddr)) return false;

        // Backward BFS from checkBlock's predecessors back to loadBlock: every path entering checkBlock
        // from loadBlock must pass only through blocks that do not clobber ptrReg or [cacheAddr].
        var seen = new HashSet<Block> { loadBlock };
        var stack = new Stack<Block>();
        foreach (var pred in checkBlock.Predecessors) stack.Push(pred);
        while (stack.Count > 0)
        {
            var b = stack.Pop();
            if (!seen.Add(b)) continue;
            foreach (var ins in b.Instructions)
                if (ClobbersHoisted(ins, ptrReg, cacheAddr)) return false;
            if (b.Predecessors.Count == 0) return false;
            foreach (var pred in b.Predecessors) stack.Push(pred);
        }
        return true;

        static bool ClobbersHoisted(Instruction ins, Register reg, long cacheAddr)
        {
            if (ins.OpCode == OpCode.Nop) return false;
            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall) return true;
            if (ins.Destination is Register wd && wd.Number == reg.Number) return true;
            if (ins.Destination is MemoryOperand { Base: null, Index: null, Scale: 0 } wm && wm.Addend == cacheAddr) return true;
            return false;
        }
    }

    private static bool TryMatchZeroBranch(
        ISILControlFlowGraph graph,
        Block block,
        Register testedReg,
        int minIndex,
        out Block zeroBlock,
        out Block nonZeroBlock,
        out int testStartIdx)
    {
        zeroBlock = null!;
        nonZeroBlock = null!;
        testStartIdx = -1;

        var insns = block.Instructions;
        if (insns.Count == 0 || block.Successors.Count != 2) return false;
        if (insns[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [var targetOp, Register condReg] })
            return false;

        var branchTarget = targetOp switch
        {
            Block b => b,
            Instruction ti => graph.FindBlockByInstruction(ti),
            _ => null,
        };
        if (branchTarget == null) return false;
        var fallthrough = block.Successors.FirstOrDefault(s => s != branchTarget);
        if (fallthrough == null) return false;

        var idx = insns.Count - 2;
        bool branchOnZero;
        if (condReg.Name == "ZF")
        {
            branchOnZero = true;
        }
        else if (idx >= minIndex && insns[idx] is { OpCode: OpCode.Move, Operands: [Register mvDst, Register { Name: "ZF" }] }
            && mvDst.Number == condReg.Number)
        {
            branchOnZero = true;
            idx--;
        }
        else if (idx >= minIndex && (
            insns[idx] is { OpCode: OpCode.Not, Operands: [Register notDst, Register { Name: "ZF" }] } && notDst.Number == condReg.Number
            || insns[idx] is { OpCode: OpCode.CheckEqual, Operands: [Register eqDst, Register { Name: "ZF" }, Immediate { Value: 0 }] } && eqDst.Number == condReg.Number))
        {
            branchOnZero = false;
            idx--;
        }
        else
        {
            return false;
        }

        // Walk back over flag-setting instructions (IntegerTestFlag / IntegerCompareFlag) emitted by `test reg, reg` or `cmp reg, 0`.
        var matchedZf = false;
        while (idx >= minIndex)
        {
            var ins = insns[idx];
            if (ins is { OpCode: OpCode.IntegerTestFlag, Operands: [Register flagReg, Register left, Register right, Immediate { Value: 64 }, Immediate flagKind] }
                && IsFlagRegister(flagReg.Name) && left.Number == testedReg.Number && right.Number == testedReg.Number)
            {
                if (flagReg.Name == "ZF" && flagKind.Value == (int)IntegerFlag.Zero)
                    matchedZf = true;
                idx--;
                continue;
            }
            if (ins is { OpCode: OpCode.IntegerCompareFlag, Operands: [Register cmpFlag, Register cmpLeft, Immediate { Value: 0 }, Immediate { Value: 64 }, Immediate cmpKind] }
                && IsFlagRegister(cmpFlag.Name) && cmpLeft.Number == testedReg.Number)
            {
                if (cmpFlag.Name == "ZF" && cmpKind.Value == (int)IntegerFlag.Zero)
                    matchedZf = true;
                idx--;
                continue;
            }
            break;
        }

        if (!matchedZf) return false;
        testStartIdx = idx + 1;
        zeroBlock = branchOnZero ? branchTarget : fallthrough;
        nonZeroBlock = branchOnZero ? fallthrough : branchTarget;
        return true;
    }

    internal static bool TryFindIndirectDispatch(
        Block callBlock,
        Register ptrReg,
        out int callIdx,
        out Instruction dispatchIns,
        out bool isTailCall)
    {
        callIdx = -1;
        dispatchIns = null!;
        isTailCall = false;

        var currentPtr = ptrReg;
        var insns = callBlock.Instructions;
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (ins.OpCode is OpCode.Nop or OpCode.ShiftStack)
                continue;

            if (ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump
                && ins.Operands.Count >= 2
                && ins.Operands[0] is Register targetReg && targetReg.Number == currentPtr.Number)
            {
                callIdx = i;
                dispatchIns = ins;
                isTailCall = ins.OpCode == OpCode.IndirectJump;
                return !isTailCall || i == insns.Count - 1;
            }

            if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return)
                return false;

            // Track simple register-to-register copy of ptrReg if nothing else reads ptrReg.
            if (ins is { OpCode: OpCode.Move, Operands: [Register dst, Register src] } && src.Number == currentPtr.Number)
            {
                currentPtr = dst;
                continue;
            }

            if (ins.Operands.Any(o => ReferencesRegister(o, currentPtr)))
                return false;
        }

        return false;
    }

    internal static bool IsRegisterDeadAfterCall(Block callBlock, int callIdx, Register ptrReg, Register? retReg)
    {
        // If the call returns into ptrReg (e.g., rax = call rax), ptrReg is immediately overwritten.
        if (retReg is { } retRegVal && retRegVal.Number == ptrReg.Number)
            return true;

        // Walk forward in callBlock; if overwritten or clobbered by a call before read, definitely dead.
        for (var i = callIdx + 1; i < callBlock.Instructions.Count; i++)
        {
            var ins = callBlock.Instructions[i];
            if (ins.OpCode == OpCode.Nop) continue;
            if (ReadsRegister(ins, ptrReg)) return false;
            if (ins.Destination is Register dst && dst.Number == ptrReg.Number) return true;
            if ((ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump)
                && ptrReg.Name is "rax" or "rcx" or "rdx" or "r8" or "r9" or "r10" or "r11")
                return true;
        }

        // For volatile rax after a void or float-returning call, Win64 ABI clobbers rax.
        // Verify no immediately reachable block reads rax before writing it.
        var visited = new HashSet<Block>();
        var stack = new Stack<Block>();
        foreach (var succ in callBlock.Successors) stack.Push(succ);
        while (stack.Count > 0)
        {
            var block = stack.Pop();
            if (!visited.Add(block)) continue;
            var overwritten = false;
            foreach (var ins in block.Instructions)
            {
                if (ins.OpCode == OpCode.Nop) continue;
                if (ReadsRegister(ins, ptrReg)) return false;
                if (ins.Destination is Register dst && dst.Number == ptrReg.Number)
                {
                    overwritten = true;
                    break;
                }
                if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump)
                {
                    if (ptrReg.Name == "rax") { overwritten = true; break; }
                }
            }
            if (!overwritten)
                foreach (var succ in block.Successors) stack.Push(succ);
        }

        return true;
    }

    private static bool IsFlagRegister(string name) => name is "ZF" or "CF" or "OF" or "SF" or "PF";

    private static bool ReadsRegister(Instruction ins, Register target)
    {
        if (ins.OpCode == OpCode.UnknownValue)
            return false;

        // A 32-bit or 64-bit IntegerInsert at bit offset 0 completely overwrites the full 64-bit register
        // (x86-64 32-bit writes zero-extend to 64 bits), so Operands[1] is NOT read!
        if (ins is { OpCode: OpCode.IntegerInsert, Operands: [Register, _, var insertVal, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
            return ReferencesRegister(insertVal, target);

        var start = ins.Destination is Register && ins.OpCode is OpCode.Move or OpCode.Call or OpCode.IntegerExtract
            or OpCode.Not or OpCode.Negate or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
            or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
            or OpCode.IntegerTestFlag or OpCode.IntegerCompareFlag or OpCode.FloatCompareFlag
            ? 1 : 0;
        if (ins.OpCode == OpCode.Call) start = 2;
        if (ins.OpCode == OpCode.CallVoid) start = 1;
        for (var i = start; i < ins.Operands.Count; i++)
            if (ReferencesRegister(ins.Operands[i], target))
                return true;
        return false;
    }

    private static bool ReferencesRegister(IOperand op, Register target) => op switch
    {
        Register r => r.Number == target.Number,
        MemoryOperand m => (m.Base != null && ReferencesRegister(m.Base, target))
            || (m.Index != null && ReferencesRegister(m.Index, target)),
        AddressOf a => ReferencesRegister(a.Target, target),
        _ => false,
    };
}
