using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL;
using LibCpp2IL.PE;
using NativeInstruction = Iced.Intel.Instruction;
using NativeRegister = Iced.Intel.Register;
using IsilInstruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;

namespace Cpp2IL.Core.Analysis;

// Recovers:
//   C1: Unregistered MSVC LTCG-cloned delegate constructors (thin thunks, 3-arg clones,
//       null-target specialized clones, and constant-MethodInfo specialized clones).
//   C2: Inlined IL2CPP delegate constructor CFG regions directly following Newobj + null guard.
internal static class NativeDelegateConstructorRecovery
{
    private const string NullThisMessage = "Delegate to an instance method cannot have null 'this'.";

    internal enum TargetSource { RegisterRdx, ConstantNull }
    internal enum MethodInfoSource { RegisterR8, ConstantGlobal }

    internal sealed record DelegateLayout(int MethodPtr, int InvokeImpl, int Target, int Method, int ExtraArg, int MethodCode, int MethodIsVirtual);
    internal sealed record MatchResult(TargetSource Target, MethodInfoSource MethodInfo, MethodAnalysisContext? ConstantMethod, int? ExpectedParamCount);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, DelegateLayout?> LayoutCache = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, MatchResult?>> MatchCache = new();

    internal static bool Run(MethodAnalysisContext method)
    {
        var app = method.AppContext;
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || app.MetadataVersion is < 29 or > 31.1f)
            return false;

        var layout = LayoutCache.GetValue(app, FindDelegateLayout);
        if (layout == null) return false;

        var changed = RecoverUnregisteredCalls(method, app, pe, layout);
        changed |= RecoverInlinedConstructors(method, app, pe, layout);
        return changed;
    }

    private static DelegateLayout? FindDelegateLayout(ApplicationAnalysisContext app)
    {
        if (!app.AssembliesByName.TryGetValue("mscorlib", out var mscorlib)) return null;
        var delType = mscorlib.GetTypeByFullName("System.Delegate");
        if (delType == null) return null;

        int FindOffset(string name) => delType.Fields
            .FirstOrDefault(f => !f.IsStatic && f.Name == name && f.Offset >= 16)?.Offset ?? -1;

        var methodPtr = FindOffset("method_ptr");
        var invokeImpl = FindOffset("invoke_impl");
        var target = FindOffset("m_target");
        var method = FindOffset("method");
        var extraArg = FindOffset("extra_arg");
        var methodCode = FindOffset("method_code");
        var methodIsVirtual = FindOffset("method_is_virtual");

        int[] core = [methodPtr, invokeImpl, target, method, extraArg, methodCode];
        if (core.Any(o => o < 16 || o % 8 != 0) || core.Distinct().Count() != core.Length)
            return null;

        return new DelegateLayout(methodPtr, invokeImpl, target, method, extraArg, methodCode, methodIsVirtual);
    }

    private static MethodAnalysisContext? FindDelegateConstructor(TypeAnalysisContext delegateType)
    {
        if (!delegateType.IsDelegate || !MetadataValueProof.IsClosedClassToken(delegateType)) return null;
        var generic = delegateType as GenericInstanceTypeAnalysisContext;
        var def = generic?.GenericType ?? delegateType;
        var ctors = def.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic && m.IsVoid && m.Parameters.Count == 2
            && m.Parameters[0].ParameterType.FullName == "System.Object"
            && m.Parameters[1].ParameterType.FullName == "System.IntPtr").ToArray();
        if (ctors.Length != 1) return null;
        return generic != null ? new ConcreteGenericMethodAnalysisContext(ctors[0], generic.GenericArguments, []) : ctors[0];
    }

    private static int? FindDelegateInvokeParamCount(TypeAnalysisContext delegateType)
    {
        var def = (delegateType as GenericInstanceTypeAnalysisContext)?.GenericType ?? delegateType;
        var invoke = def.Methods.FirstOrDefault(m => m.Name == "Invoke" && !m.IsStatic);
        return invoke?.Parameters.Count;
    }

    private static TypeAnalysisContext? TraceAllocatedDelegateType(LocalVariable delLocal, Dictionary<LocalVariable, IsilInstruction> definitions)
    {
        IOperand cur = delLocal;
        var seen = new HashSet<LocalVariable>();
        while (cur is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var def))
        {
            if (def is { OpCode: OpCode.Move, Operands: [_, var src] }) { cur = src; continue; }
            if (def is { OpCode: OpCode.Newobj, Operands: [_, var typeOp] })
            {
                var type = typeOp as TypeAnalysisContext ?? MetadataValueProof.ExactType(typeOp, definitions);
                return type is { IsDelegate: true } && MetadataValueProof.IsClosedClassToken(type) ? type : null;
            }
            return null;
        }
        return null;
    }

    // ==================== PART C1: UNREGISTERED LTCG DELEGATE CONSTRUCTORS ====================

    private static bool RecoverUnregisteredCalls(MethodAnalysisContext caller, ApplicationAnalysisContext app, PE pe, DelegateLayout layout)
    {
        var cfg = caller.ControlFlowGraph!;
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var convention = app.InstructionSet.CallingConventionResolver;
        var cache = MatchCache.GetValue(app, _ => new());
        var barrier = WriteBarrierRecovery.GetBarrierInfo(app);
        var changed = false;

        foreach (var call in cfg.Instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
                || call.Operands is not [Immediate { UnsignedValue: not 0 } addr, ..]
                || app.MethodsByAddress.ContainsKey(addr.UnsignedValue))
                continue;

            var argBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
            IOperand? Physical(string regName)
            {
                if (call.NativeArgumentRegisters is { } regs)
                {
                    var idx = regs.IndexOf(regName);
                    return idx >= 0 && argBase + idx < call.Operands.Count ? call.Operands[argBase + idx] : null;
                }
                if (convention?.HasRawArgumentLayout(call, app) == true)
                {
                    var idx = regName switch { "rcx" => 0, "rdx" => 1, "r8" => 2, "r9" => 3, _ => -1 };
                    return idx >= 0 && argBase + idx < call.Operands.Count ? call.Operands[argBase + idx] : null;
                }
                return null;
            }

            if (Physical("rcx") is not LocalVariable delLocal) continue;
            var delegateType = TraceAllocatedDelegateType(delLocal, definitions);
            if (delegateType == null || FindDelegateConstructor(delegateType) is not { } ctor) continue;

            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable callResult
                && cfg.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(callResult)))
                continue;

            var match = cache.GetOrAdd(addr.UnsignedValue, target => MatchNativeDelegateConstructor(app, pe, target, layout, barrier));
            if (match == null) continue;

            if (match.ExpectedParamCount is int expectedN && FindDelegateInvokeParamCount(delegateType) != expectedN)
                continue;

            var targetOp = match.Target == TargetSource.ConstantNull ? new Immediate(0) : Physical("rdx");
            if (targetOp == null) continue;

            IOperand? methodInfoOp = match.MethodInfo == MethodInfoSource.ConstantGlobal
                ? (match.ConstantMethod?.DeclaringType?.DeclaringAssembly is { } asm
                    ? new RuntimeMethodInfoAnalysisContext(match.ConstantMethod, asm)
                    : null)
                : Physical("r8");
            if (methodInfoOp == null) continue;

            call.OpCode = OpCode.CallVoid;
            call.SetOperands(ctor, delLocal, targetOp, methodInfoOp);
            call.NativeArgumentRegisters = null;
            call.NativeStackArgumentOffsets = null;
            changed = true;
        }

        return changed;
    }

    internal static MatchResult? MatchNativeDelegateConstructor(ApplicationAnalysisContext app, PE pe, ulong address,
        DelegateLayout layout, WriteBarrierRecovery.BarrierInfo barrier)
    {
        var visited = new HashSet<ulong>();
        for (var depth = 0; depth < 4 && address != 0 && visited.Add(address); depth++)
        {
            var body = DecodeFunction(pe, address, 160);
            if (body == null || body.Count == 0) return null;

            // Variant 0: thin thunk `jmp target` or `xor r9d, r9d; jmp target`
            if (body is [{ Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 } j0])
            {
                address = j0.NearBranchTarget;
                if (IsRegisteredDelegateCtor(app, address))
                    return new MatchResult(TargetSource.RegisterRdx, MethodInfoSource.RegisterR8, null, null);
                continue;
            }
            if (body is [{ Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } x0,
                    { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 } j1]
                && x0.Op0Register == x0.Op1Register && x0.Op0Register.GetFullRegister() == NativeRegister.R9)
            {
                address = j1.NearBranchTarget;
                if (IsRegisteredDelegateCtor(app, address))
                    return new MatchResult(TargetSource.RegisterRdx, MethodInfoSource.RegisterR8, null, null);
                continue;
            }

            if (app.MethodsByAddress.ContainsKey(address)) return null;
            return VerifyClonedBody(app, pe, body, layout, barrier);
        }
        return null;
    }

    private static bool IsRegisteredDelegateCtor(ApplicationAnalysisContext app, ulong address) =>
        app.MethodsByAddress.TryGetValue(address, out var methods) && methods.Count > 0
        && methods.All(m => m is { IsStatic: false, IsVoid: true, Name: ".ctor", Parameters.Count: 2 }
            && m.DeclaringType?.IsDelegate == true
            && m.Parameters[0].ParameterType.FullName == "System.Object"
            && m.Parameters[1].ParameterType.FullName == "System.IntPtr");

    private static List<NativeInstruction>? DecodeFunction(PE pe, ulong address, int maxInstructions)
    {
        if (!pe.TryMapVirtualAddressToRaw(address, out var rawOffset) || rawOffset < 0) return null;
        var raw = pe.GetRawBinaryContent();
        if (rawOffset >= raw.Length) return null;
        var maxBytes = Math.Min(1024, raw.Length - (int)rawOffset);
        var bytes = raw.Slice((int)rawOffset, maxBytes).ToArray();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var list = new List<NativeInstruction>();
        while (list.Count < maxInstructions && decoder.IP < address + (ulong)bytes.Length)
        {
            var ins = decoder.Decode();
            if (ins.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(ins.IP, ins.Length, out _)) return null;
            if (ins.Mnemonic == Mnemonic.Int3) break;
            list.Add(ins);
            if (list.Count <= 2 && ins.FlowControl == FlowControl.UnconditionalBranch) break;
        }
        return list.Count > 0 ? list : null;
    }

    internal static MatchResult? VerifyClonedBody(ApplicationAnalysisContext app, PE pe, IReadOnlyList<NativeInstruction> body,
        DelegateLayout layout, WriteBarrierRecovery.BarrierInfo barrier)
    {
        if (body.Count < 30 || body.Count > 150) return null;
        var startIp = body[0].IP;
        var endIp = body[^1].NextIP;
        var infoFactory = new InstructionInfoFactory();

        // Track register roles through linear scan of the clone body.
        var delRegs = new HashSet<NativeRegister> { NativeRegister.RCX };
        var miRegs = new HashSet<NativeRegister>();
        var targetRegs = new HashSet<NativeRegister>();

        // Detect Variant 3 (constant MethodInfo loaded from RIP global before [mi+0x53] and R8 never read)
        // and Variant 2 (constant null stored to [del+layout.Target] and RDX never read before overwrite).
        var methodInfoSource = MethodInfoSource.RegisterR8;
        MethodAnalysisContext? constantMethod = null;
        var r8ReadBeforeWrite = false;
        var r8Written = false;
        var rdxReadBeforeWrite = false;
        var rdxWritten = false;

        foreach (var ins in body)
        {
            if (ins.FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch or FlowControl.Exception)
                return null;
            if (ins.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch
                && (ins.Op0Kind != OpKind.NearBranch64 || ins.NearBranchTarget < startIp || ins.NearBranchTarget >= endIp))
                return null;
            if (ins.SegmentPrefix is NativeRegister.FS or NativeRegister.GS) return null;

            var used = infoFactory.GetInfo(ins);
            foreach (var r in used.GetUsedRegisters())
            {
                var full = r.Register.GetFullRegister();
                if (r.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.CondRead or OpAccess.ReadCondWrite)
                {
                    if (full == NativeRegister.R8 && !r8Written) r8ReadBeforeWrite = true;
                    if (full == NativeRegister.RDX && !rdxWritten) rdxReadBeforeWrite = true;
                }
            }
            foreach (var r in used.GetUsedRegisters())
            {
                var full = r.Register.GetFullRegister();
                if (r.Access is OpAccess.Write or OpAccess.ReadWrite)
                {
                    if (full == NativeRegister.R8) r8Written = true;
                    if (full == NativeRegister.RDX) rdxWritten = true;
                }
            }
        }

        if (!r8ReadBeforeWrite)
        {
            // Look for RIP-relative MethodInfo global load in prologue (first 10 instructions).
            for (var i = 0; i < Math.Min(10, body.Count); i++)
            {
                var ins = body[i];
                if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 8
                    && ins.Op1Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8)
                {
                    var usage = app.LibCpp2IlContext.GetMethodGlobalByAddress(ins.IPRelativeMemoryAddress);
                    if (usage?.Type is MetadataUsageType.MethodDef or MetadataUsageType.MethodRef
                        && app.ResolveContextForMethod(usage) is { DeclaringType: not null } resolvedMethod)
                    {
                        methodInfoSource = MethodInfoSource.ConstantGlobal;
                        constantMethod = resolvedMethod;
                        miRegs.Add(ins.Op0Register);
                        break;
                    }
                }
            }
            if (methodInfoSource != MethodInfoSource.ConstantGlobal) return null;
        }
        else
        {
            miRegs.Add(NativeRegister.R8);
        }

        var targetSource = !rdxReadBeforeWrite ? TargetSource.ConstantNull : TargetSource.RegisterRdx;
        if (targetSource == TargetSource.RegisterRdx)
            targetRegs.Add(NativeRegister.RDX);

        // Verify EVERY memory write in the entire function!
        // Note: on the static-target branch, `mov qword ptr [rcx+20h], 0` uses `Op1Kind == OpKind.Immediate32to64` (GetImmediate(1) == 0).
        // Also check `seenNullThisString` via ReadReadOnlyCStringAtVirtualAddress (note: UTF-16 or ASCII; check both!).
        var sawMethodPtrStore = 0;
        var sawMethodStore = 0;
        var sawTargetStore = 0;
        var sawMethodCodeStore = 0;
        var sawInvokeImplStore = 0;
        var sawExtraArgStore = 0;
        var sawFlags53Test2 = false;
        var sawFlags53Test10 = false;
        var sawParamCountRead52 = false;
        var sawFlags4CRead = false;
        var sawRet = false;
        int? expectedParamCount = null;
        NativeRegister paramCountReg = NativeRegister.None;
        var calls = new List<int>();
        var seenNullThisString = false;

        for (var i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.FlowControl == FlowControl.Return) sawRet = true;
            if (ins.FlowControl == FlowControl.Call)
            {
                if (ins.Op0Kind != OpKind.NearBranch64) return null;
                calls.Add(i);
                continue;
            }

            // Track null-this message string LEA
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register && ins.Op0Register == NativeRegister.RDX
                && ins.IsIPRelativeMemoryOperand
                && ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(app, ins.IPRelativeMemoryAddress, 128) == NullThisMessage)
            {
                seenNullThisString = true;
            }

            // Track required MethodInfo reads
            if (ins.Op0Kind == OpKind.Memory && ins.MemoryIndex == NativeRegister.None && miRegs.Contains(ins.MemoryBase))
            {
                if (ins.Mnemonic == Mnemonic.Test && ins.MemoryDisplacement64 == 0x53 && ins.Op1Kind.IsImmediate())
                {
                    var imm = ins.GetImmediate(1);
                    if (imm == 2) sawFlags53Test2 = true;
                    else if (imm == 0x10) sawFlags53Test10 = true;
                }
            }
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == NativeRegister.None && miRegs.Contains(ins.MemoryBase))
            {
                if (ins.Mnemonic == Mnemonic.Movzx && ins.MemoryDisplacement64 == 0x52 && ins.Op0Kind == OpKind.Register)
                {
                    sawParamCountRead52 = true;
                    paramCountReg = ins.Op0Register.GetFullRegister();
                }
                else if (ins.Mnemonic == Mnemonic.Movzx && ins.MemoryDisplacement64 == 0x4C)
                {
                    sawFlags4CRead = true;
                }
            }

            // Track expected parameter count comparisons against paramCountReg (byte register)
            if (paramCountReg != NativeRegister.None)
            {
                if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() == 1
                    && ins.Op0Register.GetFullRegister() == paramCountReg && ins.Op1Kind.IsImmediate())
                {
                    var n = (int)ins.GetImmediate(1);
                    if (expectedParamCount == null) expectedParamCount = n;
                    else if (expectedParamCount != n) return null;
                }
                else if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                    && ins.Op0Register == ins.Op1Register && ins.Op0Register.GetSize() == 1
                    && ins.Op0Register.GetFullRegister() == paramCountReg)
                {
                    if (expectedParamCount == null) expectedParamCount = 0;
                    else if (expectedParamCount != 0) return null;
                }
            }

            // Verify EVERY memory write in the entire function!
            // Note: `test [mem], imm`, `cmp [mem], imm`, `prefetchw [mem]`, and `nop [mem]` have Op0Kind == Memory
            // but are NOT memory writes — skip them cleanly!
            if (ins.Op0Kind == OpKind.Memory
                && ins.Mnemonic is not (Mnemonic.Test or Mnemonic.Cmp or Mnemonic.Prefetchw or Mnemonic.Nop))
            {
                if (ins.MemoryBase == NativeRegister.RSP) continue; // stack spills/frame

                // GC write barrier lock cmpxchg on bitmap
                if (ins.HasLockPrefix && ins.Mnemonic == Mnemonic.Cmpxchg && barrier.BitmapAddress != 0)
                    continue;

                if (ins.Mnemonic != Mnemonic.Mov || ins.MemoryIndex != NativeRegister.None || !delRegs.Contains(ins.MemoryBase))
                    return null;

                var disp = unchecked((long)ins.MemoryDisplacement64);
                if (disp == layout.MethodPtr) sawMethodPtrStore++;
                else if (disp == layout.Method)
                {
                    if (ins.Op1Kind != OpKind.Register || !miRegs.Contains(ins.Op1Register.GetFullRegister())) return null;
                    sawMethodStore++;
                }
                else if (disp == layout.Target)
                {
                    if (targetSource == TargetSource.ConstantNull)
                    {
                        if (!(ins.Op1Kind.IsImmediate() && ins.GetImmediate(1) == 0)) return null;
                    }
                    else
                    {
                        if (ins.Op1Kind != OpKind.Register || !targetRegs.Contains(ins.Op1Register.GetFullRegister())) return null;
                    }
                    sawTargetStore++;
                }
                else if (disp == layout.MethodCode) sawMethodCodeStore++;
                else if (disp == layout.InvokeImpl) sawInvokeImplStore++;
                else if (disp == layout.ExtraArg) sawExtraArgStore++;
                else if (layout.MethodIsVirtual > 0 && disp == layout.MethodIsVirtual) { }
                else return null; // Unknown memory store!
            }

            // Update tracked alias sets (pure 64-bit register copies).
            // Note: `lea r8, [code]` in the static-method branch overwrites `r8` AFTER `r8` was
            // already consumed by `[r8+53]`, `[r8+52]`, `[r8+4C]`, `[rcx+28]=r8`; similarly `lea rcx, [bitmap]`
            // in the GC write barrier overwrites `rcx` while `r9` still holds `del`!
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register.GetSize() == 8 && ins.Op1Register.GetSize() == 8)
            {
                var dst = ins.Op0Register;
                var src = ins.Op1Register;
                var isDel = delRegs.Contains(src);
                var isMi = miRegs.Contains(src);
                var isTgt = targetRegs.Contains(src);
                delRegs.Remove(dst); miRegs.Remove(dst); targetRegs.Remove(dst);
                if (isDel) delRegs.Add(dst);
                if (isMi) miRegs.Add(dst);
                if (isTgt) targetRegs.Add(dst);
            }
            else if (ins.Op0Kind == OpKind.Register)
            {
                var dst = ins.Op0Register.GetFullRegister();
                // Keep constantMethod's miReg when first loaded; also don't remove `del`/`mi`/`target`
                // on `lea/mov` inside a branch that jumps past the subsequent use (conservative linear scan:
                // only clear `rcx` when overwritten by `lea rcx, [bitmap]` or `mov rcx, rax` if another `delReg` exists).
                if (!(methodInfoSource == MethodInfoSource.ConstantGlobal && ins.IsIPRelativeMemoryOperand && miRegs.Contains(dst)))
                {
                    if (delRegs.Count > 1 || !delRegs.Contains(dst)) delRegs.Remove(dst);
                    if (miRegs.Count > 1 || !miRegs.Contains(dst)) miRegs.Remove(dst);
                    if (targetRegs.Count > 1 || !targetRegs.Contains(dst)) targetRegs.Remove(dst);
                }
            }
        }

        // Verify that `NativeDelegateConstructorRecovery.Run` also runs AFTER ObjectAllocationRecovery.ResolveKnownTypes
        // when `delLocal` is traced via `Newobj`! Let's check `TraceAllocatedDelegateType` too:
        if (!sawRet || sawMethodPtrStore != 1 || sawMethodStore != 1 || sawTargetStore != 1
            || sawMethodCodeStore < 1 || sawInvokeImplStore < 1 || sawExtraArgStore < 1
            || !sawFlags53Test2 || !sawFlags53Test10 || !sawParamCountRead52 || !sawFlags4CRead)
            return null;

        // Only the 2 calls in the null-'this' ArgumentException throw block are allowed (or 0 if folded away).
        if (calls.Count is not (0 or 2)) return null;
        if (calls.Count == 2 && !seenNullThisString) return null;

        return new MatchResult(targetSource, methodInfoSource, constantMethod, expectedParamCount);
    }

    // ==================== PART C2: INLINED DELEGATE CONSTRUCTORS ====================

    private static bool RecoverInlinedConstructors(MethodAnalysisContext caller, ApplicationAnalysisContext app, PE pe, DelegateLayout layout)
    {
        var cfg = caller.ControlFlowGraph!;
        var changed = false;

        while (TryRecoverOneInlined(caller, cfg, app, pe, layout))
            changed = true;

        if (changed)
        {
            DeadCodeEliminator.Run(caller);
            cfg.RemoveUnreachableBlocks();
            caller.DominatorInfo = new DominatorInfo(cfg);
        }
        return changed;
    }

    private static bool TryRecoverOneInlined(MethodAnalysisContext caller, ISILControlFlowGraph cfg, ApplicationAnalysisContext app, PE pe, DelegateLayout layout)
    {
        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var barrier = WriteBarrierRecovery.GetBarrierInfo(app);

        foreach (var storeBlock in cfg.Blocks.ToList())
        {
            // Anchor: find the trio of delegate field stores (method_ptr, method, m_target) in storeBlock.
            IsilInstruction? ptrStore = null, methodStore = null, targetStore = null;
            LocalVariable? delLocal = null;

            foreach (var ins in storeBlock.Instructions)
            {
                if (ins.OpCode != OpCode.Move || ins.Operands.Count != 2) continue;
                if (MatchDelegateField(ins.Operands[0], layout.MethodPtr, "method_ptr", out var d1))
                { ptrStore = ins; delLocal ??= d1; }
                else if (MatchDelegateField(ins.Operands[0], layout.Method, "method", out var d2))
                { methodStore = ins; delLocal ??= d2; }
                else if (MatchDelegateField(ins.Operands[0], layout.Target, "m_target", out var d3))
                { targetStore = ins; delLocal ??= d3; }
            }

            if (ptrStore == null || methodStore == null || targetStore == null || delLocal == null) continue;
            if (!MatchDelegateField(ptrStore.Operands[0], layout.MethodPtr, "method_ptr", out var dp) || !ReferenceEquals(dp, delLocal)) continue;
            if (!MatchDelegateField(methodStore.Operands[0], layout.Method, "method", out var dm) || !ReferenceEquals(dm, delLocal)) continue;
            if (!MatchDelegateField(targetStore.Operands[0], layout.Target, "m_target", out var dt) || !ReferenceEquals(dt, delLocal)) continue;

            var delegateType = TraceAllocatedDelegateType(delLocal, definitions);
            if (delegateType == null || FindDelegateConstructor(delegateType) is not { } ctor) continue;

            // Step 1: Backward match method_ptr selection diamond: entryBlock -> {checkDbgBlk -> altPtrBlk, stdPtrBlk} -> storeBlock.
            if (storeBlock.Predecessors.Count != 2) continue;
            Block? altPtrBlk = null, stdPtrBlk = null;
            LocalVariable? miLocal = null;
            foreach (var pred in storeBlock.Predecessors)
            {
                if (FindMethodInfoOffsetLoad(pred, 0x58, out var miAlt) != null)
                { altPtrBlk = pred; miLocal ??= miAlt; }
                else if (FindMethodInfoOffsetLoad(pred, 0x08, out var miStd) != null)
                { stdPtrBlk = pred; miLocal ??= miStd; }
            }
            if (altPtrBlk == null || stdPtrBlk == null || miLocal == null) continue;
            if (altPtrBlk.Predecessors is not [var checkDbgBlk]) continue;
            if (checkDbgBlk.Predecessors is not [var entryBlock]) continue;
            if (stdPtrBlk.Predecessors.Count != 2 || !stdPtrBlk.Predecessors.Contains(entryBlock) || !stdPtrBlk.Predecessors.Contains(checkDbgBlk))
                continue;

            // Verify entryBlock ends with `[miLocal + 0x53]` bit-1 test branching to stdPtrBlk.
            var entryCutIndex = FindEntryCutIndex(entryBlock, miLocal, stdPtrBlk, cfg, definitions);
            if (entryCutIndex < 0) continue;

            // Verify methodStore matches miLocal or its constant RuntimeMethodInfoAnalysisContext definition.
            var storedMi = methodStore.Operands[1];
            IOperand ctorMiArg;
            if (storedMi is RuntimeMethodInfoAnalysisContext)
                ctorMiArg = storedMi;
            else if (ReferenceEquals(storedMi, miLocal) || MetadataValueProof.SameValue(storedMi, miLocal, definitions))
                ctorMiArg = miLocal;
            else continue;

            // Step 2: Forward match optional write barrier -> flagsBlock.
            Block flagsBlock;
            var wbBlocks = new HashSet<Block>();
            if (storeBlock.Successors is [var directNext])
            {
                flagsBlock = directNext;
            }
            else if (storeBlock.Successors.Count == 2 && barrier.FlagAddress != 0 && barrier.BitmapAddress != 0)
            {
                // One successor is flagsBlock (contains [miLocal + 0x52]), the other is the write-barrier region.
                var s0 = storeBlock.Successors[0];
                var s1 = storeBlock.Successors[1];
                Block wbEntry;
                if (ContainsMethodInfoRead(s0, miLocal, 0x52)) { flagsBlock = s0; wbEntry = s1; }
                else if (ContainsMethodInfoRead(s1, miLocal, 0x52)) { flagsBlock = s1; wbEntry = s0; }
                else continue;

                var q = new Queue<Block>();
                q.Enqueue(wbEntry);
                var wbOk = true;
                while (q.Count > 0)
                {
                    var b = q.Dequeue();
                    if (b == flagsBlock) continue;
                    if (b == entryBlock || b == cfg.EntryBlock || b == cfg.ExitBlock || b == storeBlock) { wbOk = false; break; }
                    if (!wbBlocks.Add(b)) continue;
                    if (b.Instructions.Any(i => i.IsCall || i.OpCode is OpCode.IndirectCall or OpCode.Throw or OpCode.Return))
                    { wbOk = false; break; }
                    foreach (var s in b.Successors) q.Enqueue(s);
                }
                if (!wbOk || wbBlocks.Count == 0) continue;
            }
            else continue;

            if (!ContainsMethodInfoRead(flagsBlock, miLocal, 0x52)
                || !ContainsMethodInfoRead(flagsBlock, miLocal, 0x4C)
                || !flagsBlock.Instructions.Any(i => i.OpCode == OpCode.Move && MatchDelegateField(i.Operands[0], layout.MethodCode, "method_code", out var dc) && ReferenceEquals(dc, delLocal)))
                continue;

            // Step 3: BFS forward from flagsBlock to locate unique exitBlock (storing invoke_impl & extra_arg) and terminal throwBlocks.
            var dagBlocks = new HashSet<Block>();
            var throwBlocks = new HashSet<Block>();
            Block? exitBlock = null;
            var bfs = new Queue<Block>();
            bfs.Enqueue(flagsBlock);
            var dagOk = true;

            while (bfs.Count > 0)
            {
                var b = bfs.Dequeue();
                if (b == cfg.ExitBlock) continue;
                if (b == entryBlock || b == storeBlock || b == cfg.EntryBlock) { dagOk = false; break; }
                if (b == exitBlock) continue;

                if (b != flagsBlock && HasExitDelegateStores(b, delLocal, layout, out _, out _))
                {
                    if (exitBlock != null && exitBlock != b) { dagOk = false; break; }
                    exitBlock = b;
                    continue;
                }

                if (b.Successors is [var onlySucc] && onlySucc == cfg.ExitBlock)
                {
                    if (!IsNullThisThrowBlock(b, app, definitions)) { dagOk = false; break; }
                    throwBlocks.Add(b);
                    continue;
                }

                if (!dagBlocks.Add(b)) continue;
                if (dagBlocks.Count > 32) { dagOk = false; break; }

                // Verify every instruction in interior dagBlock is allowed (no arbitrary calls or unrelated memory stores).
                foreach (var ins in b.Instructions)
                {
                    if (ins.IsCall || ins.OpCode is OpCode.IndirectCall or OpCode.IndirectJump or OpCode.Return or OpCode.Throw)
                    { dagOk = false; break; }
                    if (ins.OpCode == OpCode.Move && ins.Operands[0] is MemoryOperand or FieldReference)
                    {
                        if (!(MatchDelegateField(ins.Operands[0], layout.MethodCode, "method_code", out var dmc) && ReferenceEquals(dmc, delLocal)
                            || layout.MethodIsVirtual > 0 && MatchDelegateField(ins.Operands[0], layout.MethodIsVirtual, "method_is_virtual", out var dmv) && ReferenceEquals(dmv, delLocal)))
                        { dagOk = false; break; }
                    }
                }
                if (!dagOk) break;

                foreach (var s in b.Successors) bfs.Enqueue(s);
            }

            if (!dagOk || exitBlock == null
                || !HasExitDelegateStores(exitBlock, delLocal, layout, out var invokeImplStore, out var extraArgStore))
                continue;

            // Verify extraArgVal is a constant executable code pointer.
            if (!IsExecutableImmediate(pe, extraArgStore!.Operands[1], definitions)) continue;

            // Step 4: Region isolation & zero-escape proof!
            var interior = new HashSet<Block> { altPtrBlk, checkDbgBlk, stdPtrBlk, storeBlock };
            interior.UnionWith(wbBlocks);
            interior.UnionWith(dagBlocks);

            var privateThrows = new HashSet<Block>();
            var sharedThrows = new HashSet<Block>();
            foreach (var tb in throwBlocks)
            {
                if (tb.Predecessors.All(p => p == entryBlock || interior.Contains(p)))
                    privateThrows.Add(tb);
                else
                    sharedThrows.Add(tb);
            }
            interior.UnionWith(privateThrows);

            // Single entry: every interior block's predecessors lie in {entryBlock} U interior.
            if (interior.Any(b => b.Predecessors.Any(p => p != entryBlock && !interior.Contains(p))))
                continue;

            // Single normal exit: every predecessor of exitBlock lies in {entryBlock} U interior.
            if (exitBlock.Predecessors.Any(p => p != entryBlock && !interior.Contains(p)))
                continue;

            // Collect interior-defined locals and verify none escape outside.
            var interiorDefs = new HashSet<LocalVariable>();
            for (var k = entryCutIndex; k < entryBlock.Instructions.Count; k++)
                if (entryBlock.Instructions[k].Destination is LocalVariable ed) interiorDefs.Add(ed);
            foreach (var b in interior)
                foreach (var ins in b.Instructions)
                    if (ins.Destination is LocalVariable id) interiorDefs.Add(id);

            // Check exitBlock phis: any phi only used by invokeImplStore/extraArgStore is dead;
            // any other phi must have identical non-interior inputs across all incoming edges.
            var deadExitPhis = new HashSet<IsilInstruction>();
            var invariantExitPhis = new List<(IsilInstruction Phi, IOperand Value)>();
            var exitPhisOk = true;
            foreach (var phi in exitBlock.Instructions.Where(i => i.OpCode == OpCode.Phi))
            {
                if (phi.Destination is not LocalVariable phiDest) { exitPhisOk = false; break; }
                var externalUsers = cfg.Instructions.Where(i => !ReferenceEquals(i, invokeImplStore) && !ReferenceEquals(i, extraArgStore)
                    && !interior.Contains(cfg.FindBlockByInstruction(i)!)
                    && DeadCodeEliminator.UsedLocals(i).Contains(phiDest)).ToArray();
                if (externalUsers.Length == 0)
                {
                    deadExitPhis.Add(phi);
                    interiorDefs.Add(phiDest);
                }
                else
                {
                    var firstVal = phi.Operands.ElementAtOrDefault(1);
                    if (firstVal == null || phi.Operands.Skip(1).Any(op => !MetadataValueProof.SameValue(op, firstVal, definitions))
                        || firstVal is LocalVariable fl && interiorDefs.Contains(fl))
                    { exitPhisOk = false; break; }
                    invariantExitPhis.Add((phi, firstVal));
                }
            }
            if (!exitPhisOk) continue;

            // Verify NO surviving instruction outside the excised region uses any local in interiorDefs.
            var escaped = false;
            foreach (var b in cfg.Blocks)
            {
                if (interior.Contains(b)) continue;
                var limit = b == entryBlock ? entryCutIndex : b.Instructions.Count;
                for (var k = 0; k < limit; k++)
                {
                    var ins = b.Instructions[k];
                    if (ReferenceEquals(ins, invokeImplStore) || ReferenceEquals(ins, extraArgStore) || deadExitPhis.Contains(ins))
                        continue;
                    if (b == exitBlock && ins.OpCode == OpCode.Phi) continue;
                    if (DeadCodeEliminator.UsedLocals(ins).Any(interiorDefs.Contains))
                    { escaped = true; break; }
                }
                if (escaped) break;
            }
            if (escaped) continue;

            // Step 5: Perform exact CFG rewrite into `CallVoid ctor, delLocal, targetVal, ctorMiArg` -> `Jump exitBlock`!
            var anchorIdx = entryBlock.Instructions[entryCutIndex].Index;
            entryBlock.Instructions.RemoveRange(entryCutIndex, entryBlock.Instructions.Count - entryCutIndex);
            entryBlock.Instructions.Add(new IsilInstruction(anchorIdx, OpCode.CallVoid, ctor, delLocal, targetStore.Operands[1], ctorMiArg));
            entryBlock.Instructions.Add(new IsilInstruction(anchorIdx, OpCode.Jump, exitBlock));

            foreach (var oldSucc in entryBlock.Successors.ToList())
                oldSucc.Predecessors.Remove(entryBlock);
            entryBlock.Successors.Clear();
            entryBlock.Successors.Add(exitBlock);
            entryBlock.CalculateBlockType();

            foreach (var st in sharedThrows)
            {
                for (var pIdx = st.Predecessors.Count - 1; pIdx >= 0; pIdx--)
                {
                    if (!interior.Contains(st.Predecessors[pIdx])) continue;
                    foreach (var phi in st.Instructions.Where(i => i.OpCode == OpCode.Phi))
                        if (pIdx + 1 < phi.Operands.Count) phi.RemoveOperandAt(pIdx + 1);
                    st.Predecessors.RemoveAt(pIdx);
                }
            }

            invokeImplStore!.OpCode = OpCode.Nop; invokeImplStore.SetOperands();
            extraArgStore.OpCode = OpCode.Nop; extraArgStore.SetOperands();
            foreach (var dpPhi in deadExitPhis) exitBlock.Instructions.Remove(dpPhi);
            foreach (var (invPhi, val) in invariantExitPhis)
            { invPhi.OpCode = OpCode.Move; invPhi.SetOperands(invPhi.Operands[0], val); }

            exitBlock.Predecessors.Clear();
            exitBlock.Predecessors.Add(entryBlock);
            exitBlock.CalculateBlockType();

            foreach (var rem in interior)
            {
                foreach (var s in rem.Successors) s.Predecessors.Remove(rem);
                foreach (var p in rem.Predecessors) p.Successors.Remove(rem);
                rem.Successors.Clear();
                rem.Predecessors.Clear();
                cfg.Blocks.Remove(rem);
            }

            return true;
        }

        return false;
    }

    private static bool MatchDelegateField(IOperand operand, int expectedOffset, string expectedName, out LocalVariable delLocal)
    {
        delLocal = null!;
        if (operand is FieldReference { Field.IsStatic: false } fr && fr.Offset == expectedOffset && fr.Field.Name == expectedName)
        { delLocal = fr.Local; return true; }
        if (operand is MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0, IsFloatingPoint: false, IsLocalStorage: false } mem
            && mem.Addend == expectedOffset && (mem.WidthBits is 0 or 64 or 8))
        { delLocal = b; return true; }
        return false;
    }

    private static IsilInstruction? FindMethodInfoOffsetLoad(Block block, long offset, out LocalVariable? miLocal)
    {
        miLocal = null;
        foreach (var ins in block.Instructions)
        {
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0, IsLocalStorage: false } m] }
                && m.Addend == offset && (m.WidthBits is 0 or 64))
            { miLocal = b; return ins; }
        }
        return null;
    }

    private static int FindEntryCutIndex(Block entryBlock, LocalVariable miLocal, Block stdPtrBlk, ISILControlFlowGraph cfg, Dictionary<LocalVariable, IsilInstruction> definitions)
    {
        if (entryBlock.Successors.Count != 2 || entryBlock.Instructions.Count < 3) return -1;
        var last = entryBlock.Instructions[^1];
        if (last.OpCode != OpCode.ConditionalJump) return -1;
        var target = last.Operands[0] switch { Block b => b, IsilInstruction ins => cfg.FindBlockByInstruction(ins), _ => null };
        if (target == null || !entryBlock.Successors.Contains(target)) return -1;

        for (var i = entryBlock.Instructions.Count - 2; i >= 0; i--)
        {
            var ins = entryBlock.Instructions[i];
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable flagByte, MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0, Addend: 0x53, WidthBits: 8 }] }
                && MetadataValueProof.SameValue(b, miLocal, definitions))
            {
                // Verify an IntegerTestFlag on flagByte with mask 2 follows before the jump.
                for (var j = i + 1; j < entryBlock.Instructions.Count - 1; j++)
                {
                    if (entryBlock.Instructions[j] is { OpCode: OpCode.IntegerTestFlag, Operands: [_, LocalVariable tf, Immediate { Value: 2 }, Immediate { Value: 8 }, Immediate { Value: 0 }] }
                        && ReferenceEquals(tf, flagByte))
                        return i;
                }
            }
        }
        return -1;
    }

    private static bool ContainsMethodInfoRead(Block block, LocalVariable miLocal, long offset) =>
        block.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable b, Index: null, Scale: 0 } m] }
            && m.Addend == offset && ReferenceEquals(b, miLocal));

    private static bool HasExitDelegateStores(Block block, LocalVariable delLocal, DelegateLayout layout,
        out IsilInstruction? invokeImplStore, out IsilInstruction? extraArgStore)
    {
        invokeImplStore = null;
        extraArgStore = null;
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode != OpCode.Move || ins.Operands.Count != 2) continue;
            if (invokeImplStore == null && MatchDelegateField(ins.Operands[0], layout.InvokeImpl, "invoke_impl", out var d1) && ReferenceEquals(d1, delLocal))
                invokeImplStore = ins;
            else if (extraArgStore == null && MatchDelegateField(ins.Operands[0], layout.ExtraArg, "extra_arg", out var d2) && ReferenceEquals(d2, delLocal))
                extraArgStore = ins;
        }
        return invokeImplStore != null && extraArgStore != null;
    }

    private static bool IsExecutableImmediate(PE pe, IOperand operand, Dictionary<LocalVariable, IsilInstruction> definitions)
    {
        var origin = MetadataValueProof.Origin(operand, definitions);
        return origin is Immediate { UnsignedValue: not 0 } imm && pe.TryReadReadOnlyExecutableBytes(imm.UnsignedValue, 1, out _);
    }

    private static bool IsNullThisThrowBlock(Block block, ApplicationAnalysisContext app, Dictionary<LocalVariable, IsilInstruction> definitions)
    {
        var sawThrowOrCall = false;
        var sawMessage = false;
        foreach (var ins in block.Instructions)
        {
            if (ins.OpCode is OpCode.Nop or OpCode.Interrupt or OpCode.Return) continue;
            if (ins.OpCode == OpCode.Throw) { sawThrowOrCall = true; continue; }
            if (ins is { OpCode: OpCode.NewException, Operands: [_, MethodAnalysisContext { DeclaringType.FullName: "System.ArgumentException" }, StringLiteral { Value: NullThisMessage }] })
            { sawMessage = true; sawThrowOrCall = true; continue; }
            if (ins.IsCall)
            {
                sawThrowOrCall = true;
                foreach (var op in ins.Operands.Skip(1))
                {
                    if (op is StringLiteral { Value: NullThisMessage }) sawMessage = true;
                    else if (MetadataValueProof.Origin(op, definitions) is Immediate { UnsignedValue: not 0 } imm
                        && ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(app, imm.UnsignedValue, 128) == NullThisMessage)
                        sawMessage = true;
                }
                continue;
            }
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or Immediate or StringLiteral] }) continue;
            return false;
        }
        return sawThrowOrCall && sawMessage;
    }
}
