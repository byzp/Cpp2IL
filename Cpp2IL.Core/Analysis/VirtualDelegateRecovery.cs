using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Resolves virtual delegate constructor calls (`new Del(target.VirtualMethod)`) where IL2CPP
// loaded `klass = [target]` and `methodInfo = [klass + VTableOffset + slot * 2 * ptrSize + ptrSize]`
// and passed that `MethodInfo*` to `Delegate..ctor(del, target, methodInfo)`.
// Marks the constructor call with `IsVirtualDelegateMethod = true` and the vtable slot load with
// `IsRuntimeDispatchLookup = true` so `IlGenerator` emits `dup; ldvirtftn` and
// `RemoveUnusedVirtualDispatchLookups` cleans up the dead vtable lookup loads.
internal static class VirtualDelegateRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var ptrBits = pointerSize * 8;
        var vtableOffset = pointerSize == 8 ? MetadataResolver.VTableOffset64 : MetadataResolver.VTableOffset32;
        var invokeDataSize = 2L * pointerSize;

        var definitions = MetadataValueProof.Definitions(cfg.Instructions);
        var homes = new Dictionary<Instruction, Block>();
        foreach (var block in cfg.Blocks)
            foreach (var ins in block.Instructions)
                homes[ins] = block;
        var dominators = new DominatorInfo(cfg);

        bool Dominates(Instruction producer, Instruction consumer)
        {
            if (!homes.TryGetValue(producer, out var pb) || !homes.TryGetValue(consumer, out var cb)) return false;
            return pb == cb
                ? pb.Instructions.IndexOf(producer) < cb.Instructions.IndexOf(consumer)
                : dominators.Dominates(pb, cb);
        }

        LocalVariable CopyOrigin(LocalVariable local)
        {
            var seen = new HashSet<LocalVariable>();
            while (seen.Add(local) && definitions.TryGetValue(local, out var def)
                && def is { OpCode: OpCode.Move, Operands: [_, LocalVariable src] })
                local = src;
            return local;
        }

        var changed = false;
        foreach (var call in cfg.Instructions)
        {
            if (call.OpCode is not (OpCode.Call or OpCode.CallVoid) || call.IsVirtualCall || call.IsVirtualDelegateMethod
                || call.HasNativeReturnBuffer || call.Operands.Count == 0
                || call.Operands[0] is not MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters.Count: 2, DeclaringType.IsDelegate: true } ctor
                || ctor.Parameters[0].ParameterType.FullName != "System.Object"
                || ctor.Parameters[1].ParameterType.FullName != "System.IntPtr")
                continue;

            var receiverIdx = call.OpCode == OpCode.CallVoid ? 1 : 2;
            if (call.Operands.Count < receiverIdx + 3) continue;
            if (call.OpCode == OpCode.Call && call.Operands[1] is LocalVariable callResult
                && cfg.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(callResult)))
                continue;

            if (call.Operands[receiverIdx + 1] is not LocalVariable { Type: { IsValueType: false } } targetLocal)
                continue;
            if (call.Operands[receiverIdx + 2] is not LocalVariable miLocal)
                continue;

            // 1. Trace dominating Move chain from miLocal to the vtable MethodInfo* load.
            Instruction? miLoadDef = null;
            MemoryOperand miMem = default;
            var curMi = miLocal;
            var curConsumer = call;
            var seenMi = new HashSet<LocalVariable>();
            while (seenMi.Add(curMi) && definitions.TryGetValue(curMi, out var def) && Dominates(def, curConsumer))
            {
                if (def is { OpCode: OpCode.Move, Operands: [_, LocalVariable nextMi] })
                { curMi = nextMi; curConsumer = def; continue; }
                if (def is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable, Index: null, Scale: 0,
                        IsFloatingPoint: false, SignExtend: false, ClearUpper32: false, IsLocalStorage: false } m] }
                    && (m.WidthBits == 0 || m.WidthBits == ptrBits))
                { miLoadDef = def; miMem = m; }
                break;
            }
            if (miLoadDef == null || miMem.Base is not LocalVariable klassLocal) continue;

            var relOffset = miMem.Addend - vtableOffset;
            if (relOffset < 0 || relOffset % invokeDataSize != pointerSize) continue;
            var slot = (int)(relOffset / invokeDataSize);

            // 2. Trace dominating Move chain from klassLocal to [origReceiver + 0].
            Instruction? klassLoadDef = null;
            LocalVariable? origReceiver = null;
            var curKlass = klassLocal;
            var curKlassConsumer = miLoadDef;
            var seenK = new HashSet<LocalVariable>();
            while (seenK.Add(curKlass) && definitions.TryGetValue(curKlass, out var kDef) && Dominates(kDef, curKlassConsumer))
            {
                if (kDef is { OpCode: OpCode.Move, Operands: [_, LocalVariable nextK] })
                { curKlass = nextK; curKlassConsumer = kDef; continue; }
                if (kDef is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: LocalVariable recv, Index: null, Scale: 0, Addend: 0,
                        IsFloatingPoint: false, SignExtend: false, ClearUpper32: false, IsLocalStorage: false } kMem] }
                    && (kMem.WidthBits == 0 || kMem.WidthBits == ptrBits))
                { klassLoadDef = kDef; origReceiver = recv; }
                break;
            }
            if (klassLoadDef == null || origReceiver == null) continue;

            // 3. Same-receiver proof.
            if (!ReferenceEquals(CopyOrigin(origReceiver), CopyOrigin(targetLocal))) continue;

            var receiverType = (klassLocal.Type as RuntimeClassTypeAnalysisContext)?.RepresentedType ?? origReceiver.Type;
            if (receiverType == null || receiverType.IsValueType || receiverType.IsInterface
                || receiverType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext or GenericParameterTypeAnalysisContext
                    or SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext
                    or RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
                    or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                    or StaticFieldStorageTypeAnalysisContext)
                continue;

            var resolved = MetadataResolver.ResolveVTableSlot(method.AppContext, receiverType, slot);
            if (resolved == null || resolved.IsStatic || !resolved.IsVirtual || resolved.GenericParameters.Count != 0
                || resolved.DeclaringType == null || resolved.DeclaringType.IsValueType
                || !MetadataValueProof.IsClosedClassToken(resolved.DeclaringType)
                || resolved is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }
                || !NativeMethodInfoDispatchRecovery.Compatible(targetLocal, resolved.DeclaringType))
                continue;

            var assembly = resolved.DeclaringType.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
            if (assembly == null) continue;

            call.SetOperand(receiverIdx + 2, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            call.IsVirtualDelegateMethod = true;
            miLoadDef.IsRuntimeDispatchLookup = true;
            changed = true;
        }

        return changed;
    }
}
