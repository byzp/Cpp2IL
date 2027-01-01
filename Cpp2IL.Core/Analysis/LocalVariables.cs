using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

public static class LocalVariables
{
    public static int MaxTypePropagationLoopCount = 5000;

    private const long StaticFieldsOffset64 = 0xB8;
    private const long StaticFieldsOffset32 = 0x5C;

    public static void CreateAll(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;

        // Get all registers
        var registers = new List<Register>();
        foreach (var instruction in instructions)
            registers.AddRange(GetRegisters(instruction));

        // Remove duplicates
        registers = registers.Distinct().ToList();

        // Map those to locals
        var locals = new Dictionary<Register, LocalVariable>();
        for (var i = 0; i < registers.Count; i++)
        {
            var register = registers[i];
            var local = new LocalVariable($"v{i}", register);
            if (register.LocalStorageSizeBytes > 0) local.Type = method.AppContext.SystemTypes.SystemInt64Type;
            if (method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey) is { } storageTypes
                && storageTypes.TryGetValue(register.Name, out var storageType)) local.Type = storageType;
            locals.Add(register, local);
        }

        // Replace registers with locals
        foreach (var instruction in instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is Register register)
                    instruction.SetOperand(i, locals[register]);

                if (operand is AddressOf { Target: Register addressed })
                    instruction.SetOperand(i, new AddressOf(locals[addressed]));

                var nested = operand is AddressOf address ? address.Target : operand;
                if (nested is MemoryOperand memory)
                {
                    if (memory.Base != null)
                    {
                        var baseRegister = (Register)memory.Base;
                        memory.Base = locals[baseRegister];
                    }

                    if (memory.Index != null)
                    {
                        var index = (Register)memory.Index;
                        memory.Index = locals[index];
                    }

                    instruction.SetOperand(i, operand is AddressOf ? new AddressOf(memory) : memory);
                }
            }
        }

        method.Locals = locals.Select(kv => kv.Value).ToList();

        // Return local names
        var retValIndex = 0;
        foreach (var instruction in instructions)
        {
            if (instruction is not { OpCode: OpCode.Return, Operands: [LocalVariable returnLocal] }) continue;

            returnLocal.Name = $"returnVal{retValIndex + 1}";
            returnLocal.IsReturn = true;
            retValIndex++;
        }

        // Add parameter names
        var paramLocals = new List<LocalVariable>();

        var operandOffset = method.IsStatic ? 0 : 1; // 'this'

        // 'this' param
        if (!method.IsStatic && method.Locals.Count > 0 && method.ParameterOperands.Count > 0)
        {
            var thisOperand = (Register)method.ParameterOperands[0];
            var thisLocal = method.Locals.FirstOrDefault(l => l.Register.Number == thisOperand.Number && l.Register.Version == -1);

            if (thisLocal != null)
            {
                thisLocal.Name = "this";
                thisLocal.IsThis = true;
                paramLocals.Add(thisLocal);
            }
            // A method that never reads its incoming receiver has no SSA
            // version -1 local for it. This is a valid unused argument.
        }

        // Check if method has MethodInfo*
        var hasMethodInfo = (method.ParameterOperands.Count - operandOffset) > method.Parameters.Count;
        var methodInfoIndex = method.ParameterOperands.Count - 1;

        // Add normal parameter names
        for (var i = 0; i < method.Parameters.Count; i++)
        {
            var operandIndex = i + operandOffset;
            if (hasMethodInfo && operandIndex == methodInfoIndex)
                break; // Skip MethodInfo*

            if (operandIndex >= method.ParameterOperands.Count)
                break;

            if (method.ParameterOperands[operandIndex] is not Register reg)
                continue;

            var local = method.Locals.FirstOrDefault(l => l.Register.Number == reg.Number && l.Register.Version == -1);
            if (local == null)
                continue;

            local.Name = method.Parameters[i].ParameterName;
            local.ParameterIndex = i;
            paramLocals.Add(local);
        }

        // Add MethodInfo*
        if (hasMethodInfo)
        {
            var methodInfoOperand = (Register)method.ParameterOperands[methodInfoIndex];
            var methodInfoLocal = method.Locals.FirstOrDefault(l => l.Register.Number == methodInfoOperand.Number && l.Register.Version == -1);

            if (methodInfoLocal != null)
            {
                methodInfoLocal.Name = "methodInfo";
                methodInfoLocal.IsMethodInfo = true;
                paramLocals.Add(methodInfoLocal);
            }
        }

        method.ParameterLocals = paramLocals;

        // the hidden return buffer takes the first argument register. we type it as the return
        // type so stores into it resolve to fields
        if (method.AppContext.Binary.PointerSizeBytes == 8
            && method.AppContext.InstructionSet.CallingConventionResolver?.HiddenReturnBufferRegister(method) is { } bufferRegister
            && method.Locals.FirstOrDefault(l => l.Register.Number == bufferRegister.Number && l.Register.Version == -1) is { } bufferLocal)
        {
            bufferLocal.Name = "returnBuffer";
            bufferLocal.Type = method.ReturnType;
        }
    }

    public static void RemoveUnused(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var usedLocals = new HashSet<LocalVariable>();

        foreach (var block in cfg.Blocks)
        {
            var instructions = block.Instructions;
            for (var i = 0; i < instructions.Count; i++)
                instructions[i].ForEachAllLocal(usedLocals, static (local, set) => set.Add(local));
        }

        method.Locals.RemoveAll(x => !usedLocals.Contains(x));
    }

    private static List<Register> GetRegisters(Instruction instruction)
    {
        var registers = new List<Register>();

        foreach (var operand in instruction.Operands)
        {
            if (operand is AddressOf { Target: Register addressed })
            {
                if (!registers.Contains(addressed))
                    registers.Add(addressed);
            }

            if (operand is Register register)
            {
                if (!registers.Contains(register))
                    registers.Add(register);
            }

            if ((operand is AddressOf address ? address.Target : operand) is MemoryOperand memory)
            {
                if (memory.Base != null)
                {
                    var baseRegister = (Register)memory.Base;
                    if (!registers.Contains(baseRegister))
                        registers.Add(baseRegister);
                }

                if (memory.Index != null)
                {
                    var index = (Register)memory.Index;
                    if (!registers.Contains(index))
                        registers.Add(index);
                }
            }
        }

        return registers;
    }

    /// <summary>
    /// Resolves field accesses and propagates types together, to a fixpoint, while the method is
    /// still in SSA form (every local has a single, version-stable definition).
    ///
    /// The two are mutually enabling and so cannot be ordered as separate passes: a typed base lets
    /// <see cref="MetadataResolver.ResolveFieldOffsets"/> turn <c>[base + offset]</c> into a
    /// <see cref="FieldReference"/>, a resolved field load types its result with the field's type,
    /// and that result is in turn the base of the next access (directly, or after flowing through
    /// moves/phis). Both steps are monotonic - each only ever resolves an operand or fills a
    /// previously-unknown type - so the loop converges.
    /// </summary>
    public static void ResolveTypesAndFields(MethodAnalysisContext method)
    {
        // Seed types from fixed ground truth - the method's own signature, and type-metadata global
        // loads. Applied once up front and, being applied first, they win over anything inferred later.
        PropagateFromReturn(method);
        PropagateFromParameters(method);
        SeedRuntimeClassTypes(method);
        ObjectAllocationRecovery.ResolveKnownTypes(method);
        SeedNewobjResults(method);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.NewException, Operands: [LocalVariable exception, MethodAnalysisContext constructor, ..] })
                exception.Type = constructor.DeclaringType;
        SeedMethodInfoTypes(method);
        SeedComparisonResults(method);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.GetType or OpCode.GetElementType, Destination: LocalVariable reflected })
                reflected.Type = method.AppContext.SystemTypes.SystemTypeType;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.IsInst, Operands: [LocalVariable result, TypeAnalysisContext target, _] })
                result.Type = KeyFunctionRecovery.IsInstResultType(target, method.AppContext);
            else if (instruction is { OpCode: OpCode.CastClass, Operands: [LocalVariable castResult, TypeAnalysisContext castTarget, _] })
                castResult.Type = castTarget is GenericParameterTypeAnalysisContext ? castTarget : KeyFunctionRecovery.IsInstResultType(castTarget, method.AppContext);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.UnboxAny, Operands: [LocalVariable unboxed, TypeAnalysisContext targetValue, _] })
                unboxed.Type = targetValue;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.DynamicIsInst, Destination: LocalVariable dynamicResult })
                dynamicResult.Type = method.AppContext.SystemTypes.SystemObjectType;
        CompareExchangeRecovery.ResolveResultTypes(method);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.AtomicOr, Operands: [LocalVariable updated, _, _, Immediate width] })
                updated.Type = width.Value == 32 ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type;
        var seedZeroConstants = FindZeroConstantLocals(method.ControlFlowGraph!);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.IntegerInsert or OpCode.IntegerExtract, Destination: LocalVariable integer }
                && !(instruction is { OpCode: OpCode.IntegerInsert, Operands: [_, _, Immediate { Value: 0 }, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })
                && !(instruction is { OpCode: OpCode.IntegerInsert, Operands: [_, _, LocalVariable zSrc, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] } && seedZeroConstants.Contains(zSrc)))
                integer.Type = method.AppContext.SystemTypes.SystemInt64Type;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.Int32ToFloatSingle, Destination: LocalVariable convertedSingle })
                convertedSingle.Type = method.AppContext.SystemTypes.SystemSingleType;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.IntegerToFloat or OpCode.FloatConvert,
                Operands: [LocalVariable convertedFloat, _, _, Immediate precision] })
            {
                convertedFloat.Type = precision.Value == 32 ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
            }
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.FloatArithmetic, Operands: [LocalVariable arithmeticFloat, _, _, _, Immediate precision] })
                arithmeticFloat.Type = precision.Value == 32 ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.FloatSqrt, Operands: [LocalVariable sqrtFloat, _, Immediate sqrtPrecision] })
                sqrtFloat.Type = sqrtPrecision.Value == 32 ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.PackFloat32Pair, Destination: LocalVariable pair })
                pair.Type = method.AppContext.SystemTypes.SystemDoubleType;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.FloatExtract, Destination: LocalVariable scalarLane })
                scalarLane.Type = method.AppContext.SystemTypes.SystemSingleType;
        // A scalar floating load carries its physical precision even when a
        // later native bit store targets integer storage. Letting that store
        // infer the load's type would turn MOVSD into a numeric conversion.
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable floating,
                MemoryOperand { IsFloatingPoint: true, WidthBits: 32 or 64 } memory] })
                floating.Type = memory.WidthBits == 32 ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.FloatBitwise, Operands: [LocalVariable bits, _, _, _, Immediate precision] })
                bits.Type = precision.Value == 32 ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
        var conversionDefinitions = method.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.FloatToInteger)
            ? MetadataValueProof.Definitions(method.ControlFlowGraph.Instructions) : new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.FloatToInteger, Operands: [LocalVariable converted, var input, Immediate precision, _] })
            {
                converted.Type = method.AppContext.SystemTypes.SystemInt64Type;
                if (input is LocalVariable { Type: null } scalar && !HasWideProducer(scalar, new HashSet<LocalVariable>()))
                    scalar.Type = precision.Value == 32 ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
            }
        SeedFloatLiterals(method);

        bool HasWideProducer(LocalVariable local, HashSet<LocalVariable> visited)
        {
            if (!visited.Add(local) || !conversionDefinitions.TryGetValue(local, out var definition)) return false;
            return definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { WidthBits: 128 }] }
                || definition is { OpCode: OpCode.Move, Operands: [_, FieldReference field] }
                    && field.Field.FieldType.IsValueType && Utils.TypeSizes.UnboxedSize(field.Field.FieldType, method.AppContext.Binary.PointerSizeBytes) == 16
                || definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] } && HasWideProducer(copied, visited);
        }

        // Everywhere there's a CallVoid after a Newobj, we can resolve the constructor call.
        MetadataResolver.ResolveConstructorCalls(method);

        // Everything else is mutually enabling and so runs to a fixpoint: a typed receiver lets an
        // ambiguous call resolve, a resolved call types its return value and arguments, a typed base
        // lets a field offset resolve, a field load types its result, and any of those can be the
        // receiver/base of the next step. Every pass is monotonic - it only resolves an operand or
        // fills a previously-unknown type. Resolved call returns may refine a broad
        // use-site constraint once; their structural signature then stays stable.
        var singleDefLocals = new HashSet<LocalVariable>(
            method.ControlFlowGraph!.Instructions
                .Where(i => i.Destination is LocalVariable)
                .GroupBy(i => (LocalVariable)i.Destination!)
                .Where(g => g.Count() == 1)
                .Select(g => g.Key));

        var loopCount = 0;

        for (var phase = 0; phase < 2; phase++)
        {
            var deferWide = phase == 0;
            var changed = true;

            while (changed)
            {
                if (MaxTypePropagationLoopCount != -1 && ++loopCount > MaxTypePropagationLoopCount)
                    throw new DecompilerException($"Type and field resolution not settling! (looped {MaxTypePropagationLoopCount} times)");

                changed = false;
                changed |= KeyFunctionRecovery.RecoverDynamicTypeObjects(method);
                changed |= NativeMethodInfoDispatchRecovery.Run(method);
                changed |= MetadataResolver.ResolveCallsViaMethodInfo(method);
                changed |= MetadataResolver.ResolveAmbiguousCalls(method);
                changed |= MetadataResolver.ResolveVirtualCalls(method);
                changed |= NativeFramedCloneRecovery.Run(method);
                changed |= NativeInterfaceCallRecovery.Run(method);
                changed |= NativeReferenceValueCopies.Run(method);
                changed |= StructArrayFieldRecovery.Run(method);
                changed |= NativeCollectionEnumeratorInitialization.Run(method);
                changed |= NativeGenericCurrentReads.Run(method);
                if (deferWide) EliminateDeadPrivateStorageStores(method, onlyProvenReturnBuffers: true);
                changed |= MetadataResolver.ResolveFieldOffsets(method, deferWideStructChunks: deferWide);
                changed |= NativeSpanDataRecovery.Run(method);
                changed |= NativeListEnumeratorRecovery.Run(method);
                changed |= CompareExchangeRecovery.ResolveResultTypes(method);
                changed |= RgctxResolver.Run(method);
                changed |= PropagateStaticFieldStorage(method);
                changed |= TypeAddressedLocals(method);
                changed |= TypeAddressedLocalsFromIndirectStores(method);
                changed |= PropagateFromCallParameters(method);
                changed |= PropagateTypesOnce(method, singleDefLocals);
                changed |= DynamicArrayTypeTestRecovery.Run(method);
            }

            if (phase == 0)
                EliminateDeadPrivateStorageStores(method);
        }
    }

    // Eliminates dead byte-overwritten MemoryOperand stores to private IsStorage stack locals
    // (e.g. partial 44B RaycastHit writes unconditionally overwritten across all bytes before any
    // read or AddressOf escape) so dead wide chunks do not survive into strict field resolution.
    private static void EliminateDeadPrivateStorageStores(MethodAnalysisContext method, bool onlyProvenReturnBuffers = false)
    {
        var cfg = method.ControlFlowGraph;
        if (cfg == null) return;
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        var candidates = new Dictionary<LocalVariable, int>();
        var privateBuffers = new Dictionary<LocalVariable, bool>();
        foreach (var ins in cfg.Instructions)
        {
            if (ins is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable dst, Index: null, Scale: 0,
                    WidthBits: 8 or 16 or 32 or 64 or 128 } mem, _] }
                && dst.Register.IsStorage && !mem.IsLocalStorage && dst.Type is { IsValueType: true, IsEnumType: false } vt)
            {
                if (!privateBuffers.TryGetValue(dst, out var privateBuffer))
                    privateBuffers[dst] = privateBuffer = NativeStackReturnBuffers.IsUnescapedPrivateBuffer(method, dst);
                if (onlyProvenReturnBuffers && !privateBuffer) continue;
                if (mem.WidthBits != 128 && !privateBuffer) continue;
                var sz = privateBuffer ? TypeSizes.UnboxedSizeInCaller(vt, ptrSize, method) : TypeSizes.UnboxedSize(vt, ptrSize);
                if (sz is > 8 and <= 256 && (privateBuffer || sz > 16)) candidates[dst] = checked((int)sz);
            }
        }
        if (candidates.Count == 0) return;

        foreach (var kv in candidates)
        {
            var local = kv.Key;
            var size = kv.Value;

            // Backward byte-liveness over [0..size): live[b] == true means byte b may be read or
            // observed via AddressOf before being overwritten.
            var blockIns = cfg.Blocks.ToDictionary(b => b, _ => new bool[size]);
            var queue = new Queue<Graphs.Block>(cfg.Blocks);
            var queued = new HashSet<Graphs.Block>(cfg.Blocks);
            var visits = 0;

            while (queue.Count > 0)
            {
                if (++visits > 100000) goto nextLocal;
                var blk = queue.Dequeue();
                queued.Remove(blk);

                var live = new bool[size];
                foreach (var succ in blk.Successors)
                {
                    var sIn = blockIns[succ];
                    for (var b = 0; b < size; b++) live[b] |= sIn[b];
                }

                for (var i = blk.Instructions.Count - 1; i >= 0; i--)
                    StepBackward(blk.Instructions[i], local, size, live);

                var existing = blockIns[blk];
                var same = true;
                for (var b = 0; b < size; b++)
                    if (existing[b] != live[b]) { same = false; break; }
                if (same) continue;
                blockIns[blk] = live;
                foreach (var pred in blk.Predecessors)
                    if (queued.Add(pred)) queue.Enqueue(pred);
            }

            foreach (var blk in cfg.Blocks)
            {
                var live = new bool[size];
                foreach (var succ in blk.Successors)
                {
                    var sIn = blockIns[succ];
                    for (var b = 0; b < size; b++) live[b] |= sIn[b];
                }

                for (var i = blk.Instructions.Count - 1; i >= 0; i--)
                {
                    var ins = blk.Instructions[i];
                    if (ins is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable mb, Index: null, Scale: 0 } mm, var src] }
                        && ReferenceEquals(mb, local) && !DeadCodeEliminator.MayFault(src))
                    {
                        var w = System.Math.Max(1, mm.WidthBits / 8);
                        if (mm.Addend >= 0 && mm.Addend + w <= size)
                        {
                            var anyLive = false;
                            for (var b = (int)mm.Addend; b < (int)(mm.Addend + w); b++)
                                if (live[b]) { anyLive = true; break; }
                            if (!anyLive)
                            {
                                ins.OpCode = OpCode.Nop;
                                ins.SetOperands();
                                continue;
                            }
                        }
                    }
                    StepBackward(ins, local, size, live);
                }
            }
            nextLocal:;
        }

        static void StepBackward(Instruction ins, LocalVariable target, int size, bool[] live)
        {
            if (ins.OpCode == OpCode.Nop) return;
            // Strong kill on exact MemoryOperand / FieldReference write to `target`.
            if (ins.OpCode == OpCode.Move && ins.Operands.Count >= 2)
            {
                if (ins.Operands[0] is MemoryOperand { Base: LocalVariable wb, Index: null, Scale: 0 } wm && ReferenceEquals(wb, target))
                {
                    var w = System.Math.Max(1, wm.WidthBits / 8);
                    if (wm.Addend >= 0 && wm.Addend + w <= size)
                        for (var b = (int)wm.Addend; b < (int)(wm.Addend + w); b++) live[b] = false;
                }
                else if (ReferenceEquals(ins.Operands[0], target))
                {
                    for (var b = 0; b < size; b++) live[b] = false;
                }
                else if (ins.Operands[0] is FieldReference { Field.IsStatic: false } wf && ReferenceEquals(wf.Local, target))
                {
                    var fw = NativeScalarValueLayout.Width(wf.Field.FieldType) ?? (wf.Field is NativeFieldSpanAnalysisContext ? 8 : 0);
                    if (fw > 0 && wf.Offset >= 0 && wf.Offset + fw <= size)
                        for (var b = wf.Offset; b < wf.Offset + fw; b++) live[b] = false;
                }
            }

            // Any read, AddressOf, or non-Move reference to `target` marks its bytes live.
            for (var oi = 0; oi < ins.Operands.Count; oi++)
            {
                if (oi == 0 && ins.OpCode == OpCode.Move) continue;
                var op = ins.Operands[oi];
                if (op is MemoryOperand { Base: LocalVariable rb, Index: null, Scale: 0 } rm && ReferenceEquals(rb, target))
                {
                    var w = System.Math.Max(1, rm.WidthBits / 8);
                    var lo = (int)System.Math.Max(0, rm.Addend);
                    var hi = (int)System.Math.Min(size, rm.Addend + w);
                    for (var b = lo; b < hi; b++) live[b] = true;
                }
                else if (op is FieldReference { Field.IsStatic: false } rf && ReferenceEquals(rf.Local, target))
                {
                    for (var b = 0; b < size; b++) live[b] = true;
                }
                else if (op is AddressOf a && DeadCodeEliminator.UsedLocals(ins).Contains(target))
                {
                    for (var b = 0; b < size; b++) live[b] = true;
                }
                else if (ReferenceEquals(op, target))
                {
                    for (var b = 0; b < size; b++) live[b] = true;
                }
            }
        }
    }

    // A type-metadata global load (Move local, typeof(T)) puts the runtime class pointer for T into
    // the local - an Il2CppClass*, not an instance of T. That is known exactly from the instruction,
    // so it is seeded as ground truth (overriding any prior guess) before the inference fixpoint,
    // rather than letting a monotonic pass first mistype the local as T itself.
    private static void SeedRuntimeClassTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is TypeAnalysisContext type and not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext))
                destination.Type = type is RuntimeTypeMetadataAnalysisContext or RuntimeClassTypeAnalysisContext
                    or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
                    ? type : new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly);
        }
    }

    private static void SeedNewobjResults(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is not (OpCode.Newobj or OpCode.NewArr) || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination && InstantiatedType(instruction.Operands[1]) is { } type)
                destination.Type = type;
        }
    }

    private static TypeAnalysisContext? InstantiatedType(IOperand classOperand) =>
        classOperand switch
        {
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
            RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
            RuntimeTypeMetadataAnalysisContext => null,
            TypeAnalysisContext type => type, //not sure this is actually valid but for completeness
            _ => null,
        };

    // A method/field-metadata global load (Move local, methodof(M) / fieldof(F)) puts a MethodInfo*
    // or FieldInfo* into the local. MetadataResolver already resolved the address to a context naming
    // the member; that same context is the local's type (a runtime handle, recoverable via its
    // RepresentedMethod/RepresentedField).
    private static void SeedMethodInfoTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
                destination.Type = (TypeAnalysisContext)instruction.Operands[1];
        }
    }

    // A comparison (CheckEqual, CheckLess, ...) writes a 0/1 result into its destination, so that local
    // is a System.Boolean regardless of what the compared operands are.
    private static void SeedComparisonResults(MethodAnalysisContext method)
    {
        var booleanType = method.AppContext.SystemTypes.SystemBooleanType;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is < OpCode.CheckEqual or > OpCode.FloatCompareFlag)
                continue;

            if (instruction.Destination is LocalVariable destination)
                destination.Type = booleanType;
        }
    }
    
    //Handles typing of locals for ref/out params. Returns whether anything new was typed
    public static bool TypeAddressedLocals(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext calledMethod)
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

            // the receiver of a value type's instance method is a pointer to the value
            if (!calledMethod.IsStatic && firstArg < instruction.Operands.Count
                && instruction.Operands[firstArg] is AddressOf { Target: LocalVariable receiver }
                && calledMethod.DeclaringType is { IsValueType: true } declaringType)
                changed |= SetTypeIfUnknown(receiver, declaringType);

            var paramOffset = firstArg + (calledMethod.IsStatic ? 0 : 1);

            for (var i = paramOffset; i < instruction.Operands.Count; i++)
            {
                var parameterIndex = i - paramOffset;
                if (parameterIndex > calledMethod.Parameters.Count - 1) // Probably MethodInfo*
                    continue;

                if (instruction.Operands[i] is AddressOf { Target: LocalVariable referenced }
                    && calledMethod.Parameters[parameterIndex].ParameterType is ByRefTypeAnalysisContext { ElementType: { } referencedType })
                    changed |= SetTypeIfUnknown(referenced, referencedType);
            }
        }

        return changed;
    }

    // Fills in a local's type only when it is currently unknown, keeping propagation monotonic (a
    // type, once set, is never changed) so the fixpoint terminates. Returns whether it set anything.
    private static bool SetTypeIfUnknown(LocalVariable local, TypeAnalysisContext? type)
    {
        if (type == null || local.Type != null)
            return false;

        local.Type = type;
        return true;
    }

    private static bool PropagateStaticFieldStorage(MethodAnalysisContext method)
    {
        var staticFieldsOffset = Il2CppRuntimeOffsets.ClassStaticFields(method.AppContext);
        var changed = false;

        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination || destination.Type is StaticFieldStorageTypeAnalysisContext)
                continue;

            if (instruction.Operands[1] is not MemoryOperand { Index: null, Scale: 0 } memory || memory.Addend != staticFieldsOffset)
                continue;

            if (memory.Base is not LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var owner } })
                continue;

            destination.Type = new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly);
            changed = true;
        }

        return changed;
    }

    private static HashSet<LocalVariable> FindZeroConstantLocals(Graphs.ISILControlFlowGraph cfg)
    {
        var defCounts = new Dictionary<LocalVariable, int>();
        var addressTakenOrMutated = new HashSet<LocalVariable>();
        foreach (var ins in cfg.Instructions)
        {
            if (ins.Destination is LocalVariable dst)
                defCounts[dst] = defCounts.TryGetValue(dst, out var c) ? c + 1 : 1;
            if (ins.OpCode == OpCode.Move && ins.Operands.Count > 0
                && ins.Operands[0] is MemoryOperand { IsLocalStorage: true, Base: LocalVariable storageDst })
                addressTakenOrMutated.Add(storageDst);
            foreach (var op in ins.Operands)
            {
                if (op is AddressOf { Target: LocalVariable addrLv })
                    addressTakenOrMutated.Add(addrLv);
                else if (op is AddressOf { Target: FieldReference { Local: LocalVariable fieldLv } })
                    addressTakenOrMutated.Add(fieldLv);
                else if (op is AddressOf { Target: MemoryOperand { Base: LocalVariable memLv } })
                    addressTakenOrMutated.Add(memLv);
            }
        }

        var zeros = new HashSet<LocalVariable>();
        var more = true;
        while (more)
        {
            more = false;
            foreach (var ins in cfg.Instructions)
            {
                if (ins.Destination is not LocalVariable zLocal || defCounts[zLocal] != 1 || zeros.Contains(zLocal)
                    || zLocal.IsThis || zLocal.ParameterIndex != null || zLocal.Register.IsStorage
                    || addressTakenOrMutated.Contains(zLocal))
                    continue;
                if (ins is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 } or VectorZeroLiteral] }
                    || (ins is { OpCode: OpCode.Move, Operands: [_, LocalVariable zMove] } && zeros.Contains(zMove))
                    || (ins is { OpCode: OpCode.Xor, Operands: [_, var xl, var xr] } && ReferenceEquals(xl, xr))
                    || ins is { OpCode: OpCode.IntegerInsert, Operands: [_, _, Immediate { Value: 0 }, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] }
                    || (ins is { OpCode: OpCode.IntegerInsert, Operands: [_, _, LocalVariable zIns, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] } && zeros.Contains(zIns)))
                {
                    zeros.Add(zLocal);
                    more = true;
                }
            }
        }
        return zeros;
    }

    // Reach a type fixpoint along local dependencies before rerunning the more
    // expensive metadata passes. Backward copy chains otherwise need one full
    // method scan per link, even though only a few instructions change.
    private static bool PropagateTypesOnce(MethodAnalysisContext method, HashSet<LocalVariable> singleDefLocals)
    {
        var zeroConstants = FindZeroConstantLocals(method.ControlFlowGraph!);
        var instructions = method.ControlFlowGraph!.Instructions;
        var locals = new LocalVariable[instructions.Count][];
        var dependents = new Dictionary<LocalVariable, List<int>>();
        var knownTypes = new Dictionary<LocalVariable, TypeAnalysisContext?>();
        var queued = new bool[instructions.Count];
        var work = new Queue<int>();
        for (var index = 0; index < instructions.Count; index++)
        {
            var referenced = new List<LocalVariable>();
            instructions[index].ForEachAllLocal(referenced, static (local, list) =>
            {
                if (!list.Contains(local)) list.Add(local);
            });
            locals[index] = referenced.ToArray();
            foreach (var local in referenced)
            {
                if (!dependents.TryGetValue(local, out var uses)) dependents[local] = uses = [];
                uses.Add(index);
                knownTypes[local] = local.Type;
            }
            work.Enqueue(index);
            queued[index] = true;
        }

        var changed = false;
        var visits = 0L;
        while (work.Count > 0)
        {
            if (MaxTypePropagationLoopCount != -1 && ++visits > (long)instructions.Count * MaxTypePropagationLoopCount)
                throw new DecompilerException($"Type propagation not settling! (exceeded {MaxTypePropagationLoopCount} visits per instruction)");
            var index = work.Dequeue();
            queued[index] = false;
            if (!PropagateInstructionTypes(instructions[index], method, singleDefLocals, zeroConstants)) continue;
            changed = true;
            foreach (var local in locals[index])
            {
                if (ReferenceEquals(knownTypes[local], local.Type)) continue;
                knownTypes[local] = local.Type;
                foreach (var dependent in dependents[local])
                {
                    if (queued[dependent]) continue;
                    work.Enqueue(dependent);
                    queued[dependent] = true;
                }
            }
        }
        return PropagateManagedAddressPhis(instructions, singleDefLocals) || changed;
    }

    // A loop-carried reference can depend on its own phi through copies and
    // byte offsets. Prove that recurrence from a typed entry reference instead
    // of waiting for every back-edge type, or typing unrelated unknown arms.
    private static bool PropagateManagedAddressPhis(IReadOnlyList<Instruction> instructions, HashSet<LocalVariable> singleDefLocals)
    {
        var candidates = instructions.Where(instruction => instruction is { OpCode: OpCode.Phi, Destination: LocalVariable { Type: null } }
            && instruction.Operands.Skip(1).Any(operand => operand is LocalVariable { Type: ByRefTypeAnalysisContext })).ToArray();
        if (candidates.Length == 0) return false;
        var definitions = instructions.Where(instruction => instruction.Destination is LocalVariable local && singleDefLocals.Contains(local))
            .ToDictionary(instruction => (LocalVariable)instruction.Destination!);
        var changed = false;
        foreach (var phi in candidates)
        {
            var root = (LocalVariable)phi.Destination!;
            var expected = phi.Operands.Skip(1).OfType<LocalVariable>().Select(local => local.Type).OfType<ByRefTypeAnalysisContext>().First();
            var path = new HashSet<LocalVariable>();
            if (phi.Operands.Skip(1).All(operand => ProvesReference(operand, 0)))
                changed |= SetTypeIfUnknown(root, expected);

            bool ProvesReference(IOperand operand, int depth)
            {
                if (ReferenceEquals(operand, root)) return true;
                if (PointerOperandType(operand) is { } known) return SameRuntimeOrManagedType(known, expected);
                if (depth >= 64 || operand is not LocalVariable { Type: null, IsThis: false, ParameterIndex: null } local
                    || !definitions.TryGetValue(local, out var definition) || !path.Add(local)) return false;
                var proven = definition switch
                {
                    { OpCode: OpCode.Move, Operands: [_, var source] } => ProvesReference(source, depth + 1),
                    { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var left, var right] } when IsIntegerOffsetOperand(right)
                        => ProvesReference(left, depth + 1),
                    { OpCode: OpCode.Add, Operands: [_, var left, var right] } when IsIntegerOffsetOperand(left)
                        => ProvesReference(right, depth + 1),
                    { OpCode: OpCode.Phi, Operands.Count: > 1 } => definition.Operands.Skip(1).All(input => ProvesReference(input, depth + 1)),
                    _ => false,
                };
                path.Remove(local);
                return proven;
            }
        }
        return changed;
    }

    private static bool PropagateInstructionTypes(Instruction instruction, MethodAnalysisContext method,
        HashSet<LocalVariable> singleDefLocals, HashSet<LocalVariable> zeroConstants)
    {
        var changed = false;
        switch (instruction.OpCode)
        {
            case OpCode.VectorCompose:
                if (instruction.Operands is [LocalVariable vector, LocalVariable { Type: { } layout }, _, _, _, _])
                    // The complete native register has the layout of its
                    // capture. A scalar call formal only consumes low bits
                    // and must not replace the register's physical type.
                    changed |= SetExactReturnType(vector, layout);
                break;
            case OpCode.Box:
                if (instruction.Operands is [LocalVariable boxedDest, ..])
                    changed |= SetTypeIfUnknown(boxedDest, method.AppContext.SystemTypes.SystemObjectType);
                break;
            case OpCode.IntegerInsert:
                // A partial-width write (e.g. `mov eax, 0; seto al`) preserves upper integer bits of its
                // previous value; if the previous value is defined by a full-width immediate/zero write
                // and left untyped, type it as Int64 without ever typing uninitialized registers.
                if (instruction.Operands is [_, LocalVariable { Type: null } prevInt, _, Immediate { Value: < 32 }, _]
                    && singleDefLocals.Contains(prevInt)
                    && method.ControlFlowGraph!.Instructions.Any(def => ReferenceEquals(def.Destination, prevInt)
                        && (def is { OpCode: OpCode.Move, Operands: [_, Immediate] }
                            || def is { OpCode: OpCode.IntegerInsert, Operands: [_, _, Immediate, Immediate { Value: 32 or 64 }, Immediate { Value: 0 }] })))
                    changed |= SetTypeIfUnknown(prevInt, method.AppContext.SystemTypes.SystemInt64Type);
                break;
            case OpCode.Move:
                changed |= PropagateMove(instruction, method.AppContext.Binary.PointerSizeBytes, singleDefLocals, zeroConstants);
                break;
            case OpCode.Phi:
                changed |= PropagatePhi(instruction, singleDefLocals, zeroConstants);
                break;
            case OpCode.Add or OpCode.Subtract or OpCode.Multiply:
                changed |= PropagateArithmetic(instruction, method) || PropagateIntegerResult(instruction, method);
                break;
            case OpCode.MultiplyLow or OpCode.MultiplyHighSigned or OpCode.MultiplyHighUnsigned
                or OpCode.DivideWideUnsigned or OpCode.DivideWideSigned:
                if (instruction.Destination is LocalVariable { Type: null } high)
                {
                    high.Type = method.AppContext.SystemTypes.SystemInt64Type;
                    changed = true;
                }
                if (instruction.OpCode is OpCode.DivideWideUnsigned or OpCode.DivideWideSigned)
                    foreach (var operand in instruction.Operands.Skip(1).Take(3).OfType<LocalVariable>().Where(local => local.Type == null))
                    {
                        operand.Type = method.AppContext.SystemTypes.SystemInt64Type;
                        changed = true;
                    }
                break;
            case OpCode.Divide or OpCode.Modulo:
                changed |= PropagateArithmetic(instruction, method) || PropagateIntegerResult(instruction, method);
                break;
            case OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.BitwiseNot or OpCode.Negate
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
                if (instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not
                    && instruction.Destination is LocalVariable { Type: null } boolean
                    && instruction.Operands.Skip(1).All(o => o is LocalVariable { Type.FullName: "System.Boolean" }))
                {
                    boolean.Type = method.AppContext.SystemTypes.SystemBooleanType;
                    changed = true;
                }
                changed |= PropagateIntegerResult(instruction, method);
                break;
        }

        return changed;
    }
    // A local assigned a float/double literal (a lifted rodata constant load) is that float type
    private static void SeedFloatLiterals(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands[0] is not LocalVariable destination)
                continue;

            destination.Type = instruction.Operands[1] switch
            {
                FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
                DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
                StringLiteral => method.AppContext.SystemTypes.SystemStringType,
                _ => destination.Type,
            };
        }
    }

    // Arithmetic on a float operand is float arithmetic, so the result is that float type.
    private static bool PropagateArithmetic(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right])
            return false;

        if (IsNativePointerDifference(instruction))
            return SetTypeIfUnknown(destination, method.AppContext.Binary.is32Bit
                ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type);

        if (TryGetNativePointerArithmeticType(instruction) is { } pointerType)
            return SetTypeIfUnknown(destination, pointerType);

        if ((FloatOperandType(left, method) ?? FloatOperandType(right, method)) is not { } floatType)
            return false;

        return SetTypeIfUnknown(destination, floatType);
    }

    internal static bool IsNativePointerDifference(Instruction instruction) => instruction is { OpCode: OpCode.Subtract, Operands: [_, var left, var right] }
        && PointerOperand(left) && PointerOperand(right);

    internal static TypeAnalysisContext? TryGetNativePointerArithmeticType(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var left, var right] })
            return null;
        var leftPtr = PointerOperandType(left);
        var rightPtr = PointerOperandType(right);
        if (leftPtr != null && rightPtr == null && IsIntegerOffsetOperand(right, leftPtr is PointerTypeAnalysisContext))
            return leftPtr;
        if (instruction.OpCode == OpCode.Add && rightPtr != null && leftPtr == null && IsIntegerOffsetOperand(left, rightPtr is PointerTypeAnalysisContext))
            return rightPtr;
        return null;
    }

    private static bool IsIntegerOffsetOperand(IOperand op, bool allowUnknown = false) => op switch
    {
        Immediate => true,
        LocalVariable { Type: null } => allowUnknown,
        LocalVariable { Type: { } t } => IsIntegerOffsetType(t),
        FieldReference { Field.FieldType: { } t } => IsIntegerOffsetType(t),
        _ => false,
    };

    private static bool IsIntegerOffsetType(TypeAnalysisContext t)
    {
        if (t.IsEnumType && t.EnumUnderlyingType is { } u) t = u;
        return t.FullName is "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            or "System.IntPtr" or "System.UIntPtr" or "System.Char";
    }

    internal static bool PointerOperand(IOperand operand) => PointerOperandType(operand) != null;

    // Interior managed references are addresses too. Keep the reference on
    // addition/subtraction of byte offsets so it remains tracked across GC;
    // subtracting two addresses produces an integer byte distance instead.
    private static TypeAnalysisContext? PointerOperandType(IOperand operand) => operand switch
    {
        LocalVariable { Type: PointerTypeAnalysisContext or ByRefTypeAnalysisContext } local => local.Type,
        FieldReference { Field.FieldType: PointerTypeAnalysisContext or ByRefTypeAnalysisContext } field => field.Field.FieldType,
        AddressOf { Target: FieldReference field } => new ByRefTypeAnalysisContext(field.Field.FieldType),
        AddressOf { Target: LocalVariable { Type: { } type } } when type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
            => new ByRefTypeAnalysisContext(type),
        _ => null,
    };

    // An integer operand makes the result an integer. Excludes bool operands so flag logic stays boolean.
    private static bool PropagateIntegerResult(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands[0] is not LocalVariable { Type: null } destination)
            return false;

        TypeAnalysisContext? resultType = null;
        var allImmediate = instruction.Operands.Count > 1;
        for (var i = 1; i < instruction.Operands.Count; i++)
        {
            if (instruction.Operands[i] is not Immediate)
                allImmediate = false;
            if (IntegerResultType(instruction.Operands[i], method) is { } integerType)
            {
                if (integerType.FullName == "System.Int64") return SetTypeIfUnknown(destination, integerType);
                resultType = integerType;
            }
        }

        if (resultType == null && allImmediate)
            resultType = method.AppContext.Binary.is32Bit
                ? method.AppContext.SystemTypes.SystemInt32Type
                : method.AppContext.SystemTypes.SystemInt64Type;

        return SetTypeIfUnknown(destination, resultType);
    }

    private static TypeAnalysisContext? IntegerResultType(IOperand operand, MethodAnalysisContext method)
    {
        var type = operand switch
        {
            LocalVariable { Type: { } localType } => localType,
            FieldReference field => field.Field.FieldType,
            _ => null,
        };

        // Native enum arithmetic consumes the declared underlying integer,
        // including its width. An unknown underlying type proves nothing.
        if (type?.IsEnumType == true) type = type.EnumUnderlyingType;

        // A complete eight-byte value in a Windows register is an integer
        // operand to native arithmetic. Keep the argument's managed type;
        // only the operation result has the physical integer representation.
        if (type != null && NativeScalarValueLayout.AbiRegisterWidth(type) == 64)
            return method.AppContext.SystemTypes.SystemInt64Type;

        return type?.FullName switch
        {
            "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Char" => method.AppContext.SystemTypes.SystemInt32Type,
            "System.Int64" or "System.UInt64" => method.AppContext.SystemTypes.SystemInt64Type,
            _ => null,
        };
    }

    private static TypeAnalysisContext? FloatOperandType(IOperand operand, MethodAnalysisContext method) =>
        operand switch
        {
            FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
            DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
            LocalVariable { Type: { FullName: "System.Single" } single } => single,
            LocalVariable { Type: { FullName: "System.Double" } @double } => @double,
            FieldReference { Field.FieldType: { FullName: "System.Single" or "System.Double" } fieldFloat } => fieldFloat,
            _ => null,
        };

    private static bool IsSpecificManagedReferenceType(TypeAnalysisContext type) =>
        !type.IsValueType && type.FullName != "System.Object"
        && type is not (RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext
            or MethodRgctxTableTypeAnalysisContext or PointerTypeAnalysisContext
            or ByRefTypeAnalysisContext);

    // Strictly monotonic producer-driven refinement: null -> any type, OR
    // broader managed reference type (e.g. System.Object or UnityEngine.Object from a base-typed
    // call parameter) -> strict subtype (e.g. ScriptableRendererFeature) on single-definition
    // non-parameter locals.
    private static bool SetProducerType(LocalVariable destination, TypeAnalysisContext? type, HashSet<LocalVariable> singleDefLocals)
    {
        if (type == null) return false;
        if (destination.Type == null)
        {
            destination.Type = type;
            return true;
        }
        if (!destination.IsThis && destination.ParameterIndex == null
            && singleDefLocals.Contains(destination)
            && IsSpecificManagedReferenceType(type)
            && !NativeMethodInfoDispatchRecovery.SameType(destination.Type, type)
            && IsStrictManagedSubtype(type, destination.Type))
        {
            destination.Type = type;
            return true;
        }
        return false;
    }

    private static bool IsStrictManagedSubtype(TypeAnalysisContext candidate, TypeAnalysisContext existing)
    {
        if (existing.FullName == "System.Object") return true;
        if (existing.IsValueType || candidate.IsValueType) return false;
        var seen = new HashSet<TypeAnalysisContext>();
        for (var cur = candidate.BaseType; cur != null && seen.Add(cur); cur = cur.BaseType)
            if (NativeMethodInfoDispatchRecovery.SameType(cur, existing)) return true;
        if (existing.IsInterface || existing is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true })
        {
            var stack = new Stack<TypeAnalysisContext>();
            for (var cur = candidate; cur != null; cur = cur.BaseType)
                foreach (var iface in cur.InterfaceContexts) stack.Push(iface);
            var visitedIfaces = new HashSet<TypeAnalysisContext>();
            while (stack.Count > 0)
            {
                var iface = stack.Pop();
                if (!visitedIfaces.Add(iface)) continue;
                if (NativeMethodInfoDispatchRecovery.SameType(iface, existing)) return true;
                foreach (var parent in iface.InterfaceContexts) stack.Push(parent);
            }
        }
        return false;
    }

    private static bool PropagateMove(Instruction move, int pointerSize, HashSet<LocalVariable> singleDefLocals, HashSet<LocalVariable> zeroConstants)
    {
        var destination = move.Operands[0];
        var source = move.Operands[1];

        if (destination is LocalVariable pointerToStorage
            && source is AddressOf { Target: MemoryOperand { IsLocalStorage: true, Base: LocalVariable storageOwner } memoryAddress })
            return SetTypeIfUnknown(pointerToStorage, memoryAddress.ValueViewType is { } view
                ? new ByRefTypeAnalysisContext(view)
                : new PointerTypeAnalysisContext(storageOwner.Type!.AppContext.SystemTypes.SystemByteType));

        if (destination is LocalVariable byRefDest
            && source is AddressOf { Target: LocalVariable addressedLocal })
        {
            if (addressedLocal.Type is { } addressedType
                && addressedType is not (RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
                    or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                    or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext
                    or MethodRgctxTableTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
                return SetTypeIfUnknown(byRefDest, new ByRefTypeAnalysisContext(addressedType));
            if (addressedLocal.Type == null && byRefDest.Type is ByRefTypeAnalysisContext { ElementType: { } elemType }
                && !addressedLocal.IsThis && addressedLocal.ParameterIndex == null)
                return SetTypeIfUnknown(addressedLocal, elemType);
        }

        if (destination is LocalVariable localStorageLoad
            && source is MemoryOperand { IsLocalStorage: true, Base: LocalVariable storage } scalarMemory)
        {
            if (scalarMemory.WidthBits == 128 && scalarMemory.Addend == 0
                && storage.Register.IsNativeValueStorage && storage.Type != null)
                return SetTypeIfUnknown(localStorageLoad, storage.Type);
            return SetTypeIfUnknown(localStorageLoad, scalarMemory.IsFloatingPoint
                ? scalarMemory.WidthBits == 32 ? storage.Type!.AppContext.SystemTypes.SystemSingleType : storage.Type!.AppContext.SystemTypes.SystemDoubleType
                : storage.Type!.AppContext.SystemTypes.SystemInt64Type);
        }

        if (destination is MemoryOperand { IsLocalStorage: true, WidthBits: 128, Addend: 0, Base: LocalVariable storageDst }
            && storageDst.Register.IsNativeValueStorage && storageDst.Type != null
            && source is LocalVariable storageSrc && !zeroConstants.Contains(storageSrc))
            return SetTypeIfUnknown(storageSrc, storageDst.Type);

        if (destination is MemoryOperand { IsLocalStorage: false, WidthBits: 128, Addend: 0, Base: LocalVariable wideStoreDst }
            && wideStoreDst.Register.Name.StartsWith("native_stack_wide_", System.StringComparison.Ordinal)
            && source is LocalVariable { Type: { IsValueType: true, IsEnumType: false } wideSrcType }
            && Utils.TypeSizes.UnboxedSize(wideSrcType, pointerSize) == 16)
            return SetTypeIfUnknown(wideStoreDst, wideSrcType);

        if (destination is LocalVariable wideLoadDst
            && source is MemoryOperand { IsLocalStorage: false, WidthBits: 128, Addend: 0, Base: LocalVariable wideLoadSrc }
            && wideLoadSrc.Register.Name.StartsWith("native_stack_wide_", System.StringComparison.Ordinal))
        {
            if (wideLoadSrc.Type != null)
                return SetProducerType(wideLoadDst, wideLoadSrc.Type, singleDefLocals);
            if (wideLoadDst.Type is { IsValueType: true, IsEnumType: false } wideDstType
                && Utils.TypeSizes.UnboxedSize(wideDstType, pointerSize) == 16)
                return SetTypeIfUnknown(wideLoadSrc, wideDstType);
        }

        // Move local, local: copy a known type in whichever direction is missing it (refining forward).
        // Never backward-propagate a concrete destination type onto a shared constant-zero register
        // (e.g. `xor r12d, r12d` zeroing multiple unrelated out locals of different enum/reference types).
        if (destination is LocalVariable destLocal && source is LocalVariable sourceLocal)
            return SetProducerType(destLocal, sourceLocal.Type, singleDefLocals)
                || (!zeroConstants.Contains(sourceLocal)
                    && destLocal.Type != null && destLocal.Type is not ByRefTypeAnalysisContext
                    && SetTypeIfUnknown(sourceLocal, destLocal.Type));

        // Move local, field: a field load types its result with the field's type. This is the edge
        // that lets the loaded value go on to be the base of a further field access.
        if (destination is LocalVariable loadDest && source is FieldReference loadField)
        {
            // An exact managed-reference leaf is ground truth, even when
            // its earlier unresolved native pointer load inferred an integer.
            if (loadField.Field is NativeScalarFieldAccessAnalysisContext { IsManagedReferenceLeaf: true }
                && !loadDest.IsThis && loadDest.ParameterIndex == null && singleDefLocals.Contains(loadDest))
                return SetExactReturnType(loadDest, loadField.Field.FieldType);
            return SetProducerType(loadDest, loadField.Field.FieldType, singleDefLocals);
        }

        // Move field, local: a field store types the stored value with the field's type.
        if (destination is FieldReference storeField && source is LocalVariable storeSource)
            return SetTypeIfUnknown(storeSource, storeField.Field.FieldType);

        if (destination is LocalVariable { Type: null } lengthDest
            && source is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext array }, Index: null, Scale: 0 } length
            && length.Addend == 3L * pointerSize)
            return SetTypeIfUnknown(lengthDest, array.AppContext.SystemTypes.SystemInt32Type);

        // An element of T[] is a T, unless T is a composite struct whose unboxed size exceeds the memory load width
        // (in which case the load is reading an individual struct field, handled by StructArrayFieldRecovery).
        // Recognize both `[arr + 0x20 + idx*s]` and swapped-SIB `[offsetReg + arr*1]`.
        if (destination is LocalVariable elementDest && source is MemoryOperand elementAccess)
        {
            TypeAnalysisContext? elemType = null;
            if (elementAccess.Base is LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } bElem } }
                && (elementAccess.Index != null || elementAccess.Addend >= 4L * pointerSize))
                elemType = bElem;
            else if (elementAccess.Index is LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } iElem } }
                && elementAccess.Scale is 0 or 1 && elementAccess.Base != null)
                elemType = iElem;
            if (elemType != null
                && !(elementAccess.WidthBits > 0 && elemType.IsValueType && !elemType.IsEnumType
                    && NativeScalarValueLayout.Width(elemType) == null
                    && TypeSizes.UnboxedSize(elemType, pointerSize) is var elemBytes
                    && (elemBytes > elementAccess.WidthBits / 8
                        || (elemBytes == elementAccess.WidthBits / 8 && NativeReferenceValueCopies.ContainsReferences(elemType)))))
                return SetProducerType(elementDest, elemType, singleDefLocals);
        }

        // A scalar or reference read through a managed pointer yields its referent.
        // Struct field accesses still require their actual field layout and width.
        if (destination is LocalVariable { Type: null } nativeLoad
            && source is MemoryOperand { Base: LocalVariable { Type: PointerTypeAnalysisContext or ByRefTypeAnalysisContext } pointerLocal } nativeMemory
            && (pointerLocal.Type is PointerTypeAnalysisContext || nativeMemory.Index != null || nativeMemory.Addend != 0 || nativeMemory.Scale != 0))
        {
            var pointer = (WrappedTypeAnalysisContext)pointerLocal.Type!;
            var loadedType = nativeMemory.WidthBits == 0 ? pointer.ElementType
                : nativeMemory.IsFloatingPoint ? nativeMemory.WidthBits == 32 ? pointer.AppContext.SystemTypes.SystemSingleType : pointer.AppContext.SystemTypes.SystemDoubleType
                : nativeMemory.WidthBits <= 32 ? pointer.AppContext.SystemTypes.SystemInt32Type : pointer.AppContext.SystemTypes.SystemInt64Type;
            if (nativeMemory.WidthBits <= 64)
                return SetTypeIfUnknown(nativeLoad, loadedType);
        }

        if (destination is LocalVariable derefDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } } } referenceMemory
            && (!referent.IsValueType || referent.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char"
                or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                or "System.Single" or "System.Double" or "System.IntPtr" or "System.UIntPtr"))
        {
            // The managed referent describes the address, while the native
            // load supplies the width. A qword through ref byte is still a
            // qword, including when that value is later copied to ref byte.
            var loadedType = IlGenerator.NativeIntegerReferenceMemoryType(referenceMemory) ?? referent;
            return SetProducerType(derefDest, loadedType, singleDefLocals);
        }

        // Move local, [obj]: offset 0 of a reference-typed value is its klass pointer.
        // Refine single-def `Il2CppClass<Base>` strictly downward to `Il2CppClass<Derived>` after CastClassRecovery.
        if (destination is LocalVariable klassDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: { } baseType } }
            && baseType is not (RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext
                or RuntimeFieldInfoAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext)
            && !baseType.IsValueType)
        {
            if (klassDest.Type == null)
                return SetTypeIfUnknown(klassDest, new RuntimeClassTypeAnalysisContext(baseType, baseType.DeclaringAssembly));
            if (klassDest.Type is RuntimeClassTypeAnalysisContext { RepresentedType: { } existingRep }
                && !klassDest.IsThis && klassDest.ParameterIndex == null && singleDefLocals.Contains(klassDest)
                && !NativeMethodInfoDispatchRecovery.SameType(baseType, existingRep)
                && IsStrictManagedSubtype(baseType, existingRep))
            {
                klassDest.Type = new RuntimeClassTypeAnalysisContext(baseType, baseType.DeclaringAssembly);
                return true;
            }
        }

        return false;
    }

    // A phi joins distinct incoming values. Its result is not evidence of the
    // type of an unknown incoming value: physical registers can be reused for
    // unrelated types on different paths.
    private static bool AllPhiInputsSameType(Instruction phi, TypeAnalysisContext expected)
    {
        for (var i = 1; i < phi.Operands.Count; i++)
        {
            var op = phi.Operands[i];
            if (ReferenceEquals(op, phi.Operands[0])) continue;
            var t = op switch
            {
                LocalVariable { Type: { } lvType } => lvType,
                TypeAnalysisContext tac => tac,
                _ => null,
            };
            if (t == null || !SameRuntimeOrManagedType(t, expected))
                return false;
        }
        return true;
    }

    private static bool SameRuntimeOrManagedType(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        if (ReferenceEquals(a, b)) return true;
        return (a, b) switch
        {
            (RuntimeClassTypeAnalysisContext ca, RuntimeClassTypeAnalysisContext cb) => NativeMethodInfoDispatchRecovery.SameType(ca.RepresentedType, cb.RepresentedType),
            (StaticFieldStorageTypeAnalysisContext sa, StaticFieldStorageTypeAnalysisContext sb) => NativeMethodInfoDispatchRecovery.SameType(sa.OwnerType, sb.OwnerType),
            (RgctxTableTypeAnalysisContext ra, RgctxTableTypeAnalysisContext rb) => NativeMethodInfoDispatchRecovery.SameType(ra.OwnerType, rb.OwnerType),
            (MethodRgctxTableTypeAnalysisContext ma, MethodRgctxTableTypeAnalysisContext mb) => NativeMethodInfoDispatchRecovery.SameMethod(ma.OwnerMethod, mb.OwnerMethod),
            (RuntimeMethodInfoAnalysisContext mia, RuntimeMethodInfoAnalysisContext mib) => NativeMethodInfoDispatchRecovery.SameMethod(mia.RepresentedMethod, mib.RepresentedMethod),
            (RuntimeFieldInfoAnalysisContext fa, RuntimeFieldInfoAnalysisContext fb) => ReferenceEquals(fa.RepresentedField, fb.RepresentedField),
            (RuntimeTypeMetadataAnalysisContext ta, RuntimeTypeMetadataAnalysisContext tb) => NativeMethodInfoDispatchRecovery.SameType(ta.RepresentedType, tb.RepresentedType),
            (ByRefTypeAnalysisContext ba, ByRefTypeAnalysisContext bb) => NativeMethodInfoDispatchRecovery.SameType(ba.ElementType, bb.ElementType),
            _ => NativeMethodInfoDispatchRecovery.SameType(a, b),
        };
    }

    private static bool IsSyntheticHandleOrByRef(TypeAnalysisContext type) =>
        type is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or RuntimeTypeMetadataAnalysisContext or ByRefTypeAnalysisContext;

    // A phi merges values from different incoming paths, so we only propagate forward
    // (never backward onto untyped inputs).
    private static bool PropagatePhi(Instruction phi, HashSet<LocalVariable> singleDefLocals, HashSet<LocalVariable> zeroConstants)
    {
        if (phi.Operands[0] is not LocalVariable destination)
            return false;

        var changed = false;

        // Forward: an untyped phi result takes the lowest common ancestor (LCA) of all typed
        // reference inputs (or the unique value type when all typed inputs agree), treating
        // constant-zero locals/immediates as polymorphic null when paired with reference inputs.
        if (destination.Type == null)
        {
            TypeAnalysisContext? firstType = null;
            TypeAnalysisContext? lcaRef = null;
            var allRefsOrZero = true;
            var hasSynthetic = false;
            var allTyped = true;
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                var op = phi.Operands[i];
                if (ReferenceEquals(op, destination) || op is Immediate { Value: 0 }) continue;
                var inputType = op switch
                {
                    LocalVariable lv when zeroConstants.Contains(lv) => null,
                    LocalVariable lv => lv.Type,
                    TypeAnalysisContext tac => tac,
                    _ => null,
                };
                if (inputType == null)
                {
                    if (op is not LocalVariable zlv || !zeroConstants.Contains(zlv))
                        allTyped = false;
                    continue;
                }
                if (inputType is ByRefTypeAnalysisContext)
                    hasSynthetic = true;
                firstType ??= inputType;
                if (IsSpecificManagedReferenceType(inputType))
                {
                    lcaRef = lcaRef == null ? inputType : CommonManagedBaseType(lcaRef, inputType);
                }
                else
                {
                    allRefsOrZero = false;
                }
            }
            var chosen = allRefsOrZero && lcaRef != null ? lcaRef : firstType;
            if (chosen != null && (!hasSynthetic || (allTyped && AllPhiInputsSameType(phi, chosen))))
                changed = SetTypeIfUnknown(destination, chosen);
        }
        else if (!destination.IsThis && destination.ParameterIndex == null
            && singleDefLocals.Contains(destination)
            && (!destination.Type.IsValueType || destination.Type.FullName == "System.Int64"))
        {
            TypeAnalysisContext? common = null;
            var allAgree = true;
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                var op = phi.Operands[i];
                if (op is Immediate { Value: 0 }) continue;
                if (op is LocalVariable zLv && zeroConstants.Contains(zLv)) continue;
                if (op is LocalVariable { Type: { } t } && IsSpecificManagedReferenceType(t))
                {
                    common = common == null ? t : CommonManagedBaseType(common, t);
                }
                else
                {
                    allAgree = false;
                    break;
                }
            }
            if (allAgree && common != null
                && !NativeMethodInfoDispatchRecovery.SameType(destination.Type, common)
                && (destination.Type.FullName == "System.Int64" || IsStrictManagedSubtype(common, destination.Type)))
            {
                destination.Type = common;
                changed = true;
            }
        }

        return changed;
    }

    internal static TypeAnalysisContext CommonManagedBaseType(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        if (NativeMethodInfoDispatchRecovery.SameType(a, b)) return a;
        var ancestors = new HashSet<string>(System.StringComparer.Ordinal);
        for (var cur = a; cur != null; cur = cur.BaseType)
            ancestors.Add(cur.FullName);
        for (var cur = b; cur != null; cur = cur.BaseType)
            if (ancestors.Contains(cur.FullName))
                return cur;
        return a.AppContext.SystemTypes.SystemObjectType;
    }

    // Infers the type of an untyped non-parameter addressed local (e.g. a zero-initialized
    // `IDisposable` local in a `foreach` finally block) when its address `&target` is captured
    // into untyped pointer local(s) used exclusively for zero-offset indirect loads/stores whose
    // typed stored values all agree on one managed type (or reference LCA).
    private static bool TypeAddressedLocalsFromIndirectStores(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions.ToArray();
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;

        // Collect all `Move ptr, &target` captures for untyped non-parameter, non-storage targets.
        var ptrsByTarget = new Dictionary<LocalVariable, List<LocalVariable>>();
        var multiDef = new HashSet<LocalVariable>();
        var singleDefs = new Dictionary<LocalVariable, Instruction>();
        foreach (var ins in instructions)
        {
            if (ins.Destination is LocalVariable dst)
            {
                if (singleDefs.ContainsKey(dst)) multiDef.Add(dst);
                else singleDefs[dst] = ins;
            }
        }
        foreach (var m in multiDef) singleDefs.Remove(m);

        foreach (var ins in instructions)
        {
            if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable ptr, AddressOf { Target: LocalVariable target }] }
                && (target.Type == null || IsIntegerOffsetType(target.Type) || target.Type.FullName == "System.Boolean")
                && !target.IsThis && target.ParameterIndex == null
                && !target.Register.IsNativeValueStorage && target.Register.LocalStorageSizeBytes == 0
                && !target.Register.Name.StartsWith("native_stack_wide_", System.StringComparison.Ordinal)
                && singleDefs.ContainsKey(ptr) && (ptr.Type == null
                    || ptr.Type is ByRefTypeAnalysisContext oldReference && target.Type != null
                    && NativeMethodInfoDispatchRecovery.SameType(oldReference.ElementType, target.Type)))
            {
                if (!ptrsByTarget.TryGetValue(target, out var list)) ptrsByTarget[target] = list = [];
                list.Add(ptr);
            }
        }
        if (ptrsByTarget.Count == 0) return false;

        var changed = false;
        foreach (var kv in ptrsByTarget)
        {
            var target = kv.Key;
            var ptrs = new HashSet<LocalVariable>(kv.Value);

            // Verify any direct definitions of `target` are strictly constant zero (`Move target, 0`).
            var directDefsOk = true;
            foreach (var ins in instructions)
            {
                if (ReferenceEquals(ins.Destination, target)
                    && ins is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })
                { directDefsOk = false; break; }
            }
            if (!directDefsOk) continue;

            // An earlier zero initializer can acquire an integer use-site
            // type before a late recovered reference store is known. Retype
            // only private storage whose value has no independent uses.
            var refiningZeroStorage = target.Type != null;
            if (refiningZeroStorage)
            {
                if (method.GetExtraData<Dictionary<string, List<StackOffset>>>(StackAnalyzer.StackSlotAccessesKey) is not { } stackAccesses
                    || !stackAccesses.TryGetValue(target.Register.Name, out var accesses) || accesses.Count == 0
                    || !instructions.Any(ins => ReferenceEquals(ins.Destination, target))
                    || instructions.Any(ins => ins.Destination is LocalVariable other
                        && other.Register.Name == target.Register.Name && !ReferenceEquals(other, target))) continue;
                var start = (long)accesses[0].Offset;
                if (stackAccesses.Values.SelectMany(list => list).Any(slot => slot.Offset < start + ptrSize
                    && (long)slot.Offset + System.Math.Max(1, slot.WidthBits / 8) > start
                    && (slot.Offset != start || slot.WidthBits != ptrSize * 8 || slot.IsFloatingPoint))) continue;
            }
            if (refiningZeroStorage && instructions.Any(ins => DeadCodeEliminator.UsedLocals(ins).Contains(target)
                && !(ins is { OpCode: OpCode.Move, Operands: [LocalVariable captured, AddressOf { Target: LocalVariable addressed }] }
                    && ReferenceEquals(addressed, target) && ptrs.Contains(captured)))) continue;

            // Verify EVERY use of every `ptr` in `ptrs` is a zero-offset MemoryOperand `[ptr + 0]`,
            // and collect all typed stored values from `Move [ptr + 0], src`.
            var allUsesOk = true;
            var storedTypes = new List<TypeAnalysisContext>();
            foreach (var ins in instructions)
            {
                if (ins.Destination is LocalVariable d && ptrs.Contains(d)) continue;
                var usesAnyPtr = DeadCodeEliminator.UsedLocals(ins).Any(ptrs.Contains);
                if (!usesAnyPtr) continue;

                if (ins is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable mb, Index: null, Scale: 0, Addend: 0, IsLocalStorage: false } stMem, var src] }
                    && ptrs.Contains(mb) && !KeyFunctionRecovery.ReadLocals(src).Any(ptrs.Contains))
                {
                    if (refiningZeroStorage && (stMem.WidthBits != ptrSize * 8 || stMem.IsFloatingPoint))
                    { allUsesOk = false; break; }
                    if (src is Immediate { Value: 0 }) continue;
                    var srcType = src switch
                    {
                        LocalVariable sl => sl.Type,
                        FieldReference fr => fr.Field.FieldType,
                        StringLiteral => method.AppContext.SystemTypes.SystemStringType,
                        FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
                        DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
                        _ => null,
                    };
                    if (srcType == null
                        || srcType is RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext
                            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext
                            or MethodRgctxTableTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                    { allUsesOk = false; break; }

                    var expectedBits = srcType.IsValueType
                        ? (NativeScalarValueLayout.Width(srcType) is { } w ? w * 8 : 0)
                        : ptrSize * 8;
                    var expectedFp = srcType.FullName is "System.Single" or "System.Double";
                    if (expectedBits == 0 || (stMem.WidthBits != 0 && stMem.WidthBits != expectedBits)
                        || (stMem.WidthBits != 0 && stMem.IsFloatingPoint != expectedFp))
                    { allUsesOk = false; break; }

                    storedTypes.Add(srcType);
                    continue;
                }
                if (ins is { OpCode: OpCode.Move, Operands: [LocalVariable loaded, MemoryOperand { Base: LocalVariable lb, Index: null, Scale: 0, Addend: 0, IsLocalStorage: false } loadMemory] }
                    && ptrs.Contains(lb))
                {
                    if (refiningZeroStorage && (loadMemory.WidthBits != ptrSize * 8 || loadMemory.IsFloatingPoint
                        || loaded.Type != null && !IsSpecificManagedReferenceType(loaded.Type) && loaded.Type.FullName != "System.Object"))
                    { allUsesOk = false; break; }
                    continue;
                }
                allUsesOk = false;
                break;
            }
            if (!allUsesOk || storedTypes.Count == 0) continue;

            TypeAnalysisContext? inferred = null;
            if (storedTypes.All(type => IsSpecificManagedReferenceType(type)
                || refiningZeroStorage && type.FullName == "System.Object"))
            {
                inferred = storedTypes[0];
                for (var i = 1; i < storedTypes.Count; i++)
                    inferred = CommonManagedBaseType(inferred, storedTypes[i]);
            }
            else if (storedTypes.All(t => NativeMethodInfoDispatchRecovery.SameType(t, storedTypes[0])))
            {
                inferred = storedTypes[0];
            }
            if (inferred != null)
            {
                if (refiningZeroStorage)
                {
                    if (!IsSpecificManagedReferenceType(inferred) && inferred.FullName != "System.Object") continue;
                    target.Type = inferred;
                    foreach (var pointer in ptrs) pointer.Type = new ByRefTypeAnalysisContext(inferred);
                    changed = true;
                }
                else changed |= SetTypeIfUnknown(target, inferred);
            }
        }
        return changed;
    }

    private static bool PropagateFromCallParameters(MethodAnalysisContext method)
    {
        var changed = false;

        // A lea and the call it's passed to are still separate here. The address only gets folded into the
        // call later, so an argument's address-of has to be found through the local carrying it.
        var addressesOf = new Dictionary<LocalVariable, LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode == OpCode.Move
                && instruction.Operands[0] is LocalVariable pointer
                && instruction.Operands[1] is AddressOf { Target: LocalVariable pointee })
                addressesOf[pointer] = pointee;
        }

        LocalVariable? Addressed(IOperand operand) => operand switch
        {
            AddressOf { Target: LocalVariable direct } => direct,
            LocalVariable local when addressesOf.TryGetValue(local, out var indirect) => indirect,
            _ => null
        };

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is not MethodAnalysisContext calledMethod)
                continue;

            // Return value: a constructor yields its declaring type, otherwise the declared return type.
            if (instruction.Destination is LocalVariable returnValue)
            {
                var producedType = calledMethod.Name is ".ctor" or ".cctor" ? calledMethod.DeclaringType : instruction.HasNativeReturnBuffer
                    ? new ByRefTypeAnalysisContext(calledMethod.ReturnType) : calledMethod.ReturnType;

                if (producedType != null && producedType != method.AppContext.SystemTypes.SystemVoidType)
                    changed |= SetExactReturnType(returnValue, producedType);
            }


            if (instruction.NativeReturnBuffer is { } nativeBuffer && Addressed(nativeBuffer) is { } bufferValue)
            {
                if (bufferValue.Register.Name.StartsWith("stack_") && !bufferValue.Register.IsStorage)
                {
                    // Post-SSA virtual/delegate calls returning a >8B struct via hidden return buffer
                    // were still IndirectCall during pre-SSA NativeStackReturnBuffers.Bind. Safely
                    // promote the stack local to storage ONLY when it is used solely via AddressOf
                    // (no direct scalar reads/writes) and no other stack_* local overlaps its byte extent.
                    if (!CanPromotePostSsaStackReturnBuffer(method, bufferValue, calledMethod.ReturnType))
                        throw new DecompilerException("Native stack return buffer was not bound before SSA");
                    bufferValue.Register.IsStorage = true;
                }
                changed |= SetTypeIfUnknown(bufferValue, calledMethod.ReturnType);
            }

            // Call operands
            // 0. Target
            // 1. ReturnValue
            // 2. thisParam
            // ... parameters

            // CallVoid operands
            // 0. Target
            // 1. thisParam
            // ... parameters
            var thisParamIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

            // 'this' param
            if (!calledMethod.IsStatic
                && instruction.Operands[thisParamIndex] is LocalVariable thisParam)
            {
                changed |= SetTypeIfUnknown(thisParam, calledMethod.DeclaringType);
            }

            // Value type instance method, first arg is address of value, but we need to type the value
            if (!calledMethod.IsStatic
                && Addressed(instruction.Operands[thisParamIndex]) is { } addressedReceiver
                && calledMethod.DeclaringType is { IsValueType: true } valueType)
            {
                changed |= SetTypeIfUnknown(addressedReceiver, valueType);
            }

            // Remaining arguments map positionally onto the callee's declared parameters.
            var paramOffset = calledMethod.IsStatic ? 1 : 2;
            if (instruction.OpCode == OpCode.Call) // Skip the return value operand
                paramOffset += 1;

            for (var i = paramOffset; i < instruction.Operands.Count; i++)
            {
                var parameterIndex = i - paramOffset;
                if (parameterIndex > calledMethod.Parameters.Count - 1) // Probably MethodInfo*
                    continue;

                var parameterType = calledMethod.Parameters[parameterIndex].ParameterType;

                if (parameterType is ByRefTypeAnalysisContext { ElementType: { } referencedType }
                    && Addressed(instruction.Operands[i]) is { } referenced)
                {
                    changed |= SetTypeIfUnknown(referenced, referencedType);
                    continue;
                }

                if (instruction.Operands[i] is LocalVariable local)
                    changed |= SetTypeIfUnknown(local, parameterType);
            }
        }

        return changed;
    }

    // Late metadata binding can resolve a call after the type fixpoint. Its
    // single result still has the exact declared managed type; leaving it as
    // object would introduce boxing and incompatible scalar unboxing in C#.
    internal static bool ResolveLateCallResultTypes(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph) return false;
        var body = graph.Instructions;
        var singleDefinitions = new HashSet<LocalVariable>(body.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!)
            .Where(group => group.Count() == 1).Select(group => group.Key));
        var changed = false;
        foreach (var instruction in body)
        {
            if (instruction is not { OpCode: OpCode.Call, HasNativeReturnBuffer: false,
                    Operands: [MethodAnalysisContext { IsVoid: false } target, LocalVariable result, ..] }
                || target.Name is ".ctor" or ".cctor" || result.IsThis || result.IsMethodInfo
                || result.ParameterIndex != null || result.Register.IsStorage
                || !singleDefinitions.Contains(result)
                || result.Type != null && !ReferenceEquals(result.Type, method.AppContext.SystemTypes.SystemObjectType)
                || body.Any(other => other.Operands.Any(operand => operand is AddressOf { Target: LocalVariable addressed }
                    && ReferenceEquals(addressed, result)))) continue;
            changed |= SetExactReturnType(result, target.ReturnType);
        }
        return changed;
    }

    private static bool SetExactReturnType(LocalVariable destination, TypeAnalysisContext type)
    {
        // A resolved signature is stronger evidence than a broad object argument
        // constraint. Compare structurally, as generic contexts may be rebuilt.
        if (ReferenceEquals(destination.Type, type)
            || destination.Type is { } existing && existing.FullName == type.FullName
                && ReferenceEquals(existing.DeclaringAssembly, type.DeclaringAssembly))
            return false;
        destination.Type = type;
        return true;
    }

    private static bool CanPromotePostSsaStackReturnBuffer(MethodAnalysisContext method, LocalVariable bufferValue, TypeAnalysisContext returnType)
    {
        var ptrSize = method.AppContext.Binary.PointerSizeBytes;
        var size = TypeSizes.UnboxedSize(returnType, ptrSize);
        if (size is <= 8 or > 4096) return false;
        if (!TryParseStackLocalOffset(bufferValue.Register.Name, out var start)) return false;
        var end = start + size;
        // Verify bufferValue itself has NO direct reads or writes (only AddressOf) anywhere in the CFG.
        foreach (var ins in method.ControlFlowGraph!.Instructions)
        {
            if (ReferenceEquals(ins.Destination, bufferValue)) return false;
            foreach (var op in ins.Operands)
            {
                if (ReferenceEquals(op, bufferValue)) return false;
                if (op is MemoryOperand mem && ReferenceEquals(mem.Base, bufferValue)) return false;
            }
        }
        // Verify no other distinct stack_* local overlaps (start .. end).
        foreach (var other in method.Locals)
        {
            if (ReferenceEquals(other, bufferValue) || other.Register.Name == bufferValue.Register.Name) continue;
            if (!TryParseStackLocalOffset(other.Register.Name, out var otherOff)) continue;
            if (otherOff >= start && otherOff < end) return false;
        }
        return true;

        static bool TryParseStackLocalOffset(string name, out long offset)
        {
            offset = 0;
            if (!name.StartsWith("stack_")) return false;
            var hex = name.Substring(6);
            var neg = hex.StartsWith("-");
            if (neg) hex = hex.Substring(1);
            var underscore = hex.IndexOf('_');
            if (underscore >= 0) hex = hex.Substring(0, underscore);
            if (!long.TryParse(hex, System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out var mag))
                return false;
            offset = neg ? -mag : mag;
            return true;
        }
    }

    private static void PropagateFromParameters(MethodAnalysisContext method)
    {
        // 'this'
        if (!method.IsStatic)
        {
            var thisLocal = method.ParameterLocals.FirstOrDefault(p => p.IsThis);
            if (thisLocal != null)
                thisLocal.Type = method.DeclaringType is { GenericParameters.Count: > 0 } generic
                    ? new GenericInstanceTypeAnalysisContext(generic, generic.GenericParameters)
                    : method.DeclaringType;
        }

        if (method.ParameterLocals.FirstOrDefault(p => p.IsMethodInfo) is { } methodInfoLocal && method.DeclaringType is { } owner)
            methodInfoLocal.Type = new RuntimeMethodInfoAnalysisContext(method, owner.DeclaringAssembly);

        if (method.Parameters.Count == 0)
            return;

        // Normal params
        foreach (var local in method.ParameterLocals)
        {
            if (local.IsThis || local.IsMethodInfo)
                continue;
            // Unused parameters have no locals. Preserve each surviving
            // argument's original signature position rather than shifting the
            // remaining types left to fill those gaps.
            if (local.ParameterIndex is { } paramIndex && paramIndex >= 0 && paramIndex < method.Parameters.Count)
                local.Type = method.Parameters[paramIndex].ParameterType;
        }
    }

    private static void PropagateFromReturn(MethodAnalysisContext method)
    {
        var returns = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Return);

        foreach (var instruction in returns)
        {
            if (instruction.Operands.Count == 1 && instruction.Operands[0] is LocalVariable local)
                local.Type = method.ReturnType;
        }
    }
}
