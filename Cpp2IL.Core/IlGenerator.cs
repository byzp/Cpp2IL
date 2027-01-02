using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core;

public static class IlGenerator
{
    private const string HelpersNamespace = "Cpp2ILInjected";
    private const string HelpersTypeName = "Cpp2ILHelpers";
    private const string NoteIssueMethodName = "NoteDecompilerIssue";
    private static readonly ConditionalWeakTable<MethodDefinition, List<string>> GenerationDiagnostics = new();

    private static CorLibTypeFactory OriginalCoreFactory(MethodAnalysisContext context)
    {
        // Imports and deserialized modules can infer the host core library.
        // The emitted System.Object declaration identifies the input framework.
        var core = context.AppContext.SystemTypes.SystemObjectType
            .GetExtraData<TypeDefinition>("AsmResolverType")?.DeclaringModule?.Assembly
            ?? throw new DecompilerException("Cannot determine the original core assembly for a runtime call");
        return new CorLibTypeFactory(new AssemblyReference(core));
    }

    public static void InjectHelpersType(ApplicationAnalysisContext appContext)
    {
        var helpersType = appContext.InjectTypeIntoAllAssemblies(
            HelpersNamespace,
            HelpersTypeName,
            null,
            TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Abstract | TypeAttributes.Sealed);

        helpersType.InjectMethodToAllAssemblies(
            NoteIssueMethodName,
            appContext.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static,
            [appContext.SystemTypes.SystemStringType]);
    }

    public static void GenerateIl(MethodAnalysisContext context, MethodDefinition definition)
    {
        if (NativeArraySpanGetterRecovery.TryFill(context, definition)) return;
        if (NativeStringDataRecovery.TryFill(context, definition)) return;
        NativeStringDataRecovery.Run(context);
        NativeFieldAddressForwarders.Run(context);
        if (NativePropertyFieldReads.TryFill(context, definition))
        {
            GenerationDiagnostics.Remove(definition);
            return;
        }
        NativeAddressedValueArguments.Recover(context);
        NativeScalarStackStorage.VerifyInitialized(context);
        if (NativeReturnBufferMethods.UsesBuffer(context)) NativeReturnBufferMethods.Generate(context, definition);
        else GenerateIlDirect(context, definition);
    }

    internal static void GenerateIlDirect(MethodAnalysisContext context, MethodDefinition definition)
    {
        GenerationDiagnostics.Remove(definition);
        var assembly = context.DeclaringType!.DeclaringAssembly;
        var module = definition.DeclaringModule!;
        var factory = module.CorLibTypeFactory;
        NativeScalarStackStorage.VerifyInitialized(context);

        var noteIssueContext = assembly
            .GetTypeByFullName($"{HelpersNamespace}.{HelpersTypeName}")?.Methods.FirstOrDefault(m => m.Name == NoteIssueMethodName);

        var writeLine = noteIssueContext != null
            ? noteIssueContext.ToMethodDescriptor()
            : factory.CorLibScope
                .CreateTypeReference("System", "Console")
                .CreateMemberReference("WriteLine", MethodSignature.CreateStatic(factory.Void, [factory.String]));

        // Change branch targets to instructions
        foreach (var instruction in context.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions))
        {
            if (instruction.Operands.Count > 0 && instruction.Operands[0] is Block target)
            {
                if (target.Instructions.Count > 0)
                    instruction.SetOperand(0, target.Instructions[0]);
            }
        }

        var body = new CilMethodBody()
        {
            InitializeLocals = true, // Without this ILSpy does: CompilerServices.Unsafe.SkipInit(out object obj);
            ComputeMaxStackOnBuild = false // There's stack imbalance somewhere, but this works for now
        };

        definition.CilMethodBody = body;

        // Make sure context.Locals actually has all locals
        var existingLocals = new HashSet<LocalVariable>(context.Locals);
        var addLocalState = (existingLocals, context.Locals);
        foreach (var block in context.ControlFlowGraph.Blocks)
        {
            var blockInstructions = block.Instructions;
            for (var i = 0; i < blockInstructions.Count; i++)
            {
                blockInstructions[i].ForEachAllLocal(addLocalState, static (local, s) =>
                {
                    if (s.existingLocals.Add(local))
                        s.Locals.Add(local);
                });
            }
        }

        // Map ISIL locals to IL
        Dictionary<LocalVariable, CilLocalVariable> locals = [];
        foreach (var local in context.Locals)
        {
            TypeSignature ilType;

            // Use object if type couldn't be determined, or if it's void, which no locals sig can hold
            if (local.Register.LocalStorageSizeBytes > 8)
                ilType = ScalarStackStorageType(module, local.Register.LocalStorageSizeBytes).ToTypeSignature();
            else if (local.Type != null && local.Type != context.AppContext.SystemTypes.SystemVoidType)
                ilType = local.Type.ToTypeSignature();
            else
                ilType = module.CorLibTypeFactory.Object;

            var ilLocal = new CilLocalVariable(ilType);
            body.LocalVariables.Add(ilLocal);
            locals.Add(local, ilLocal);
        }

        var constructorCalls = PrepareConstructorCalls(context);
        UnusedDelegateMetadataReads.Run(context);

        /* foreach (var instruction in context.ControlFlowGraph!.Instructions)
        {
            body.Instructions.Add(CilOpCodes.Ldstr, instruction.ToString());
            body.Instructions.Add(CilOpCodes.Call, _importer!.ImportMethod(_writeLine!));
        }
        body.Instructions.Add(CilOpCodes.Ldstr, "-------------------------------------------------------------------------");
        body.Instructions.Add(CilOpCodes.Call, _importer!.ImportMethod(_writeLine!)); */

        // Generate IL
        Dictionary<Instruction, List<CilInstruction>> instructionMap = [];
        Dictionary<Block, CilInstruction> blockEntryMap = [];
        List<(CilInstruction BranchInstruction, Block TargetBlock)> pendingBlockBranchFixups = [];

        foreach (var block in context.ControlFlowGraph!.Blocks)
        {
            // SSA destruction can put the loop's initial phi assignments in
            // the synthetic entry. They must execute once before the body.
            if (block == context.ControlFlowGraph.ExitBlock)
                continue;

            if (block.Instructions.Count == 0)
                continue;

            foreach (var instruction in block.Instructions)
            {
                var generated = GenerateInstructions(instruction, context, definition, locals, writeLine, constructorCalls);
                instructionMap.Add(instruction, generated);

                if (!blockEntryMap.ContainsKey(block) && generated.Count > 0)
                    blockEntryMap[block] = generated[0];
            }

            var lastInstruction = block.Instructions.Last();
            
            if (lastInstruction.OpCode == OpCode.ConditionalJump)
            {
                var trueTarget = TryResolveJumpTargetBlock(lastInstruction, context.ControlFlowGraph);
                var falseSuccessor = block.Successors.FirstOrDefault(s => s != trueTarget && s != context.ControlFlowGraph.ExitBlock)
                    ?? (trueTarget != null && trueTarget != context.ControlFlowGraph.ExitBlock && block.Successors.Contains(trueTarget) ? trueTarget : null);
                if (falseSuccessor == null) continue;
                var bridge = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
                definition.CilMethodBody!.Instructions.Add(bridge);
                pendingBlockBranchFixups.Add((bridge, falseSuccessor));
            }

            else if (lastInstruction.OpCode != OpCode.Jump && lastInstruction.OpCode != OpCode.Return && lastInstruction.OpCode != OpCode.IndirectJump)
            {
                var successor = block.Successors.FirstOrDefault(s => s != context.ControlFlowGraph.ExitBlock);
                if (successor == null) continue;
                var bridge = new CilInstruction(CilOpCodes.Br, new CilInstructionLabel());
                definition.CilMethodBody!.Instructions.Add(bridge);
                pendingBlockBranchFixups.Add((bridge, successor));
            }
        }
        // Set IL branch targets
        foreach (var kvp in instructionMap)
        {
            var instruction = kvp.Key;
            var il = kvp.Value;

            if (instruction.OpCode == OpCode.Jump || instruction.OpCode == OpCode.ConditionalJump)
            {
                var ilBranch = il.First(i => i.OpCode == CilOpCodes.Br || i.OpCode == CilOpCodes.Brtrue);

                if (instruction.Operands[0] is Block targetBlock)
                {
                    context.AddWarning($"Branch target block not in cfg: {instruction} ({targetBlock})");
                    ilBranch.OpCode = CilOpCodes.Nop;
                    ilBranch.Operand = null;
                    continue;
                }

                var target = (Instruction)instruction.Operands[0];

                if (!instructionMap.ContainsKey(target))
                {
                    context.AddWarning($"Branch target not in ISIL to IL map: {instruction} --- {target}");
                    ilBranch.OpCode = CilOpCodes.Nop;
                    ilBranch.Operand = null;
                    continue;
                }

                ilBranch.Operand = new CilInstructionLabel(instructionMap[target][0]);
            }
        }
        
        foreach (var (branchInstruction, targetBlock) in pendingBlockBranchFixups)
        {
            var target = ResolveBlockEntryInstruction(targetBlock, blockEntryMap);
            if (target == null)
            {
                context.AddWarning($"Unable to resolve branch target block: {targetBlock}");
                branchInstruction.OpCode = CilOpCodes.Nop;
                branchInstruction.Operand = null;
                continue;
            }

            branchInstruction.Operand = new CilInstructionLabel(target);
        }

        // Add analysis warnings
        var instructions = body.Instructions;
        foreach (var warning in context.AnalysisWarnings)
        {
            instructions.Add(CilOpCodes.Ldstr, Diagnostic("Warning: " + warning, definition));
            instructions.Add(CilOpCodes.Call, writeLine);
        }

        // A failed indirect-jump recovery or diagnostic tail must never fall off
        // the end of a CIL body. Preserve the recovered instructions and fail
        // explicitly if execution reaches an unresolved control-flow path.
        if (instructions.Count == 0 || instructions[^1].OpCode.FlowControl is not CilFlowControl.Return and not CilFlowControl.Throw and not CilFlowControl.Branch)
        {
            instructions.Add(CilOpCodes.Ldnull);
            instructions.Add(CilOpCodes.Throw);
        }
        body.MaxStack = System.Math.Min(ushort.MaxValue, instructions.Count);
        if (GenerationDiagnostics.TryGetValue(definition, out var diagnostics))
            context.PutExtraData("IlGenerationIssues", diagnostics.ToArray());
    }

    // Diagnostic strings must not consume the 24-bit user-string token space:
    // overflowing it corrupts unrelated original game literals as well. Keep
    // full details outside the assembly and emit only shared category markers.
    private static string Diagnostic(string message, MethodDefinition method)
    {
        GenerationDiagnostics.GetValue(method, _ => new()).Add(message);
        var separator = message.IndexOf(':');
        var category = separator >= 0 ? message[..separator] : "Unresolved IL generation";
        if (category.Length > 80) category = category[..80];
        return category + ": see il-generation.tsv";
    }

    private static Block? TryResolveJumpTargetBlock(Instruction jumpInstruction, ISILControlFlowGraph cfg)
    {
        if (jumpInstruction.Operands.Count == 0)
            return null;

        if (jumpInstruction.Operands[0] is Block targetBlock)
            return targetBlock;

        if (jumpInstruction.Operands[0] is Instruction targetInstruction)
            return cfg.FindBlockByInstruction(targetInstruction);

        return null;
    }

    private static CilInstruction? ResolveBlockEntryInstruction(Block block,
        Dictionary<Block, CilInstruction> blockEntryMap, HashSet<Block>? visited = null)
    {
        if (blockEntryMap.TryGetValue(block, out var target))
            return target;

        visited ??= [];
        if (!visited.Add(block))
            return null;

        foreach (var successor in block.Successors)
        {
            var resolved = ResolveBlockEntryInstruction(successor, blockEntryMap, visited);
            if (resolved != null)
                return resolved;
        }
        return null;
    }

    private static Dictionary<Instruction, Instruction> PrepareConstructorCalls(MethodAnalysisContext context)
    {
        var result = new Dictionary<Instruction, Instruction>();
        var removed = new HashSet<Instruction>();
        // Stored block order need not match execution order. Plan every proven
        // fusion before emitting a body, so a hot constructor block cannot
        // leave an already-emitted call behind a later cold allocation block.
        foreach (var allocation in context.ControlFlowGraph!.Instructions.Where(instruction => instruction.OpCode == OpCode.Newobj))
        {
            var type = ObjectAllocationRecovery.ResolveType(context, allocation);
            if (ObjectAllocationRecovery.FindConstructorCall(context, allocation, type) is not { } call) continue;
            if (!removed.Add(call)) throw new DecompilerException("A constructor call cannot initialize multiple native allocations");
            var copy = new Instruction(call.Index, call.OpCode, call.Operands.ToList()) { IsVirtualDelegateMethod = call.IsVirtualDelegateMethod };
            result.Add(allocation, copy);
        }
        foreach (var call in removed)
        {
            call.OpCode = OpCode.Nop;
            call.SetOperands();
        }
        return result;
    }

    private static List<CilInstruction> GenerateInstructions(Instruction instruction, MethodAnalysisContext context,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine,
        Dictionary<Instruction, Instruction> constructorCalls)
    {
        var body = method.CilMethodBody!;
        var instructions = body.Instructions;
        var currentCount = instructions.Count;
        var startIndex = instructions.Count;

        var module = method.DeclaringModule!;

        switch (instruction.OpCode)
        {
            case OpCode.Invalid:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Invalid instruction: {instruction}", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.NotImplemented:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Not implemented instruction: {instruction.Operands[0]}", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Interrupt:
            case OpCode.Nop:
                instructions.Add(CilOpCodes.Nop);
                break;

            case OpCode.Move:
            case OpCode.UnknownValue:
                if (instruction.OpCode == OpCode.UnknownValue && instruction.Destination is LocalVariable unavailableLane && unavailableLane.Register.Name.Contains("_SCALAR_LANE_"))
                    throw new DecompilerException("Cannot recover a SIMD lane clobbered by its producing native call");
                if (instruction.OpCode == OpCode.UnknownValue)
                    throw new DecompilerException("Cannot recover native value: " + instruction.Operands[1]);
                if (instruction.Operands[0] is MemoryOperand { IsLocalStorage: true } stackStorage)
                {
                    if (stackStorage.WidthBits == 128)
                    {
                        if (stackStorage.Base is LocalVariable { Register.IsNativeValueStorage: true, Type: { } dst16Type } dst16Local
                            && stackStorage.Addend == 0 && stackStorage.Index == null && stackStorage.Scale == 0
                            && Utils.TypeSizes.UnboxedSize(dst16Type, dst16Type.AppContext.Binary.PointerSizeBytes) == 16
                            && (instruction.Operands[1] is VectorZeroLiteral
                                || DestinationType(instruction.Operands[1]) is { } copied16Val
                                    && NativeMethodInfoDispatchRecovery.SameType(dst16Type, copied16Val))
                            && (dst16Type is GenericInstanceTypeAnalysisContext
                                || NativeStackValueArguments.HasNestedAutoOrGenericLayout(dst16Type)
                                || NativeReferenceValueCopies.ContainsReferences(dst16Type)
                                || NativeStackValueArguments.IsManagedWholeValueLayout(dst16Type)))
                        {
                            NativeAggregateFieldAnalysisContext.CreateWholeValue(dst16Type).RequireManagedLayout();
                            LoadOperand(instruction.Operands[1], method, locals, writeLine, dst16Type);
                            StoreToOperand(dst16Local, method, locals, writeLine);
                            break;
                        }
                        if (stackStorage.Base is LocalVariable { Type: { } nativeRefValue } && NativeReferenceValueCopies.ContainsReferences(nativeRefValue))
                            throw new DecompilerException("Native reference value storage requires a complete managed value copy");
                        if (stackStorage.Base is not LocalVariable { Register.IsNativeValueStorage: true } dstStorageLocal
                            || DestinationType(instruction.Operands[1]) is not { } copiedValue)
                            throw new DecompilerException("Cannot prove native vector value argument storage");
                        if (copiedValue is GenericInstanceTypeAnalysisContext
                            || NativeStackValueArguments.HasNestedAutoOrGenericLayout(copiedValue)
                            || NativeReferenceValueCopies.ContainsReferences(copiedValue)
                            || NativeStackValueArguments.IsManagedWholeValueLayout(copiedValue))
                            NativeAggregateFieldAnalysisContext.CreateWholeValue(copiedValue).RequireManagedLayout();
                        else
                            NativeAggregateFieldAnalysisContext.Create(copiedValue).RequireManagedLayout();
                        LoadNativeMemoryAddress(stackStorage, method, locals, writeLine, copiedValue);
                        LoadOperand(instruction.Operands[1], method, locals, writeLine, copiedValue);
                        instructions.Add(CilOpCodes.Stobj, copiedValue.ToTypeSignature().ToTypeDefOrRef());
                        break;
                    }
                    if (stackStorage.Base is LocalVariable { Type: { } nativeValue } && NativeReferenceValueCopies.ContainsReferences(nativeValue))
                        throw new DecompilerException("Native reference value storage requires a complete managed value copy");
                    LoadNativeMemoryAddress(stackStorage, method, locals, writeLine, context.AppContext.SystemTypes.SystemByteType);
                    LoadScalarStackBits(instruction.Operands[1], stackStorage.WidthBits / 8, method, locals, writeLine);
                    instructions.Add(stackStorage.WidthBits switch
                    {
                        8 => CilOpCodes.Stind_I1, 16 => CilOpCodes.Stind_I2, 32 => CilOpCodes.Stind_I4, 64 => CilOpCodes.Stind_I8,
                        _ => throw new DecompilerException("Cannot recover a non-scalar native stack store"),
                    });
                    break;
                }
                if (instruction.Operands[0] is FieldReference field) // stfld takes instance before value so LoadOperand StoreToOperand doesn't work
                {
                    if (TryInitializeReadonlyReference(instruction, field, context, method, locals, writeLine)) break;
                    if (field.Field is NativeScalarFieldAccessAnalysisContext scalar)
                    {
                        if (scalar.IsManagedReferenceLeaf)
                        {
                            if (DestinationType(instruction.Operands[1]) is { } refSrcType
                                && NativeMethodInfoDispatchRecovery.SameType(refSrcType, scalar.Storage.FieldType))
                            {
                                LoadOperand(instruction.Operands[1], method, locals, writeLine, scalar.Storage.FieldType);
                                StoreToOperand(new FieldReference(scalar.Storage, field.Local, scalar.Storage.Offset), method, locals, writeLine);
                                break;
                            }
                            var leafField = scalar.FieldPath[^1];
                            LoadManagedReferenceLeafAddress(field, method, locals);
                            LoadOperand(instruction.Operands[1], method, locals, writeLine, leafField.FieldType);
                            instructions.Add(CilOpCodes.Stind_Ref);
                            break;
                        }
                        if (TryStorePrivateScalarField(field, instruction.Operands[1], method, locals, writeLine)) break;
                        var pinned = LoadScalarFieldAddress(field, method, locals, pinPointer: true);
                        LoadScalarStackBits(instruction.Operands[1], scalar.WidthBytes, method, locals, writeLine);
                        instructions.Add(scalar.WidthBytes switch { 1 => CilOpCodes.Stind_I1, 2 => CilOpCodes.Stind_I2, 4 => CilOpCodes.Stind_I4, _ => CilOpCodes.Stind_I8 });
                        ReleaseScalarFieldPin(pinned, method);
                        break;
                    }
                    if (field.Field is NativeAggregateFieldAnalysisContext aggregate)
                    {
                        var source = instruction.Operands[1];
                        if (source is not VectorZeroLiteral && DestinationType(source) is { } aggSrcType
                            && !NativeMethodInfoDispatchRecovery.SameType(aggSrcType, aggregate.ValueType))
                        {
                            // Subcase 1: single-field 16B wrapper wrap/unwrap (e.g. UniTask <-> UniTask+Awaiter, GC-ref-safe).
                            if (TryGetSingleFieldChainAtZero(aggregate.ValueType, aggSrcType) is { } wrapChain)
                            {
                                LoadAggregateAddress(field, method, locals);
                                for (var ci = 0; ci < wrapChain.Count - 1; ci++)
                                    instructions.Add(CilOpCodes.Ldflda, wrapChain[ci].ToFieldDescriptor());
                                LoadOperand(source, method, locals, writeLine, aggSrcType);
                                instructions.Add(CilOpCodes.Stfld, wrapChain[^1].ToFieldDescriptor());
                                break;
                            }
                            if (TryGetSingleFieldChainAtZero(aggSrcType, aggregate.ValueType) is { } unwrapChain)
                            {
                                var wrapTmp = new CilLocalVariable(aggSrcType.ToTypeSignature());
                                method.CilMethodBody!.LocalVariables.Add(wrapTmp);
                                LoadOperand(source, method, locals, writeLine, aggSrcType);
                                instructions.Add(CilOpCodes.Stloc, wrapTmp);
                                instructions.Add(CilOpCodes.Ldloca, wrapTmp);
                                for (var ci = 0; ci < unwrapChain.Count - 1; ci++)
                                    instructions.Add(CilOpCodes.Ldflda, unwrapChain[ci].ToFieldDescriptor());
                                instructions.Add(CilOpCodes.Ldfld, unwrapChain[^1].ToFieldDescriptor());
                                StoreToOperand(field, method, locals, writeLine);
                                break;
                            }
                            // Subcase 2: bit-exact dense 16B reference-free aggregate reinterpret (e.g. Vector4 <-> Color).
                            var ptrSz = aggregate.ValueType.AppContext.Binary.PointerSizeBytes;
                            if (aggSrcType.IsValueType && !aggSrcType.IsEnumType
                                && Utils.TypeSizes.UnboxedSize(aggSrcType, ptrSz) == 16
                                && !NativeReferenceValueCopies.ContainsReferences(aggSrcType)
                                && !NativeReferenceValueCopies.ContainsReferences(aggregate.ValueType))
                            {
                                NativeAggregateFieldAnalysisContext.Create(aggSrcType).RequireManagedLayout();
                                NativeAggregateFieldAnalysisContext.Create(aggregate.ValueType).RequireManagedLayout();
                                var srcTmp = new CilLocalVariable(aggSrcType.ToTypeSignature());
                                method.CilMethodBody!.LocalVariables.Add(srcTmp);
                                LoadOperand(source, method, locals, writeLine, aggSrcType);
                                instructions.Add(CilOpCodes.Stloc, srcTmp);
                                instructions.Add(CilOpCodes.Ldloca, srcTmp);
                                instructions.Add(CilOpCodes.Conv_U);
                                instructions.Add(CilOpCodes.Ldobj, aggregate.ValueType.ToTypeSignature().ToTypeDefOrRef());
                                StoreToOperand(field, method, locals, writeLine);
                                break;
                            }
                            throw new DecompilerException("Cannot prove all native aggregate bits from a scalar source");
                        }
                        if (source is not VectorZeroLiteral && DestinationType(source) == null
                            && !(source is MemoryOperand constant && NativeReadOnlyValueConstants.TryRead(constant, aggregate.ValueType.AppContext.Binary, out _)))
                            throw new DecompilerException("Cannot prove all native aggregate bits from a scalar source");
                        LoadOperand(source, method, locals, writeLine, aggregate.ValueType);
                        StoreToOperand(field, method, locals, writeLine);
                        break;
                    }
                    if (field.Field is NativeFieldSpanAnalysisContext)
                    {
                        LoadFieldSpanWord(instruction.Operands[1], method, locals, writeLine);
                        StoreToOperand(field, method, locals, writeLine);
                        break;
                    }
                    if (TryStoreScalarFieldBits(field, instruction.Operands[1], method, locals, writeLine)) break;
                    if (NativePropertyFieldReads.IsPrivateOutsideOwner(field, method))
                    {
                        LoadOperand(instruction.Operands[1], method, locals, writeLine, field.Field.FieldType);
                        StoreToOperand(field, method, locals, writeLine);
                        break;
                    }
                    if (!field.Field.IsStatic)
                        LoadFieldOwner(field.Local, method, locals);

                    LoadOperand(instruction.Operands[1], method, locals, writeLine, field.Field.FieldType);
                    instructions.Add(field.Field.IsStatic ? CilOpCodes.Stsfld : CilOpCodes.Stfld, field.Field.ToFieldDescriptor());
                    break;
                }

                // stelem needs array and index before the value, so like stfld it can't go through LoadOperand/StoreToOperand.
                // This also lets ILSpy handle it as a proper array initializer
                if (instruction.Operands[0] is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } stored } } target)
                {
                    LoadLocal(target.Array, method, locals);
                    LoadOperand(target.Index, method, locals, writeLine);
                    if (DestinationType(target.Index)?.FullName is "System.Int64" or "System.UInt64")
                        instructions.Add(CilOpCodes.Conv_I);
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, stored);
                    instructions.Add(CilOpCodes.Stelem, stored.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }

                if (instruction.Operands[0] is MemoryOperand { IsFloatingPoint: false, WidthBits: 8 or 16 or 32 or 64 } scalarMemory
                    && NativeMemoryStorageType(scalarMemory) is { } physical && NativeScalarValueLayout.Width(physical) != null
                    && DestinationType(instruction.Operands[1]) is { IsValueType: true, IsEnumType: false } scalarValue
                    && scalarValue.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                    && scalarValue.AppContext.InstructionSet is InstructionSets.X86InstructionSet
                    && NativeScalarValueLayout.Width(scalarValue) == null)
                {
                    // A native store consumes register bits, even when that
                    // register carries a small value type. Copy only the
                    // proven prefix; converting the whole struct is invalid
                    // CIL and does not describe the native byte write.
                    if (NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(scalarValue, true, out var plan)
                        && plan.DefinedBytes.Take(scalarMemory.WidthBits / 8).Any(defined => !defined))
                        throw new DecompilerException("Cannot prove padding bytes in a native scalar store");
                    LoadScalarStackBits(instruction.Operands[1], scalarMemory.WidthBits / 8, method, locals, writeLine);
                    StoreToOperand(scalarMemory, method, locals, writeLine);
                    break;
                }

                if (instruction.Operands[0] is MemoryOperand { Index: null, Addend: 0, Scale: 0, Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } } byRefTarget } byRefMemory)
                {
                    if (NativeIntegerReferenceMemoryType(byRefMemory) != null)
                    {
                        // Only a reference proven null at this store has known
                        // integer bits. Other managed references remain unsupported.
                        var bits = instruction.Operands[1];
                        if (bits is LocalVariable reference && NonNullReceiverProof.ProveNull(context, instruction, reference))
                            bits = new Immediate(0);
                        LoadScalarStackBits(bits, byRefMemory.WidthBits / 8, method, locals, writeLine);
                        StoreToOperand(byRefMemory, method, locals, writeLine);
                        break;
                    }
                    LoadLocal(byRefTarget, method, locals);
                    // A native integer store to float storage copies its bits;
                    // converting the integer numerically changes the value.
                    if (!byRefMemory.IsFloatingPoint && IsNativeIntegerValue(instruction.Operands[1])
                        && byRefMemory.WidthBits > 0 && referent.FullName is "System.Single" or "System.Double")
                    {
                        if (byRefMemory.WidthBits is not (8 or 16 or 32 or 64)
                            || byRefMemory.WidthBits > (referent.FullName == "System.Single" ? 32 : 64))
                            throw new DecompilerException("Native integer store exceeds floating reference storage");
                        LoadIntegerBits(instruction.Operands[1], method, locals, writeLine);
                        instructions.Add(byRefMemory.WidthBits == 64 ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_U4);
                        instructions.Add(byRefMemory.WidthBits switch { 8 => CilOpCodes.Stind_I1, 16 => CilOpCodes.Stind_I2, 32 => CilOpCodes.Stind_I4, _ => CilOpCodes.Stind_I8 });
                        break;
                    }
                    LoadOperand(instruction.Operands[1], method, locals, writeLine, referent);
                    instructions.Add(referent.IsValueType
                        ? new CilInstruction(CilOpCodes.Stobj, referent.ToTypeSignature().ToTypeDefOrRef())
                        : new CilInstruction(CilOpCodes.Stind_Ref));
                    break;
                }

                LoadOperand(instruction.Operands[1], method, locals, writeLine, DestinationType(instruction.Operands[0]));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IntegerInsert:
                EmitIntegerInsert(instruction, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IntegerExtract:
                EmitIntegerExtract(instruction, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.FloatExtract:
                EmitFloatExtract(instruction, context, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.VectorCompose:
                EmitVectorCompose(instruction, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.FloatToInteger:
                EmitFloatToInteger(instruction, context, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IntegerToFloat:
            case OpCode.FloatConvert:
                EmitScalarFloatConversion(instruction, context, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.FloatArithmetic:
                if (instruction.Operands is not [_, var floatLeft, var floatRight, Immediate { Value: >= 0 and <= 3 } floatOperation,
                    Immediate { Value: 32 or 64 } floatPrecision])
                    throw new DecompilerException("Invalid native scalar floating arithmetic");
                foreach (var input in new[] { floatLeft, floatRight })
                    EmitScalarFloatConversion(new Instruction(-1, OpCode.FloatConvert, instruction.Operands[0], input, floatPrecision, floatPrecision),
                        context, method, locals, writeLine);
                instructions.Add(floatOperation.Value switch { 0 => CilOpCodes.Add, 1 => CilOpCodes.Sub, 2 => CilOpCodes.Mul, _ => CilOpCodes.Div });
                instructions.Add(floatPrecision.Value == 32 ? CilOpCodes.Conv_R4 : CilOpCodes.Conv_R8);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.FloatSqrt:
                if (instruction.Operands is not [_, var sqrtInput, Immediate { Value: 32 or 64 } sqrtPrecision])
                    throw new DecompilerException("Invalid native scalar floating square root");
                EmitScalarFloatConversion(new Instruction(-1, OpCode.FloatConvert, instruction.Operands[0], sqrtInput, sqrtPrecision, sqrtPrecision),
                    context, method, locals, writeLine);
                if (sqrtPrecision.Value == 32) instructions.Add(CilOpCodes.Conv_R8);
                var mathSqrt = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Math")
                    .CreateMemberReference("Sqrt", MethodSignature.CreateStatic(module.CorLibTypeFactory.Double, [module.CorLibTypeFactory.Double]));
                instructions.Add(CilOpCodes.Call, mathSqrt);
                if (sqrtPrecision.Value == 32) instructions.Add(CilOpCodes.Conv_R4);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Int32ToFloatSingle:
                EmitInt32ToFloatSingle(instruction, context, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.PackFloat32Pair:
                LoadScalarFieldBits(instruction.Operands[1], 4, method, locals, writeLine);
                instructions.Add(CilOpCodes.Conv_U4); instructions.Add(CilOpCodes.Conv_U8);
                LoadScalarFieldBits(instruction.Operands[2], 4, method, locals, writeLine);
                instructions.Add(CilOpCodes.Conv_U4); instructions.Add(CilOpCodes.Conv_U8);
                instructions.Add(CilOpCodes.Ldc_I4, 32); instructions.Add(CilOpCodes.Shl); instructions.Add(CilOpCodes.Or);
                var packedBits = new CilLocalVariable(module.CorLibTypeFactory.UInt64);
                method.CilMethodBody!.LocalVariables.Add(packedBits);
                instructions.Add(CilOpCodes.Stloc, packedBits); instructions.Add(CilOpCodes.Ldloca, packedBits);
                instructions.Add(CilOpCodes.Ldind_R8);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.FloatBitwise:
                EmitFloatingBitwise(instruction, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IntegerCompareFlag:
            case OpCode.IntegerTestFlag:
                EmitIntegerFlag(instruction, context, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.FloatCompareFlag:
                EmitFloatFlag(instruction, context, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.NewArr:
                EmitNewArray(instruction, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.GetType:
                if (instruction.Operands[1] is TypeAnalysisContext typeToken)
                    LoadOperand(typeToken, method, locals, writeLine, context.AppContext.SystemTypes.SystemTypeType);
                else
                {
                    LoadOperand(instruction.Operands[1], method, locals, writeLine);
                    var objectGetType = module.CorLibTypeFactory.CorLibScope
                        .CreateTypeReference("System", "Object")
                        .CreateMemberReference("GetType", MethodSignature.CreateInstance(
                            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false)));
                    instructions.Add(CilOpCodes.Callvirt, objectGetType);
                }
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.IsInst:
                if (instruction.Operands is not [_, TypeAnalysisContext testedType, var testedObject] || !KeyFunctionRecovery.IsInstTarget(testedType))
                    throw new DecompilerException("Cannot recover type test without a valid managed type token");
                LoadOperand(testedObject, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                instructions.Add(CilOpCodes.Isinst, testedType.ToTypeSignature().ToTypeDefOrRef());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.CastClass:
                if (instruction.Operands is not [_, TypeAnalysisContext castType, var castObject] || !KeyFunctionRecovery.IsInstTarget(castType) || castType.IsValueType)
                    throw new DecompilerException("Cannot recover type cast without a valid managed reference type token");
                LoadOperand(castObject, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                instructions.Add(castType is GenericParameterTypeAnalysisContext ? CilOpCodes.Unbox_Any : CilOpCodes.Castclass,
                    castType.ToTypeSignature().ToTypeDefOrRef());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.UnboxAny:
                if (instruction.Operands is not [_, TypeAnalysisContext unboxType, var boxedObject] || !KeyFunctionRecovery.IsInstTarget(unboxType) || !unboxType.IsValueType)
                    throw new DecompilerException("Cannot recover unboxing without a valid managed value type token");
                LoadOperand(boxedObject, method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                instructions.Add(CilOpCodes.Unbox_Any, unboxType.ToTypeSignature().ToTypeDefOrRef());
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.GetElementType:
                if (instruction.Operands[1] is not LocalVariable { Type.FullName: "System.Type" })
                    throw new DecompilerException("Cannot recover an array element type without its managed runtime type");
                LoadOperand(instruction.Operands[1], method, locals, writeLine);
                var getElementType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type")
                    .CreateMemberReference("GetElementType", MethodSignature.CreateInstance(
                        module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false)));
                instructions.Add(CilOpCodes.Callvirt, getElementType);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.DynamicIsInst:
                if (instruction.Operands is not [_, LocalVariable { Type.FullName: "System.Type" }, _])
                    throw new DecompilerException("Cannot recover a dynamic type test without its managed runtime type");
                var testedValue = new CilLocalVariable(module.CorLibTypeFactory.Object);
                method.CilMethodBody!.LocalVariables.Add(testedValue);
                LoadOperand(instruction.Operands[2], method, locals, writeLine, context.AppContext.SystemTypes.SystemObjectType);
                instructions.Add(CilOpCodes.Stloc, testedValue);
                LoadOperand(instruction.Operands[1], method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldloc, testedValue);
                var isInstance = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type")
                    .CreateMemberReference("IsInstanceOfType", MethodSignature.CreateInstance(module.CorLibTypeFactory.Boolean, [module.CorLibTypeFactory.Object]));
                instructions.Add(CilOpCodes.Callvirt, isInstance);
                var noMatch = new CilInstruction(CilOpCodes.Ldnull);
                var dynamicDone = new CilInstruction(CilOpCodes.Nop);
                instructions.Add(CilOpCodes.Brfalse, noMatch.CreateLabel());
                instructions.Add(CilOpCodes.Ldloc, testedValue);
                instructions.Add(CilOpCodes.Br, dynamicDone.CreateLabel());
                instructions.Add(noMatch);
                instructions.Add(dynamicDone);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.NullCheck:
                LoadOperand(instruction.Operands[0], method, locals, writeLine);
                if (DestinationType(instruction.Operands[0]) is GenericParameterTypeAnalysisContext nullCheckedGp)
                    instructions.Add(CilOpCodes.Box, nullCheckedGp.ToTypeSignature().ToTypeDefOrRef());
                var checkedObject = new CilInstruction(CilOpCodes.Nop);
                instructions.Add(CilOpCodes.Brtrue, checkedObject.CreateLabel());
                if (instruction.Operands is [_, MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true,
                        Parameters.Count: 0, DeclaringType: { } checkedExceptionType } checkedCtor]
                    && IsExceptionType(checkedExceptionType))
                    instructions.Add(CilOpCodes.Newobj, checkedCtor.ToMethodDescriptor());
                else if (instruction.Operands.Count == 1)
                    instructions.Add(CilOpCodes.Ldnull);
                else
                    throw new DecompilerException("Cannot recover a null check without its exact exception constructor");
                instructions.Add(CilOpCodes.Throw);
                instructions.Add(checkedObject);
                break;

            case OpCode.CompareExchange:
                EmitCompareExchange(instruction, context, method, locals, writeLine);
                break;

            case OpCode.AtomicOr:
                EmitAtomicOr(instruction, context, method, locals, writeLine);
                break;

            case OpCode.MemoryBarrier:
                var barrierFactory = OriginalCoreFactory(context);
                var memoryBarrier = barrierFactory.CorLibScope.CreateTypeReference("System.Threading", "Thread")
                    .CreateMemberReference("MemoryBarrier", MethodSignature.CreateStatic(barrierFactory.Void));
                instructions.Add(CilOpCodes.Call, memoryBarrier);
                break;

            case OpCode.RunClassConstructor:
                var initializedType = (TypeAnalysisContext)instruction.Operands[0];
                instructions.Add(CilOpCodes.Ldtoken, initializedType.ToTypeSignature().ToTypeDefOrRef());
                var initializerFactory = OriginalCoreFactory(context);
                var classInitializer = initializerFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
                    .CreateMemberReference("RunClassConstructor", MethodSignature.CreateStatic(initializerFactory.Void,
                        [initializerFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
                instructions.Add(CilOpCodes.Call, classInitializer);
                break;

            case OpCode.Newobj:
                var allocatedType = ObjectAllocationRecovery.ResolveType(context, instruction);
                ObjectAllocationRecovery.RequireInitializedHierarchy(context, instruction, allocatedType);
                var allocationFactory = OriginalCoreFactory(context);
                if (instruction.NativeAllocatorInitializesClass)
                {
                    // The native API runs this cctor within allocation. CLR
                    // allocators can defer BeforeFieldInit types; retain the
                    // managed initialization effects at the original position.
                    instructions.Add(CilOpCodes.Ldtoken, allocatedType.ToTypeSignature().ToTypeDefOrRef());
                    var allocationInitializer = allocationFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
                        .CreateMemberReference("RunClassConstructor", MethodSignature.CreateStatic(allocationFactory.Void,
                            [allocationFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
                    instructions.Add(CilOpCodes.Call, allocationInitializer);
                }
                if (constructorCalls.TryGetValue(instruction, out var constructorCall) && constructorCall.Operands[0] is MethodAnalysisContext constructor)
                {
                    // Operands run [ctor, newObject, arguments..., methodInfo], so take only as many as
                    // the constructor declares (i.e. drop methodInfo)
                    var constructorArgs = constructorCall.Operands.Skip(ConstructorReceiverIndex(constructorCall) + 1).Take(constructor.Parameters.Count).ToList();
                    if (allocatedType.IsDelegate)
                    {
                        if (constructorArgs is not [var targetArg, RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } boundMethod }]
                            || constructor.Parameters.Count != 2
                            || constructor.Parameters[0].ParameterType.FullName != "System.Object"
                            || constructor.Parameters[1].ParameterType.FullName != "System.IntPtr")
                            throw new DecompilerException("Cannot prove a delegate target method for delegate allocation");
                        if (constructorCall.IsVirtualDelegateMethod)
                        {
                            if (boundMethod.IsStatic || !boundMethod.IsVirtual)
                                throw new DecompilerException("Cannot prove a virtual instance method for ldvirtftn delegate allocation");
                            if (targetArg is Immediate { Value: 0 }
                                || targetArg is not (LocalVariable or FieldReference or ArrayAccess))
                                throw new DecompilerException("Cannot prove a managed reference target for virtual delegate allocation");
                            var targetType = DestinationType(targetArg);
                            if (targetType == null || targetType.IsValueType
                                || boundMethod.DeclaringType == null || boundMethod.DeclaringType.IsValueType
                                || !NativeMethodInfoDispatchRecovery.Compatible(targetArg, boundMethod.DeclaringType))
                                throw new DecompilerException("Cannot prove a compatible managed reference target for virtual delegate allocation");
                            LoadOperand(targetArg, method, locals, writeLine, boundMethod.DeclaringType);
                            instructions.Add(CilOpCodes.Dup);
                            instructions.Add(CilOpCodes.Ldvirtftn, boundMethod.ToMethodDescriptor());
                        }
                        else
                        {
                            if (!boundMethod.IsStatic && boundMethod.IsVirtual)
                                throw new DecompilerException("Cannot prove virtual vs non-virtual delegate binding from native MethodInfo");
                            if (boundMethod.IsStatic && targetArg is not Immediate { Value: 0 })
                                throw new DecompilerException("Cannot prove a null target for static delegate allocation");
                            if (!boundMethod.IsStatic)
                            {
                                if (targetArg is Immediate { Value: 0 }
                                    || targetArg is not (LocalVariable or FieldReference or ArrayAccess))
                                    throw new DecompilerException("Cannot prove a managed reference target for instance delegate allocation");
                                var targetType = DestinationType(targetArg);
                                if (targetType == null || targetType.IsValueType
                                    || boundMethod.DeclaringType == null || boundMethod.DeclaringType.IsValueType
                                    || !NativeMethodInfoDispatchRecovery.Compatible(targetArg, boundMethod.DeclaringType))
                                    throw new DecompilerException("Cannot prove a compatible managed reference target for instance delegate allocation");
                                LoadOperand(targetArg, method, locals, writeLine, constructor.Parameters[0].ParameterType);
                            }
                            else
                            {
                                instructions.Add(CilOpCodes.Ldnull);
                            }
                            instructions.Add(CilOpCodes.Ldftn, boundMethod.ToMethodDescriptor());
                        }
                    }
                    else
                    {
                        for (var i = 0; i < constructorArgs.Count; i++)
                            LoadOperand(constructorArgs[i], method, locals, writeLine, constructor.Parameters[i].ParameterType);
                    }

                    instructions.Add(CilOpCodes.Newobj, constructor.ToMethodDescriptor());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);

                }
                else if (allocatedType.IsDelegate)
                {
                    throw new DecompilerException("Cannot prove a fused constructor call for delegate allocation");
                }
                else
                {
                    var allocationType = allocationFactory.CorLibScope.CreateTypeReference("System", "Type");
                    instructions.Add(CilOpCodes.Ldtoken, allocatedType.ToTypeSignature().ToTypeDefOrRef());
                    instructions.Add(CilOpCodes.Call, allocationType.CreateMemberReference("GetTypeFromHandle",
                        MethodSignature.CreateStatic(allocationType.ToTypeSignature(false),
                            [allocationFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)])));
                    var allocator = allocationFactory.CorLibScope.CreateTypeReference("System.Runtime.Serialization", "FormatterServices")
                        .CreateMemberReference("GetUninitializedObject", MethodSignature.CreateStatic(allocationFactory.Object,
                            [allocationType.ToTypeSignature(false)]));
                    instructions.Add(CilOpCodes.Call, allocator);
                    instructions.Add(CilOpCodes.Castclass, allocatedType.ToTypeSignature().ToTypeDefOrRef());
                    StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                }
                break;

            case OpCode.Box:
                if (instruction.Operands is [_, TypeAnalysisContext boxedType, var boxedValue])
                {
                    // il2cpp_value_box takes the value by address, but IL boxes it by value
                    if (boxedValue is AddressOf { Target: MemoryOperand { IsLocalStorage: true } bytes })
                    {
                        if (NativeScalarValueLayout.Width(boxedType) is not { } boxedWidth || bytes.WidthBits != boxedWidth * 8)
                            throw new DecompilerException("Cannot prove the scalar boxing read width");
                        LoadNativeMemoryAddress(bytes, method, locals, writeLine, boxedType);
                        instructions.Add(CilOpCodes.Ldobj, boxedType.ToTypeSignature().ToTypeDefOrRef());
                    }
                    else LoadOperand(boxedValue is AddressOf { Target: LocalVariable byRef } ? byRef : boxedValue, method, locals, writeLine, boxedType);
                    instructions.Add(CilOpCodes.Box, boxedType.ToTypeSignature().ToTypeDefOrRef());
                }
                else
                    throw new DecompilerException("Cannot recover boxing without a managed type and value");

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.NewException:
                if (instruction.Operands is [LocalVariable, MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters.Count: 0, DeclaringType: { } constructedType } defaultCtor]
                    && IsExceptionType(constructedType))
                {
                    instructions.Add(CilOpCodes.Newobj, defaultCtor.ToMethodDescriptor());
                }
                else if (instruction.Operands is [LocalVariable, MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters: [{ ParameterType.FullName: "System.String" }], DeclaringType: { } messageExceptionType } stringCtor, StringLiteral messageLiteral]
                    && IsExceptionType(messageExceptionType))
                {
                    instructions.Add(CilOpCodes.Ldstr, messageLiteral.Value);
                    instructions.Add(CilOpCodes.Newobj, stringCtor.ToMethodDescriptor());
                }
                else if (instruction.Operands is [LocalVariable, MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters: [{ ParameterType.FullName: "System.String" }, { ParameterType.FullName: "System.String" }], DeclaringType: { } twoArgExceptionType } twoStringCtor, StringLiteral firstArgLiteral, StringLiteral secondArgLiteral]
                    && IsExceptionType(twoArgExceptionType))
                {
                    instructions.Add(CilOpCodes.Ldstr, firstArgLiteral.Value);
                    instructions.Add(CilOpCodes.Ldstr, secondArgLiteral.Value);
                    instructions.Add(CilOpCodes.Newobj, twoStringCtor.ToMethodDescriptor());
                }
                else
                    throw new DecompilerException("Cannot recover exception construction without its exact constructor");
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Throw:
                if (instruction.Operands is [MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true, Parameters.Count: 0, DeclaringType: { } defaultExceptionType } throwCtor]
                    && IsExceptionType(defaultExceptionType))
                    instructions.Add(CilOpCodes.Newobj, throwCtor.ToMethodDescriptor());
                else if (instruction.Operands is [TypeAnalysisContext exceptionType]
                    && IsExceptionType(exceptionType)
                    && exceptionType.Methods.FirstOrDefault(m => m.Name == ".ctor" && m.Parameters.Count == 0) is { } exceptionCtor)
                    instructions.Add(CilOpCodes.Newobj, exceptionCtor.ToMethodDescriptor());
                else if (instruction.Operands is [LocalVariable or FieldReference or ArrayAccess]
                    && DestinationType(instruction.Operands[0]) is { } thrownType && IsExceptionType(thrownType))
                    LoadOperand(instruction.Operands[0], method, locals, writeLine); // an already-constructed exception
                else if (instruction.Operands is [Immediate { Value: 0 }])
                    instructions.Add(CilOpCodes.Ldnull);
                else
                    throw new DecompilerException("Cannot recover throwing without a known exception value or constructor");

                instructions.Add(CilOpCodes.Throw);
                break;

            case OpCode.Phi:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Phi opcodes should not exist at this point in decompilation ({instruction})", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Call:
            case OpCode.CallVoid:
                if (NativeRegisteredExceptionRecovery.TryEmit(context, instruction, method)) break;
                if (TryEmitNativeSpanClear(context, instruction, method, locals, writeLine)) break;
                if (TryEmitNativeMemoryFill(context, instruction, method, locals, writeLine)) break;
                if (instruction.Operands[0] is not MethodAnalysisContext targetMethod)
                {
                    if (instruction.Operands[0] is Immediate targetAddress)
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Method not found @{targetAddress.UnsignedValue:X}", method));
                    else // Probably key function. Just the target, the full operand dump is huge and blows the 16MB #US heap limit
                        instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Unknown call target operand: {instruction.Operands[0]}", method));

                    instructions.Add(CilOpCodes.Call, writeLine);
                    break;
                }

                if (instruction.ManagedCallTarget != null && (!ReferenceEquals(instruction.ManagedCallTarget, targetMethod)
                    || instruction.HasNativeReturnBuffer || instruction.NativeArgumentRegisters != null || instruction.NativeStackArgumentOffsets != null))
                    throw new DecompilerException("Recovered managed operation no longer matches its proven target");
                var nativeBufferCall = instruction.ManagedCallTarget == null && (NativeReturnBufferMethods.UsesBuffer(targetMethod)
                    || (context is OpenGenericSharedMethodAnalysisContext
                        && instruction.HasNativeReturnBuffer
                        && context.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBufferInCaller(targetMethod, context) == true));
                if (instruction.HasNativeReturnBuffer && !nativeBufferCall)
                    throw new DecompilerException("Native return-buffer call disagrees with the resolved signature");
                if (nativeBufferCall && !instruction.HasNativeReturnBuffer)
                    throw new DecompilerException("Cannot recover a native structure return without its hidden buffer");
                var useDirectManagedStore = nativeBufferCall && (
                    !NativeReturnBufferMethods.UsesBuffer(targetMethod)
                    || (targetMethod is ConcreteGenericMethodAnalysisContext cgm && !NativeReturnBufferMethods.UsesBuffer(cgm.BaseMethodContext))
                    || targetMethod.GetExtraData<string>("NativeReturnBufferUnavailable") != null);
                // A value-type owner identifies the exact implementation. Its
                // receiver is a managed address even when the native call was
                // indirect. Constrained callvirt to a nonvirtual struct member
                // can box the receiver instead of preserving its storage.
                var managedVirtualCall = instruction.IsVirtualCall && targetMethod.DeclaringType?.IsValueType != true;
                var importedMethod = nativeBufferCall && !useDirectManagedStore
                    ? NativeReturnBufferMethods.GetDescriptor(targetMethod)
                    : RecoveredMethodAccessors.GetDescriptor(targetMethod, method, managedVirtualCall, context, instruction);
                if (targetMethod.Name == ".ctor" && instruction.OpCode == OpCode.Call && instruction.Operands[1] is LocalVariable constructorResult
                    && context.ControlFlowGraph!.Instructions.Any(i => DeadCodeEliminator.UsedLocals(i).Contains(constructorResult)))
                    throw new DecompilerException("Cannot recover an observed void constructor result");

                if (TryEmitExistingObjectConstructor(instruction, targetMethod, context, method, locals, writeLine)) break;

                CilLocalVariable? directBufferAddr = null;
                if (useDirectManagedStore)
                {
                    directBufferAddr = new CilLocalVariable(targetMethod.ReturnType.ToTypeSignature().MakeByReferenceType());
                    method.CilMethodBody!.LocalVariables.Add(directBufferAddr);
                    LoadOperand(instruction.NativeReturnBuffer!, method, locals, writeLine, new ByRefTypeAnalysisContext(targetMethod.ReturnType));
                    instructions.Add(CilOpCodes.Stloc, directBufferAddr);
                    instructions.Add(CilOpCodes.Ldloc, directBufferAddr);
                }

                var thisParamIndex = instruction.OpCode == OpCode.Call ? 2 : 1;
                TypeAnalysisContext? constrainedType = null;

                if (!targetMethod.IsStatic) // Load 'this' param
                {
                    if ((instruction.Operands.Count - 1) >= thisParamIndex)
                    {
                        var receiver = instruction.Operands[thisParamIndex];
                        if (managedVirtualCall)
                            constrainedType = receiver switch
                            {
                                AddressOf { Target: LocalVariable { Type: { } valueType } } => valueType,
                                AddressOf { Target: FieldReference receiverField } => receiverField.Field.FieldType,
                                AddressOf { Target: ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } } => array.ElementType,
                                LocalVariable { Type: ByRefTypeAnalysisContext reference } => reference.ElementType,
                                LocalVariable { Type: { IsValueType: true } valueType } => valueType,
                                LocalVariable { Type: GenericParameterTypeAnalysisContext gpType } => gpType,
                                _ => null,
                            };
                        if (constrainedType != null && receiver is LocalVariable { Type: { IsValueType: true } or GenericParameterTypeAnalysisContext } value)
                            LoadLocalAddress(value, method, locals);
                        else if (targetMethod.DeclaringType is { IsValueType: true } valueOwner)
                        {
                            // A direct value-type call also consumes the address
                            // of its receiver, including a by-value formal's storage.
                            if (TryLoadScalarValueReceiverAddress(receiver, valueOwner, method, locals, writeLine))
                            {
                                // The native pointer names an exact leading field.
                            }
                            else if (receiver is LocalVariable { Type: { } receiverType } receiverLocal
                                && NativeMethodInfoDispatchRecovery.SameType(receiverType, valueOwner))
                                LoadLocalAddress(receiverLocal, method, locals);
                            else if (receiver is FieldReference or ArrayAccess
                                && DestinationType(receiver) is { } receiverValue
                                && NativeMethodInfoDispatchRecovery.SameType(receiverValue, valueOwner))
                                LoadOperand(new AddressOf(receiver), method, locals, writeLine, new ByRefTypeAnalysisContext(valueOwner));
                            else
                                LoadOperand(receiver, method, locals, writeLine, new ByRefTypeAnalysisContext(valueOwner));
                        }
                        else
                            LoadOperand(receiver, method, locals, writeLine, targetMethod.DeclaringType);
                    }
                    else
                        throw new DecompilerException("Cannot recover instance call with a missing receiver");
                }

                if (nativeBufferCall && !useDirectManagedStore)
                    LoadOperand(instruction.NativeReturnBuffer!, method, locals, writeLine, new ByRefTypeAnalysisContext(targetMethod.ReturnType));

                // Load normal params
                var callParamIndex = instruction.OpCode == OpCode.Call ? (targetMethod.IsStatic ? 2 : 3) : (targetMethod.IsStatic ? 1 : 2);
                // A call whose target was only identified after lifting still carries the operands the
                // unknown-callee convention gave it, which may be fewer than the method actually takes.
                // A balanced stack is not evidence for an argument's value.
                var availableArgs = instruction.Operands.Count - callParamIndex - (instruction.HasNativeReturnBuffer ? 1 : 0);
                if (availableArgs < targetMethod.Parameters.Count)
                    throw new DecompilerException($"Cannot recover {(targetMethod.Name == ".ctor" ? "constructor" : "method")} call with missing arguments");
                for (var i = 0; i < targetMethod.Parameters.Count; i++)
                {
                    var parameterType = targetMethod.Parameters[i].ParameterType;

                    LoadOperand(instruction.Operands[callParamIndex + i], method, locals, writeLine, parameterType, allowZeroDefaultRefStruct: true);
                }

                if (constrainedType != null && importedMethod.Signature!.HasThis)
                    instructions.Add(CilOpCodes.Constrained, constrainedType.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(managedVirtualCall && importedMethod.Signature!.HasThis ? CilOpCodes.Callvirt : CilOpCodes.Call, importedMethod);

                // the lifter's guess at whether the callee returns anything can disagree with the
                // signature we later resolved, so go by the signature and balance the stack
                if (useDirectManagedStore)
                {
                    instructions.Add(CilOpCodes.Stobj, targetMethod.ReturnType.ToTypeSignature().ToTypeDefOrRef());
                    if (instruction.OpCode == OpCode.Call)
                    {
                        instructions.Add(CilOpCodes.Ldloc, directBufferAddr!);
                        StoreToOperand(instruction.Operands[1], method, locals, writeLine);
                    }
                }
                else if (!targetMethod.IsVoid)
                {
                    if (instruction.OpCode == OpCode.Call)
                        StoreToOperand(instruction.Operands[1], method, locals, writeLine);
                    else
                        instructions.Add(CilOpCodes.Pop);
                }

                break;

            case OpCode.IndirectCall:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Indirect call: {instruction.Operands[0]} (should have been resolved before IL gen)", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.Return:
                if (!context.IsVoid)
                {
                    if (instruction.Operands.Count == 1)
                        LoadOperand(instruction.Operands[0], method, locals, writeLine, context.ReturnType);
                    else
                        throw new DecompilerException("Cannot recover a non-void return with a missing value");
                }
                instructions.Add(CilOpCodes.Ret);
                break;

            case OpCode.Jump:
                instructions.Add(CilOpCodes.Br, new CilInstructionLabel());
                break;

            case OpCode.ConditionalJump:
                LoadOperand(instruction.Operands[1], method, locals, writeLine);
                instructions.Add(CilOpCodes.Brtrue, new CilInstructionLabel());
                break;

            case OpCode.IndirectJump:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Indirect jump: {instruction.Operands[0]} (should have been resolved before IL gen)", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.ShiftStack:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Stack shift: {instruction} (stack analysis should have removed these)", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;

            case OpCode.MultiplyLow:
            case OpCode.MultiplyHighSigned:
            case OpCode.MultiplyHighUnsigned:
                EmitWideMultiply(instruction, method, locals, writeLine);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.DivideWideUnsigned:
            case OpCode.DivideWideSigned:
                var divisionWidth = (int)((Immediate)instruction.Operands[4]).Value;
                if (divisionWidth is not (8 or 16 or 32 or 64))
                    throw new DecompilerException("Invalid double-width integer division width");
                for (var operand = 1; operand <= 3; operand++)
                {
                    // DIV/IDIV consume the dividend and divisor register bits,
                    // including values carried by a small native aggregate.
                    var source = instruction.Operands[operand];
                    if (!TryLoadScalarRegisterBits(source, divisionWidth, method, locals, writeLine))
                    {
                        if (DestinationType(source) is { } sourceType && !IsNativeIntegerType(sourceType))
                            throw new DecompilerException("Cannot prove native integer division operand bits");
                        LoadIntegerBits(source, method, locals, writeLine);
                    }
                    instructions.Add(CilOpCodes.Conv_U8);
                }
                instructions.Add(CilOpCodes.Ldc_I4, divisionWidth);
                instructions.Add(CilOpCodes.Call, IntegerDivisionEmitter.GetMethod(module, instruction.OpCode == OpCode.DivideWideSigned));
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.CheckEqual:
            case OpCode.CheckGreater:
            case OpCode.CheckLess:
            case OpCode.CheckNotEqual:
            case OpCode.CheckGreaterOrEqual:
            case OpCode.CheckLessOrEqual:

            case OpCode.Add:
            case OpCode.Subtract:
            case OpCode.Multiply:
            case OpCode.Divide:
            case OpCode.Modulo:

            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:

            case OpCode.And:
            case OpCode.Or:
            case OpCode.Xor:
                // klass pointer read => GetType
                if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
                    && TryEmitExactTypeComparison(instruction, method, locals, writeLine))
                    break;

                var isNumericOp = instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply
                    or OpCode.Divide or OpCode.Modulo or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                    or OpCode.And or OpCode.Or or OpCode.Xor;
                if (isNumericOp && instruction.Operands.Skip(1).Any(operand => operand is StringLiteral))
                    throw new DecompilerException("Cannot recover an invalid string literal in a native numeric operation");
                if (instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor
                    && (DestinationType(instruction.Operands[0])?.FullName is "System.Single" or "System.Double"
                        || instruction.Operands.Skip(1).Any(operand => operand is FloatLiteral or DoubleLiteral
                            || DestinationType(operand)?.FullName is "System.Single" or "System.Double")))
                    throw new DecompilerException("Floating bitwise operation requires proven native scalar lanes");
                var (conv1, conv2) = FloatOperandConversions(instruction);
                var hasFloatConversion = conv1 != null || conv2 != null;
                var enumArithmetic = !hasFloatConversion && instruction.OpCode is (OpCode.Add or OpCode.Subtract or OpCode.Multiply)
                    && (IsPromotedEnum(instruction.Operands[1]) || IsPromotedEnum(instruction.Operands[2]));
                var scalarArithmetic = isNumericOp && (IsNativeScalarAggregate(instruction.Operands[1])
                    || IsNativeScalarAggregate(instruction.Operands[2]));
                if (scalarArithmetic && hasFloatConversion)
                    throw new DecompilerException("Cannot recover scalar register bits in floating arithmetic");
                var pointerDifference = LocalVariables.IsNativePointerDifference(instruction);
                var pointerDifference32 = pointerDifference && context.AppContext.Binary.is32Bit;
                var pointerArithmetic = !hasFloatConversion && !pointerDifference
                    && LocalVariables.TryGetNativePointerArithmeticType(instruction) != null;
                var leftIsPointer = pointerArithmetic && LocalVariables.PointerOperand(instruction.Operands[1]);
                var rightIsPointer = pointerArithmetic && LocalVariables.PointerOperand(instruction.Operands[2]);
                var integer64 = !hasFloatConversion && !pointerArithmetic && (scalarArithmetic || enumArithmetic || pointerDifference && !pointerDifference32
                    || Is64BitIntegerOperand(instruction.Operands[1]) || Is64BitIntegerOperand(instruction.Operands[2])
                    || isNumericOp && DestinationType(instruction.Operands[0])?.FullName is "System.Int64" or "System.UInt64");
                var comparisonType = !hasFloatConversion && instruction.OpCode is (OpCode.CheckEqual or OpCode.CheckNotEqual)
                    ? DestinationType(instruction.Operands[1]) ?? DestinationType(instruction.Operands[2]) : null;
                if (comparisonType is GenericParameterTypeAnalysisContext)
                    comparisonType = context.AppContext.SystemTypes.SystemObjectType;

                if (scalarArithmetic && IsNativeScalarAggregate(instruction.Operands[1]))
                    LoadScalarStackBits(instruction.Operands[1], 8, method, locals, writeLine);
                else LoadOperand(instruction.Operands[1], method, locals, writeLine, comparisonType);
                if (enumArithmetic) PromoteEnumArithmetic(instruction.Operands[1]);
                if (conv1 is { } leftConversion)
                {
                    instructions.Add(leftConversion);
                    if (leftConversion == CilOpCodes.Conv_R_Un && FloatConversionOf(instruction.Operands[2]) is { } leftPrecision)
                        instructions.Add(leftPrecision);
                }
                else if (pointerDifference32)
                    instructions.Add(CilOpCodes.Conv_I4);
                else if (pointerArithmetic && !leftIsPointer)
                    instructions.Add(CilOpCodes.Conv_I);
                else if (integer64)
                    instructions.Add(CilOpCodes.Conv_I8);
                if (scalarArithmetic && IsNativeScalarAggregate(instruction.Operands[2]))
                    LoadScalarStackBits(instruction.Operands[2], 8, method, locals, writeLine);
                else LoadOperand(instruction.Operands[2], method, locals, writeLine, comparisonType);
                if (enumArithmetic) PromoteEnumArithmetic(instruction.Operands[2]);
                if (conv2 is { } rightConversion)
                {
                    instructions.Add(rightConversion);
                    if (rightConversion == CilOpCodes.Conv_R_Un && FloatConversionOf(instruction.Operands[1]) is { } rightPrecision)
                        instructions.Add(rightPrecision);
                }
                else if (pointerDifference32)
                    instructions.Add(CilOpCodes.Conv_I4);
                else if (pointerArithmetic && !rightIsPointer)
                    instructions.Add(CilOpCodes.Conv_I);
                else if (instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
                    instructions.Add(CilOpCodes.Conv_I4);
                else if (integer64)
                    instructions.Add(CilOpCodes.Conv_I8);

                switch (instruction.OpCode)
                {
                    case OpCode.CheckEqual: instructions.Add(CilOpCodes.Ceq); break;
                    case OpCode.CheckGreater: instructions.Add(CilOpCodes.Cgt); break;
                    case OpCode.CheckLess: instructions.Add(CilOpCodes.Clt); break;

                    // a != b  ==  (a == b) == 0
                    case OpCode.CheckNotEqual:
                        instructions.Add(CilOpCodes.Ceq);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a >= b  ==  !(a < b)
                    case OpCode.CheckGreaterOrEqual:
                        instructions.Add(CilOpCodes.Clt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;
                    // a <= b  ==  !(a > b)
                    case OpCode.CheckLessOrEqual:
                        instructions.Add(CilOpCodes.Cgt);
                        instructions.Add(CilOpCodes.Ldc_I4_0);
                        instructions.Add(CilOpCodes.Ceq);
                        break;

                    case OpCode.Add: instructions.Add(CilOpCodes.Add); break;
                    case OpCode.Subtract: instructions.Add(CilOpCodes.Sub); break;
                    case OpCode.Multiply: instructions.Add(CilOpCodes.Mul); break;
                    case OpCode.Divide: instructions.Add(CilOpCodes.Div); break;
                    case OpCode.Modulo: instructions.Add(CilOpCodes.Rem); break;

                    case OpCode.ShiftLeft: instructions.Add(CilOpCodes.Shl); break;
                    case OpCode.ShiftRight: instructions.Add(CilOpCodes.Shr); break;
                    case OpCode.ShiftRightUnsigned: instructions.Add(CilOpCodes.Shr_Un); break;

                    case OpCode.And: instructions.Add(CilOpCodes.And); break;
                    case OpCode.Or: instructions.Add(CilOpCodes.Or); break;
                    case OpCode.Xor: instructions.Add(CilOpCodes.Xor); break;
                }

                if (enumArithmetic && DestinationType(instruction.Operands[0])?.FullName is "System.Int32" or "System.UInt32")
                    instructions.Add(CilOpCodes.Conv_I4);
                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            case OpCode.Not:
            case OpCode.BitwiseNot:
            case OpCode.Negate:
                if (IsNativeScalarAggregate(instruction.Operands[1]))
                    LoadScalarStackBits(instruction.Operands[1], 8, method, locals, writeLine);
                else LoadOperand(instruction.Operands[1], method, locals, writeLine);

                if (instruction.OpCode == OpCode.Negate)
                    instructions.Add(CilOpCodes.Neg);
                else if (instruction.OpCode == OpCode.BitwiseNot)
                    instructions.Add(CilOpCodes.Not);
                else
                {
                    instructions.Add(CilOpCodes.Ldc_I4_0);
                    instructions.Add(CilOpCodes.Ceq);
                }

                StoreToOperand(instruction.Operands[0], method, locals, writeLine);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Unknown instruction: {instruction}", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                break;
        }

        var generated = new List<CilInstruction>(instructions.Count - startIndex);
        for (var i = startIndex; i < instructions.Count; i++)
            generated.Add(instructions[i]);
        return generated;

        void PromoteEnumArithmetic(IOperand operand)
        {
            if (!IsPromotedEnum(operand) || instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply)
                || DestinationType(operand) is not { IsEnumType: true, EnumUnderlyingType: { } underlying }) return;
            // A wider integer expression survives ILSpy's enum-operator
            // reconstruction. Restore the result width after the operation.
            instructions.Add(underlying.FullName is "System.Byte" or "System.UInt16" or "System.UInt32" or "System.UInt64"
                ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8);
        }

        bool IsPromotedEnum(IOperand operand) => DestinationType(operand) is { IsEnumType: true, EnumUnderlyingType: { } underlying }
            && underlying.FullName is "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
    }
    
    private static bool TryEmitExistingObjectConstructor(Instruction call, MethodAnalysisContext target, MethodAnalysisContext context,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var module = method.DeclaringModule!;
        var receiverIndex = ConstructorReceiverIndex(call);
        if (target.Name != ".ctor" || target.IsStatic || !target.IsVoid || call.IsVirtualCall
            || target.DeclaringType is not { IsValueType: false } owner
            || owner.IsDelegate || owner.IsAbstract || (owner.Attributes & TypeAttributes.Import) != 0
            || owner.GenericParameters.Count != 0
            || owner.FullName == "System.String" || owner is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || call.Operands.Count < receiverIndex + 1 + target.Parameters.Count
            || call.Operands[receiverIndex] is not LocalVariable receiver
            || receiver.Type == null || !NativeMethodInfoDispatchRecovery.IsReferenceAssignableTo(receiver.Type, owner)
            // C# constructors perform mandatory chaining. Keep all their
            // bodies outside this bridge, including aliases of their this.
            || context.Name == ".ctor"
            || !NativePropertyFieldReads.HasAssemblyStorageType(owner, module.Assembly!)
            || !ObjectAllocationRecovery.IsInitializedBefore(context, call, owner)
            || target.Parameters.Any(parameter => !BoxableConstructorArgument(parameter.ParameterType)
                || !NativePropertyFieldReads.HasAssemblyStorageType(parameter.ParameterType, module.Assembly!))
            || !NonNullReceiverProof.Prove(context, call, receiver)
            || ExistingObjectConstructorEmitter.GetPrepared(module) is not { } helper) return false;
        var il = method.CilMethodBody!.Instructions;
        LoadOperand(receiver, method, locals, writeLine, owner);
        LoadOperand(owner, method, locals, writeLine, context.AppContext.SystemTypes.SystemTypeType);
        var typeType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type");
        var getType = typeType.CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(typeType.ToTypeSignature(false),
            [module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
        il.Add(CilOpCodes.Ldc_I4, target.Parameters.Count); il.Add(CilOpCodes.Newarr, typeType);
        for (var index = 0; index < target.Parameters.Count; index++)
        {
            il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldc_I4, index);
            il.Add(CilOpCodes.Ldtoken, target.Parameters[index].ParameterType.ToTypeSignature().ToTypeDefOrRef());
            il.Add(CilOpCodes.Call, getType); il.Add(CilOpCodes.Stelem_Ref);
        }
        il.Add(CilOpCodes.Ldc_I4, target.Parameters.Count); il.Add(CilOpCodes.Newarr, module.CorLibTypeFactory.Object.Type);
        for (var index = 0; index < target.Parameters.Count; index++)
        {
            var parameter = target.Parameters[index].ParameterType;
            il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldc_I4, index);
            LoadOperand(call.Operands[receiverIndex + 1 + index], method, locals, writeLine, parameter);
            if (parameter.IsValueType || parameter is GenericParameterTypeAnalysisContext)
                il.Add(CilOpCodes.Box, parameter.ToTypeSignature().ToTypeDefOrRef());
            il.Add(CilOpCodes.Stelem_Ref);
        }
        il.Add(CilOpCodes.Call, helper);
        return true;
    }

    private static bool BoxableConstructorArgument(TypeAnalysisContext type) => type switch
    {
        PointerTypeAnalysisContext or ByRefTypeAnalysisContext => false,
        GenericParameterTypeAnalysisContext => false,
        GenericInstanceTypeAnalysisContext generic => generic.GenericType.Definition?.IsByRefLike != true
            && generic.GenericArguments.All(BoxableConstructorArgument),
        WrappedTypeAnalysisContext wrapped => BoxableConstructorArgument(wrapped.ElementType),
        _ => type.FullName is not ("System.TypedReference" or "System.ArgIterator" or "System.RuntimeArgumentHandle")
            && type.GenericParameters.Count == 0 && (type.Definition == null || !type.Definition.IsByRefLike),
    };

    private static int ConstructorReceiverIndex(Instruction constructorCall) => constructorCall.OpCode == OpCode.CallVoid ? 1 : 2;

    private static bool TryLoadScalarValueReceiverAddress(IOperand receiver, TypeAnalysisContext expected,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var width = NativeScalarValueLayout.Width(expected);
        if (receiver is not LocalVariable { Type: { } receiverType } local || width == null && !expected.IsValueType)
            return false;
        var actual = receiverType is ByRefTypeAnalysisContext reference ? reference.ElementType : receiverType;
        if (!actual.IsValueType || actual.IsEnumType || NativeScalarValueLayout.Width(actual) != null
            || NativeMethodInfoDispatchRecovery.SameType(actual, expected)) return false;
        // The native receiver points at the first field of a complete value.
        // Preserve its managed alias rather than converting the value to a scalar.
        if (width != null && (actual.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout)
        {
            // Small reference-free explicit values have their own complete
            // offset/packing/size proof, including overlapping scalar fields.
            // Their selected field still has the original managed identity.
            if (NativeScalarValueLayout.MemoryWidth(actual) == null)
                throw new DecompilerException("Cannot prove an exact scalar field address for a native value receiver");
        }
        else if (width != null) NativeStackValueArguments.RequireStorageLayout(actual, emitted: true, allowReferences: true);
        List<FieldAnalysisContext> chain;
        var found = width is { } scalarWidth ? TryFindScalarFieldChain(actual, 0, scalarWidth, out chain)
            : TryFindLeadingValueFieldChain(actual, expected, out chain);
        if (!found || chain.Count == 0
            || !NativeMethodInfoDispatchRecovery.SameType(chain[^1].FieldType, expected)
            || chain.Any(field => field.Offset != 0))
            throw new DecompilerException("Cannot prove an exact scalar field address for a native value receiver");
        // Resolve every inaccessible component before emitting the address.
        // A getter or a value copy cannot supply the same mutable storage;
        // unavailable, readonly and class-initializing bridges remain rejected.
        var accessors = chain.Select(field => NativePropertyFieldReads.IsPrivateOutsideOwner(field, method)
            ? NativePropertyFieldReads.StorageHelper(field, true) : null).ToArray();
        if (chain.Where((field, index) => NativePropertyFieldReads.IsPrivateOutsideOwner(field, method) && accessors[index] == null).Any())
            throw new DecompilerException("Cannot prove an exact scalar field address for a native value receiver");
        if (receiverType is ByRefTypeAnalysisContext) LoadOperand(local, method, locals, writeLine, receiverType);
        else LoadLocalAddress(local, method, locals);
        for (var index = 0; index < chain.Count; index++)
            if (accessors[index] is { } accessor) method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, accessor);
            else method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldflda, chain[index].ToFieldDescriptor());
        return true;
    }

    private static bool TryFindLeadingValueFieldChain(TypeAnalysisContext owner, TypeAnalysisContext expected,
        out List<FieldAnalysisContext> chain)
        => TryFindLeadingValueFieldChain(owner, expected, new HashSet<TypeAnalysisContext>(), out chain);

    private static bool TryFindLeadingValueFieldChain(TypeAnalysisContext owner, TypeAnalysisContext expected,
        HashSet<TypeAnalysisContext> active, out List<FieldAnalysisContext> chain)
    {
        chain = [];
        if (!owner.IsValueType || owner.IsEnumType || !active.Add(owner)) return false;
        var generic = owner as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? owner;
        var managed = definition.GetExtraData<TypeDefinition>("AsmResolverType");
        // This operation exposes one original field, without reading or copying
        // the containing value's bytes. Managed field addresses also retain
        // AutoLayout and closed generic fields when the CLR places them elsewhere.
        if (!MetadataValueProof.IsClosedClassToken(owner) || managed == null || !managed.IsValueType
            || managed.IsExplicitLayout || managed.BaseType?.FullName != "System.ValueType") return false;
        try
        {
            var fields = definition.Fields.Where(field => !field.IsStatic
                && (field.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToArray();
            var emitted = managed.Fields.Where(field => !field.IsStatic).ToArray();
            if (fields.Length == 0 || fields.Length != emitted.Length) return false;
            var original = fields[0];
            var fieldDefinition = original.GetExtraData<FieldDefinition>("AsmResolverField");
            if (fieldDefinition == null || !ReferenceEquals(emitted[0], fieldDefinition) || fieldDefinition.DeclaringType != managed
                || fieldDefinition.IsInitOnly
                || !SignatureComparer.Default.Equals(fieldDefinition.Signature?.FieldType, original.FieldType.ToTypeSignature())) return false;
            var field = generic == null ? original : new ConcreteGenericFieldAnalysisContext(original, generic, 0);
            if (generic == null && original.Offset != 0) return false;
            if (NativeMethodInfoDispatchRecovery.SameType(field.FieldType, expected))
            {
                chain.Add(field);
                return true;
            }
            if (!field.FieldType.IsValueType || field.FieldType.IsEnumType || NativeScalarValueLayout.Width(field.FieldType) != null
                || !TryFindLeadingValueFieldChain(field.FieldType, expected, active, out var nested)) return false;
            chain.Add(field);
            chain.AddRange(nested);
            return true;
        }
        finally { active.Remove(owner); }
    }

    private static (CilOpCode? Left, CilOpCode? Right) FloatOperandConversions(Instruction instruction)
    {
        if (instruction.Operands.Count < 3)
            return (null, null);

        if (FloatArithmeticConversion(instruction) is { } arithmeticConversion)
            return (arithmeticConversion, arithmeticConversion);

        if (instruction.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckGreater
            or OpCode.CheckGreaterOrEqual or OpCode.CheckLess or OpCode.CheckLessOrEqual))
            return (null, null);

        var left = instruction.Operands[1];
        var right = instruction.Operands[2];
        var leftFloat = FloatConversionOf(left);
        var rightFloat = FloatConversionOf(right);

        if ((leftFloat == null) == (rightFloat == null))
            return (null, null);

        return leftFloat != null
            ? (null, IntToFloatConversion(right, leftFloat.Value))
            : (IntToFloatConversion(left, rightFloat!.Value), null);
    }

    private static TypeAnalysisContext? OperandType(IOperand operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
        _ => null,
    };

    private static bool TryEmitNativeSpanClear(MethodAnalysisContext context, Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction is not { OpCode: OpCode.CallVoid, HasNativeReturnBuffer: false, IsVirtualCall: false,
                Operands: [MethodAnalysisContext target, LocalVariable { Type: ByRefTypeAnalysisContext { ElementType.FullName: "System.Byte" } } address, var count] }
            || count is not Immediate && DestinationType(count)?.FullName is not ("System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr")
            || !NativeSpanClearProof.TryProve(target)) return false;
        LoadOperand(address, method, locals, writeLine, new ByRefTypeAnalysisContext(context.AppContext.SystemTypes.SystemByteType));
        LoadOperand(count, method, locals, writeLine, context.AppContext.SystemTypes.SystemUInt64Type);
        method.CilMethodBody!.Instructions.Add(CilOpCodes.Conv_U8);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Call, NativeMemoryFillEmitter.GetClearPrepared(method.DeclaringModule!));
        return true;
    }

    private static bool TryEmitNativeMemoryFill(MethodAnalysisContext context, Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.OpCode != OpCode.CallVoid || instruction.HasNativeReturnBuffer
            || instruction.Operands is not [Immediate target, LocalVariable destination, var value, var count, ..]
            || context.AppContext.Binary is not LibCpp2IL.PE.PE { is32Bit: false } pe
            || destination.Type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            || destination.Type is not WrappedTypeAnalysisContext { ElementType: { } element }
            || element is GenericParameterTypeAnalysisContext or GenericInstanceTypeAnalysisContext || element.GenericParameters.Count != 0
            || NativeReferenceValueCopies.ContainsReferences(element) || !Integral(value, false) || !Integral(count, true)
            || instruction.Operands.Skip(4).Any(operand => operand is not (LocalVariable or Immediate))
            || !NativeMemoryFillProof.TryProve(pe, target.UnsignedValue)) return false;
        var helper = NativeMemoryFillEmitter.GetPrepared(method.DeclaringModule!);
        var il = method.CilMethodBody!.Instructions;
        LoadOperand(destination, method, locals, writeLine, new ByRefTypeAnalysisContext(context.AppContext.SystemTypes.SystemByteType));
        LoadOperand(value, method, locals, writeLine, context.AppContext.SystemTypes.SystemByteType); il.Add(CilOpCodes.Conv_U1);
        LoadOperand(count, method, locals, writeLine, context.AppContext.SystemTypes.SystemUInt64Type); il.Add(CilOpCodes.Conv_U8);
        il.Add(CilOpCodes.Call, helper);
        return true;

        static bool Integral(IOperand operand, bool nativeWidth)
        {
            if (operand is Immediate) return true;
            var type = DestinationType(operand);
            if (type?.IsEnumType == true) type = type.EnumUnderlyingType;
            return type?.FullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr"
                || !nativeWidth && type?.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                    or "System.Int32" or "System.UInt32" or "System.Char";
        }
    }

    private static CilOpCode? FloatConversionOf(IOperand operand) => operand switch
    {
        FloatLiteral => CilOpCodes.Conv_R4,
        DoubleLiteral => CilOpCodes.Conv_R8,
        _ => OperandType(operand)?.FullName switch
        {
            "System.Single" => CilOpCodes.Conv_R4,
            "System.Double" => CilOpCodes.Conv_R8,
            _ => null,
        }
    };

    private static CilOpCode? IntToFloatConversion(IOperand operand, CilOpCode floatConversion)
    {
        if (operand is Immediate or ArrayLength)
            return floatConversion;

        return OperandType(operand)?.FullName switch
        {
            "System.SByte" or "System.Int16" or "System.Int32" or "System.Int64" or "System.IntPtr" => floatConversion,
            "System.Byte" or "System.UInt16" or "System.UInt32" or "System.UInt64" or "System.UIntPtr" or "System.Char" => CilOpCodes.Conv_R_Un,
            _ => null,
        };
    }

    private static CilOpCode? FloatArithmeticConversion(Instruction instruction)
    {
        if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo))
            return null;

        return (instruction.Operands[0] as LocalVariable)?.Type?.FullName switch
        {
            "System.Single" => CilOpCodes.Conv_R4,
            "System.Double" => CilOpCodes.Conv_R8,
            _ => null,
        };
    }

    private static void EmitNewArray(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.Operands.Count is not (3 or 4) || instruction.Operands[1] is not SzArrayTypeAnalysisContext { ElementType: { } element })
            throw new DecompilerException("Cannot recover array allocation without an exact vector type");
        var width = instruction.Operands.Count == 3 ? 32 : instruction.Operands[3] is Immediate size ? size.Value
            : throw new DecompilerException("Cannot recover an unknown native array length width");
        if (width is not (32 or 64)) throw new DecompilerException("Invalid native array length width");
        var module = method.DeclaringModule!;
        var il = method.CilMethodBody!.Instructions;
        // VM::Array::NewSpecific checks the unsigned length against INT32_MAX
        // before allocating. SzArrayNew first clears the upper 32 argument bits.
        if (instruction.Operands[2] is Immediate length && width == 64) il.Add(CilOpCodes.Ldc_I8, length.Value);
        else LoadOperand(instruction.Operands[2], method, locals, writeLine);
        if (width == 32) il.Add(CilOpCodes.Conv_U4);
        il.Add(CilOpCodes.Conv_U8);
        var valid = new CilInstruction(CilOpCodes.Nop);
        il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldc_I8, (long)int.MaxValue);
        il.Add(CilOpCodes.Ble_Un, valid.CreateLabel());
        il.Add(CilOpCodes.Pop);
        var exception = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "OverflowException")
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        il.Add(CilOpCodes.Newobj, exception); il.Add(CilOpCodes.Throw);
        il.Add(valid); il.Add(CilOpCodes.Conv_I4);
        il.Add(CilOpCodes.Newarr, element.ToTypeSignature().ToTypeDefOrRef());
    }

    private static void EmitInt32ToFloatSingle(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var input = instruction.Operands[1];
        var sourceType = DestinationType(input);
        var il = method.CilMethodBody!.Instructions;
        if (sourceType?.FullName is "System.Single" or "System.Double")
        {
            // MOVD transports bits even when recovery knows the scalar value's
            // floating type. Read the actual low dword, without a numeric cast.
            var scalar = new CilLocalVariable(sourceType.ToTypeSignature());
            method.CilMethodBody.LocalVariables.Add(scalar);
            LoadOperand(input, method, locals, writeLine, sourceType);
            il.Add(CilOpCodes.Stloc, scalar); il.Add(CilOpCodes.Ldloca, scalar); il.Add(CilOpCodes.Ldind_I4);
        }
        else
            LoadOperand(input, method, locals, writeLine, context.AppContext.SystemTypes.SystemInt32Type);
        il.Add(CilOpCodes.Conv_I4); il.Add(CilOpCodes.Conv_R4);
    }

    private static void EmitScalarFloatConversion(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.Operands is not [_, var input, Immediate { Value: 32 or 64 } width, Immediate { Value: 32 or 64 } precision])
            throw new DecompilerException("Invalid native scalar floating conversion");
        RequireAvailableScalar(input, method);
        var il = method.CilMethodBody!.Instructions;
        var floatingInput = instruction.OpCode == OpCode.FloatConvert;
        var inputType = floatingInput
            ? width.Value == 32 ? context.AppContext.SystemTypes.SystemSingleType : context.AppContext.SystemTypes.SystemDoubleType
            : width.Value == 32 ? context.AppContext.SystemTypes.SystemInt32Type : context.AppContext.SystemTypes.SystemInt64Type;
        if (input is MemoryOperand || DestinationType(input)?.FullName == inputType.FullName
            || floatingInput && (width.Value == 32 && input is FloatLiteral || width.Value == 64 && input is DoubleLiteral))
            LoadOperand(input, method, locals, writeLine, inputType);
        else
        {
            // A register can carry a signed integer in an unsigned local, or
            // floating bits in a MOVD/MOVQ integer/aggregate view. Read bits
            // before applying the numeric conversion described by the opcode.
            if (input is FieldReference && DestinationType(input) is { } fieldType
                && NativeScalarValueLayout.Width(fieldType) is { } fieldBytes && fieldBytes >= width.Value / 8
                && fieldType.FullName is not ("System.Single" or "System.Double"))
            {
                LoadOperand(input, method, locals, writeLine, fieldType);
                il.Add(width.Value == 32 ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_I8);
            }
            else LoadScalarStackBits(input, (int)width.Value / 8, method, locals, writeLine);
            if (floatingInput)
            {
                var bits = new CilLocalVariable(width.Value == 32 ? method.DeclaringModule!.CorLibTypeFactory.Int32
                    : method.DeclaringModule!.CorLibTypeFactory.Int64);
                method.CilMethodBody.LocalVariables.Add(bits);
                il.Add(CilOpCodes.Stloc, bits); il.Add(CilOpCodes.Ldloca, bits);
                il.Add(width.Value == 32 ? CilOpCodes.Ldind_R4 : CilOpCodes.Ldind_R8);
            }
        }
        if (!floatingInput) il.Add(width.Value == 32 ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_I8);
        else il.Add(width.Value == 32 ? CilOpCodes.Conv_R4 : CilOpCodes.Conv_R8);
        il.Add(precision.Value == 32 ? CilOpCodes.Conv_R4 : CilOpCodes.Conv_R8);
    }

    private static void EmitFloatToInteger(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.Operands is not [_, var input, Immediate { Value: 32 or 64 } precision, Immediate { Value: 32 or 64 } width])
            throw new DecompilerException("Invalid scalar float-to-integer conversion");
        var inputType = precision.Value == 32 ? context.AppContext.SystemTypes.SystemSingleType : context.AppContext.SystemTypes.SystemDoubleType;
        if (input is Immediate bits)
            input = precision.Value == 32 ? new FloatLiteral(System.BitConverter.ToSingle(System.BitConverter.GetBytes((uint)bits.UnsignedValue), 0))
                : new DoubleLiteral(System.BitConverter.ToDouble(System.BitConverter.GetBytes(bits.UnsignedValue), 0));
        var knownType = DestinationType(input);
        var vectorInput = knownType is { IsValueType: true, IsEnumType: false }
            && NativeScalarValueLayout.Width(knownType) == null
            && Utils.TypeSizes.UnboxedSize(knownType, context.AppContext.Binary.PointerSizeBytes) == 16;
        if (knownType != null && knownType.FullName != inputType.FullName && !vectorInput
            || input is FloatLiteral && precision.Value != 32 || input is DoubleLiteral && precision.Value != 64)
            throw new DecompilerException("Scalar float-to-integer source has an incompatible type");
        var body = method.CilMethodBody!;
        var il = body.Instructions;
        var scalar = new CilLocalVariable(precision.Value == 32 ? method.DeclaringModule!.CorLibTypeFactory.Single : method.DeclaringModule!.CorLibTypeFactory.Double);
        body.LocalVariables.Add(scalar);
        if (vectorInput)
            LoadFloatingLane(input, 0, (int)precision.Value / 8, context, method, locals, writeLine);
        else
            LoadOperand(input, method, locals, writeLine, inputType);
        il.Add(precision.Value == 32 ? CilOpCodes.Conv_R4 : CilOpCodes.Conv_R8);
        il.Add(CilOpCodes.Stloc, scalar);
        var invalid = new CilInstruction(CilOpCodes.Nop);
        var done = new CilInstruction(CilOpCodes.Nop);
        var bound = width.Value == 32 ? 2147483648d : 9223372036854775808d;
        // conv.i4/conv.i8 and C# casts have runtime-dependent out-of-range
        // behavior. CVTT always returns the signed minimum for NaN or overflow.
        il.Add(CilOpCodes.Ldloc, scalar); il.Add(CilOpCodes.Ldc_R8, -bound);
        il.Add(CilOpCodes.Blt_Un, invalid.CreateLabel());
        il.Add(CilOpCodes.Ldloc, scalar); il.Add(CilOpCodes.Ldc_R8, bound);
        il.Add(CilOpCodes.Bge_Un, invalid.CreateLabel());
        il.Add(CilOpCodes.Ldloc, scalar);
        il.Add(width.Value == 32 ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_I8);
        il.Add(CilOpCodes.Br, done.CreateLabel());
        il.Add(invalid);
        if (width.Value == 32) il.Add(CilOpCodes.Ldc_I4, int.MinValue);
        else il.Add(CilOpCodes.Ldc_I8, long.MinValue);
        il.Add(done);
        // A dword destination zeroes the high register half, even for negative results.
        if (width.Value == 32) il.Add(CilOpCodes.Conv_U8);
    }

    private static bool Is64BitIntegerOperand(IOperand operand) => operand switch
    {
        LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } => true,
        FieldReference { Field.FieldType.FullName: "System.Int64" or "System.UInt64" } => true,
        LocalVariable { Type: { IsEnumType: true, EnumUnderlyingType.FullName: "System.Int64" or "System.UInt64" } } => true,
        FieldReference { Field.FieldType: { IsEnumType: true, EnumUnderlyingType.FullName: "System.Int64" or "System.UInt64" } } => true,
        Immediate { Value: < int.MinValue or > int.MaxValue } => true,
        _ => false
    };

    private static void RequireAvailableScalar(IOperand source, MethodDefinition method)
    {
        if(source is LocalVariable { Register.Version: -1, ParameterIndex: null, IsThis: false })
            throw new DecompilerException("Cannot recover an unavailable native SIMD lane");
    }

    private static void EmitFloatExtract(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable,CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if(instruction.Operands is not [_,var source,Immediate { Value: >=0 and <=12 } offset] || offset.Value%4!=0)
            throw new DecompilerException("Invalid native floating lane extraction");
        LoadFloatingLane(source, (int)offset.Value, 4, context, method, locals, writeLine);
    }

    private static void LoadFloatingLane(IOperand source, int offset, int widthBytes, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable,CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (source is VectorZeroLiteral)
        {
            if (widthBytes == 4) method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldc_R4, 0f);
            else method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldc_R8, 0d);
            return;
        }
        if (source is MemoryOperand { IsLocalStorage: true, IsFloatingPoint: true, WidthBits: 32 or 64 } memory)
        {
            // Private native stack copies can feed COMISS/COMISD directly
            // after simplification. Their physical read width supplies the
            // floating type; the backing scalar local can still contain bits.
            if (offset != 0 || memory.WidthBits != widthBytes * 8)
                throw new DecompilerException("Native floating memory lane exceeds its access width");
            LoadOperand(memory, method, locals, writeLine, widthBytes == 4
                ? context.AppContext.SystemTypes.SystemSingleType : context.AppContext.SystemTypes.SystemDoubleType);
            return;
        }
        RequireAvailableScalar(source,method);
        var type=DestinationType(source) ?? (source is FloatLiteral?context.AppContext.SystemTypes.SystemSingleType
            :source is DoubleLiteral?context.AppContext.SystemTypes.SystemDoubleType:source is Immediate?context.AppContext.SystemTypes.SystemInt64Type:null);
        if(type==null)throw new DecompilerException("Cannot prove native floating lane storage");
        var width=NativeScalarValueLayout.Width(type);
        if(width==null)
        {
            if(Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(type,8)==16)
            {
                NativeAggregateFieldAnalysisContext.Create(type).RequireManagedLayout();width=16;
            }
            else width=NativeScalarValueLayout.RequireCopy(type,offset+widthBytes);
        }
        if(offset+widthBytes>width)throw new DecompilerException("Native floating lane exceeds defined storage");
        var temporary=new CilLocalVariable(type.ToTypeSignature());method.CilMethodBody!.LocalVariables.Add(temporary);
        LoadOperand(source,method,locals,writeLine,type);
        var il=method.CilMethodBody.Instructions;il.Add(CilOpCodes.Stloc,temporary);il.Add(CilOpCodes.Ldloca,temporary);
        // A complete reference-free vector is reinterpreted through its
        // stack address. An unmanaged pointer keeps that operation explicit
        // in C#, instead of decompiling ldind as a numeric struct cast.
        if (width == 16) il.Add(CilOpCodes.Conv_U);
        if(offset!=0){il.Add(CilOpCodes.Ldc_I4,offset);il.Add(CilOpCodes.Add);}
        il.Add(widthBytes == 4 ? CilOpCodes.Ldind_R4 : CilOpCodes.Ldind_R8);
    }

    private static void EmitVectorCompose(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable,CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if(instruction.Operands is not [_,var witness,var first,var second,var third,var fourth]
            ||DestinationType(witness) is not { IsValueType:true, IsEnumType:false } value)
            throw new DecompilerException("Cannot prove native vector composition layout");
        NativeAggregateFieldAnalysisContext.Create(value).RequireManagedLayout();
        var lanes=new[]{first,second,third,fourth};
        foreach(var lane in lanes)
        {
            RequireAvailableScalar(lane,method);
            if(lane is not FloatLiteral && DestinationType(lane)?.FullName!="System.Single")
                throw new DecompilerException("Cannot prove a complete native floating vector lane");
        }
        var temporary=new CilLocalVariable(value.ToTypeSignature());method.CilMethodBody!.LocalVariables.Add(temporary);
        var il=method.CilMethodBody.Instructions;
        for(var index=0;index<4;index++)
        {
            il.Add(CilOpCodes.Ldloca,temporary);
            if(index!=0){il.Add(CilOpCodes.Ldc_I4,index*4);il.Add(CilOpCodes.Add);}
            LoadOperand(lanes[index],method,locals,writeLine);il.Add(CilOpCodes.Stind_R4);
        }
        il.Add(CilOpCodes.Ldloc,temporary);
    }

    private static void EmitIntegerExtract(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var width = (int)((Immediate)instruction.Operands[2]).Value;
        var offset = (int)((Immediate)instruction.Operands[3]).Value;
        var signed = ((Immediate)instruction.Operands[4]).Value != 0;
        var il = method.CilMethodBody!.Instructions;

        // 16-byte struct upper/lower lane extraction (e.g. psrldq xmm, 8/12 + movd/movq).
        if (width is 8 or 16 or 32 or 64 && offset >= 0 && offset % 8 == 0 && width + offset <= 128
            && DestinationType(instruction.Operands[1]) is { IsValueType: true, IsEnumType: false } wideStruct
            && Utils.TypeSizes.UnboxedSize(wideStruct, wideStruct.AppContext.Binary.PointerSizeBytes) == 16
            && TryEmitWideStructIntegerExtract(instruction.Operands[1], wideStruct, width, offset / 8, signed, method, locals, writeLine))
        {
            return;
        }

        if (width is not (8 or 16 or 32 or 64) || offset < 0 || width + offset > 64)
            throw new DecompilerException("Invalid integer register extraction");
        // Multi-field AutoLayout scalar structs (e.g. ValueTuple<bool, int>) are marshaled field-by-field
        // and must reject any extraction observing undefined native padding bytes.
        if (offset % 8 == 0 && DestinationType(instruction.Operands[1]) is { IsValueType: true, IsEnumType: false } autoStruct
            && NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(autoStruct, true, out var autoPlan))
        {
            var startByte = offset / 8;
            var byteCount = width / 8;
            if (startByte + byteCount > autoPlan.SizeBytes
                || Enumerable.Range(startByte, byteCount).Any(b => !autoPlan.DefinedBytes[b]))
                throw new DecompilerException("Cannot prove all copied native scalar value bytes");
            EmitPackAutoLayoutBits(instruction.Operands[1], autoStruct, autoPlan, autoPlan.SizeBytes, method, locals, writeLine);
        }
        else if (offset % 8 == 0 && DestinationType(instruction.Operands[1]) is { IsValueType: true, IsEnumType: false } paddedStruct
            && NativeScalarValueLayout.RegisterWidth(paddedStruct) == null
            && NativeScalarValueLayout.TryProveDefinedRange(paddedStruct, offset / 8, width / 8, out _))
        {
            // Proven SequentialLayout/ExplicitLayout padded scalar struct (e.g. Nullable<Enum>):
            // read ONLY the proven defined byte slice [offset/8 .. (offset+width)/8) via ldloca + ldind,
            // never touching unobserved padding bytes or cross-assembly private fields.
            var tmpLocal = new CilLocalVariable(paddedStruct.ToTypeSignature());
            method.CilMethodBody!.LocalVariables.Add(tmpLocal);
            LoadOperand(instruction.Operands[1], method, locals, writeLine, paddedStruct);
            il.Add(CilOpCodes.Stloc, tmpLocal);
            il.Add(CilOpCodes.Ldloca, tmpLocal);
            if (offset != 0)
            {
                il.Add(CilOpCodes.Ldc_I4, offset / 8);
                il.Add(CilOpCodes.Add);
            }
            il.Add((width, signed) switch
            {
                (8, false) => CilOpCodes.Ldind_U1,
                (8, true) => CilOpCodes.Ldind_I1,
                (16, false) => CilOpCodes.Ldind_U2,
                (16, true) => CilOpCodes.Ldind_I2,
                (32, false) => CilOpCodes.Ldind_U4,
                (32, true) => CilOpCodes.Ldind_I4,
                (64, _) => CilOpCodes.Ldind_I8,
                _ => throw new DecompilerException("Invalid integer register extraction"),
            });
            il.Add(signed ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
            return;
        }
        else if (!TryLoadScalarRegisterBits(instruction.Operands[1], width + offset, method, locals, writeLine))
        {
            if (!IsNativeIntegerValue(instruction.Operands[1]))
                throw new DecompilerException("Cannot recover integer extraction from an unavailable native register value");
            LoadIntegerBits(instruction.Operands[1], method, locals, writeLine);
        }
        il.Add(CilOpCodes.Conv_U8);
        if (offset != 0)
        {
            il.Add(CilOpCodes.Ldc_I4, offset);
            il.Add(CilOpCodes.Shr_Un);
        }
        if (width != 64)
            il.Add((width, signed) switch
            {
                (8, false) => CilOpCodes.Conv_U1,
                (8, true) => CilOpCodes.Conv_I1,
                (16, false) => CilOpCodes.Conv_U2,
                (16, true) => CilOpCodes.Conv_I2,
                (32, false) => CilOpCodes.Conv_U4,
                _ => CilOpCodes.Conv_I4,
            });
        il.Add(signed ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
    }

    private static bool TryEmitWideStructIntegerExtract(IOperand source, TypeAnalysisContext valueType, int widthBits,
        int byteOffset, bool signed, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var widthBytes = widthBits / 8;
        var il = method.CilMethodBody!.Instructions;

        // 1. Preferred path: exact scalar field chain at byteOffset with matching width (safe even on structs with GC refs at other offsets).
        if (TryFindScalarFieldChain(valueType, byteOffset, widthBytes, out var chain)
            && chain.All(f => !NativePropertyFieldReads.IsPrivateOutsideOwner(f, method)))
        {
            var temp = new CilLocalVariable(valueType.ToTypeSignature());
            method.CilMethodBody.LocalVariables.Add(temp);
            LoadOperand(source, method, locals, writeLine, valueType);
            il.Add(CilOpCodes.Stloc, temp);
            il.Add(CilOpCodes.Ldloca, temp);
            for (var i = 0; i < chain.Count - 1; i++)
                il.Add(CilOpCodes.Ldflda, chain[i].ToFieldDescriptor());
            il.Add(CilOpCodes.Ldfld, chain[^1].ToFieldDescriptor());
            var leafType = chain[^1].FieldType;
            if (leafType.FullName is "System.Single" or "System.Double")
            {
                var fltTemp = new CilLocalVariable(leafType.ToTypeSignature());
                method.CilMethodBody.LocalVariables.Add(fltTemp);
                il.Add(CilOpCodes.Stloc, fltTemp);
                il.Add(CilOpCodes.Ldloca, fltTemp);
                il.Add(widthBits == 32 ? (signed ? CilOpCodes.Ldind_I4 : CilOpCodes.Ldind_U4) : CilOpCodes.Ldind_I8);
            }
            else if (widthBits != 64)
            {
                il.Add((widthBits, signed) switch
                {
                    (8, false) => CilOpCodes.Conv_U1,
                    (8, true) => CilOpCodes.Conv_I1,
                    (16, false) => CilOpCodes.Conv_U2,
                    (16, true) => CilOpCodes.Conv_I2,
                    (32, false) => CilOpCodes.Conv_U4,
                    _ => CilOpCodes.Conv_I4,
                });
            }
            il.Add(signed ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
            return true;
        }

        // 2. Fallback for reference-free 16-byte sequential/explicit value types (e.g., Baselib_ErrorState, Vector4, Guid).
        try
        {
            NativeAggregateFieldAnalysisContext.Create(valueType).RequireManagedLayout();
        }
        catch (DecompilerException)
        {
            return false;
        }

        var rawTemp = new CilLocalVariable(valueType.ToTypeSignature());
        method.CilMethodBody.LocalVariables.Add(rawTemp);
        LoadOperand(source, method, locals, writeLine, valueType);
        il.Add(CilOpCodes.Stloc, rawTemp);
        il.Add(CilOpCodes.Ldloca, rawTemp);
        if (byteOffset != 0)
        {
            il.Add(CilOpCodes.Ldc_I4, byteOffset);
            il.Add(CilOpCodes.Add);
        }
        il.Add((widthBits, signed) switch
        {
            (8, false) => CilOpCodes.Ldind_U1,
            (8, true) => CilOpCodes.Ldind_I1,
            (16, false) => CilOpCodes.Ldind_U2,
            (16, true) => CilOpCodes.Ldind_I2,
            (32, false) => CilOpCodes.Ldind_U4,
            (32, true) => CilOpCodes.Ldind_I4,
            _ => CilOpCodes.Ldind_I8,
        });
        il.Add(signed ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
        return true;
    }

    private static bool TryFindScalarFieldChain(TypeAnalysisContext owner, int targetOffset, int targetWidth, out List<FieldAnalysisContext> chain)
    {
        chain = [];
        var ptrSize = owner.AppContext.Binary.PointerSizeBytes;
        if (owner is GenericInstanceTypeAnalysisContext git)
        {
            if (!MetadataValueProof.IsClosedClassToken(git)
                || !GenericInstanceFieldLayout.TryCollectFieldsInRange(git, targetOffset, targetOffset + targetWidth, out var gitFields)
                || gitFields.Count != 1)
                return false;
            var (f, fOff, fSize) = gitFields[0];
            if (fOff == targetOffset && NativeScalarValueLayout.Width(f.FieldType) == targetWidth)
            {
                chain.Add(f);
                return true;
            }
            if (f.FieldType.IsValueType && !f.FieldType.IsEnumType && NativeScalarValueLayout.Width(f.FieldType) == null
                && fOff <= targetOffset && targetOffset - fOff + targetWidth <= fSize
                && TryFindScalarFieldChain(f.FieldType, checked((int)(targetOffset - fOff)), targetWidth, out var subChain))
            {
                chain.Add(f);
                chain.AddRange(subChain);
                return true;
            }
            return false;
        }
        foreach (var field in owner.Fields)
        {
            if (field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0 || field.Offset < 0) continue;
            var actualType = field.FieldType;
            if (field.Offset == targetOffset && NativeScalarValueLayout.Width(actualType) == targetWidth)
            {
                chain.Add(field);
                return true;
            }
            if (actualType.IsValueType && !actualType.IsEnumType && NativeScalarValueLayout.Width(actualType) == null
                && field.Offset <= targetOffset)
            {
                var subSize = Utils.TypeSizes.UnboxedSize(actualType, ptrSize);
                if (subSize > 0 && targetOffset - field.Offset + targetWidth <= subSize
                    && TryFindScalarFieldChain(actualType, targetOffset - field.Offset, targetWidth, out var subChain))
                {
                    chain.Add(field);
                    chain.AddRange(subChain);
                    return true;
                }
            }
        }
        return false;
    }

    private static void EmitIntegerInsert(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        var width = (int)((Immediate)instruction.Operands[3]).Value;
        var offset = (int)((Immediate)instruction.Operands[4]).Value;
        if (width is not (8 or 16 or 32 or 64) || offset < 0 || width + offset > 64 || width >= 32 && offset != 0)
            throw new DecompilerException("Invalid partial integer register write");
        var mask = width == 64 ? -1L : (1L << width) - 1;
        if (width < 32)
        {
            if (!TryLoadScalarRegisterBits(instruction.Operands[1], 64, method, locals, writeLine))
            {
                if (!IsNativeIntegerValue(instruction.Operands[1]))
                    throw new DecompilerException("Cannot preserve partial writes to an unavailable native register value");
                LoadIntegerBits(instruction.Operands[1], method, locals, writeLine);
            }
            il.Add(CilOpCodes.Conv_U8);
            il.Add(CilOpCodes.Ldc_I8, ~(mask << offset));
            il.Add(CilOpCodes.And);
        }
        if (!TryLoadScalarRegisterBits(instruction.Operands[2], width, method, locals, writeLine))
            LoadIntegerBits(instruction.Operands[2], method, locals, writeLine);
        il.Add(CilOpCodes.Conv_U8);
        if (width != 64)
        {
            il.Add(CilOpCodes.Ldc_I8, mask);
            il.Add(CilOpCodes.And);
        }
        if (offset != 0)
        {
            il.Add(CilOpCodes.Ldc_I4, offset);
            il.Add(CilOpCodes.Shl);
        }
        if (width < 32)
            il.Add(CilOpCodes.Or);
    }

    private static bool IsNativeIntegerValue(IOperand operand) => operand is Immediate or ArrayLength
        || operand is LocalVariable { Type: { } type } && IsNativeIntegerType(type);

    private static bool IsNativeIntegerType(TypeAnalysisContext type) => type is PointerTypeAnalysisContext || type.IsEnumType
        || type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
            or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";

    private static bool IsNativeScalarAggregate(IOperand operand) => DestinationType(operand) is
        { IsValueType: true, IsEnumType: false } value && NativeScalarValueLayout.Width(value) == null
        && value.FullName is not ("System.IntPtr" or "System.UIntPtr")
        && value.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
        && value.AppContext.InstructionSet is InstructionSets.X86InstructionSet
        // Larger values use an address in the Windows argument register.
        // A packed XMM aggregate also has a separate scalar-lane recovery path.
        && (Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(value, 8) is 1 or 2 or 4 or 8
            || NativeScalarValueLayout.RegisterWidth(value) != null
            || NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(value, false, out _));

    private static bool TryLoadScalarRegisterBits(IOperand source, int consumedBits, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        // An XMM-to-integer move extracts physical floating bits. Keep its
        // precision and reject any read beyond the defined scalar lane.
        if (DestinationType(source) is { FullName: "System.Single" or "System.Double" } floating)
        {
            var floatingBytes = floating.FullName == "System.Single" ? 4 : 8;
            if (consumedBits > floatingBytes * 8) return false;
            LoadScalarFieldBits(source, floatingBytes, method, locals, writeLine);
            return true;
        }
        if (DestinationType(source) is not { IsValueType: true, IsEnumType: false } value
            || NativeFieldSpanAnalysisContext.Width(value) != null
            || value.FullName is "System.IntPtr" or "System.UIntPtr"
            || value.AppContext.Binary is not LibCpp2IL.PE.PE { is32Bit: false }
            || value.AppContext.InstructionSet is not InstructionSets.X86InstructionSet)
            return false;
        // Read only a proven scalar prefix. Narrow ABI arguments do not
        // supply the remaining high register bits, and padding is not data.
        var bytes = consumedBits <= 8 ? 1 : consumedBits <= 16 ? 2 : consumedBits <= 32 ? 4 : 8;
        LoadScalarStackBits(source, bytes, method, locals, writeLine);
        return true;
    }

    private static void LoadIntegerBits(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        // Native scalar constants are 64-bit bit patterns. conv.u8 on an i4
        // literal zero-extends it, so -1 must start as i8 before normalization.
        if (operand is Immediate immediate)
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldc_I8, immediate.Value);
        else
            LoadOperand(operand, method, locals, writeLine);
    }

    private static void EmitFloatFlag(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        var width = (int)((Immediate)instruction.Operands[3]).Value;
        var flag = (IntegerFlag)((Immediate)instruction.Operands[4]).Value;
        if (width is not (32 or 64) || flag is < IntegerFlag.Zero or > IntegerFlag.Parity)
            throw new DecompilerException("Invalid scalar floating comparison");
        switch (flag)
        {
            case IntegerFlag.Overflow or IntegerFlag.Sign:
                il.Add(CilOpCodes.Ldc_I4_0);
                break;
            case IntegerFlag.Carry:
                Load(1); Load(2); il.Add(CilOpCodes.Clt_Un); // includes unordered (NaN)
                break;
            case IntegerFlag.Zero:
                Load(1); Load(2); il.Add(CilOpCodes.Ceq);
                Unordered(); il.Add(CilOpCodes.Or);
                break;
            case IntegerFlag.Parity:
                Unordered();
                break;
        }
        void Load(int index)
        {
            // COMISS/COMISD compare the register's physical low lane. A
            // managed aggregate or integer carrier is not a numeric cast.
            LoadFloatingLane(instruction.Operands[index], 0, width / 8, context, method, locals, writeLine);
        }
        void Unordered()
        {
            Load(1); Load(1); il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq);
            Load(2); Load(2); il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq);
            il.Add(CilOpCodes.Or);
        }
    }

    private static void EmitIntegerFlag(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        var width = (int)((Immediate)instruction.Operands[3]).Value;
        var flag = (IntegerFlag)((Immediate)instruction.Operands[4]).Value;
        var test = instruction.OpCode == OpCode.IntegerTestFlag;
        if (width is not (8 or 16 or 32 or 64) || flag is < IntegerFlag.Zero or > IntegerFlag.Parity)
            throw new DecompilerException("Invalid integer flag operation");
        // TEST clears CF/OF. Any memory operand was captured by the lifter
        // before the flag operations, so its access still happens exactly once.
        if (test && flag is IntegerFlag.Carry or IntegerFlag.Overflow)
        {
            il.Add(CilOpCodes.Ldc_I4_0);
            return;
        }

        var left = instruction.Operands[1];
        var right = instruction.Operands[2];
        if (!test && flag is IntegerFlag.Carry or IntegerFlag.Overflow && IsZeroConstant(right)
            && left is LocalVariable or Immediate)
        {
            il.Add(CilOpCodes.Ldc_I4_0);
            return;
        }
        // A Win64 by-value argument with exactly one reference field arrives
        // as that reference's register-sized carrier. Keep the argument a
        // managed value everywhere else, and project only this proven read.
        var sameReferenceOperand = ReferenceEquals(left, right) || left.Equals(right);
        left = ReferenceArgument(left);
        right = sameReferenceOperand ? left : ReferenceArgument(right);
        var referenceType = ManagedReference(left is StringLiteral ? context.AppContext.SystemTypes.SystemStringType : DestinationType(left))
            ?? ManagedReference(right is StringLiteral ? context.AppContext.SystemTypes.SystemStringType : DestinationType(right));
        if (referenceType is GenericParameterTypeAnalysisContext)
            referenceType = context.AppContext.SystemTypes.SystemObjectType;
        if (referenceType != null)
        {
            if (!IsReferenceOperand(left) || !IsReferenceOperand(right))
                throw new DecompilerException("Cannot compare a managed reference with native scalar or value storage");
            if (width == 64 && !test && flag == IntegerFlag.Carry && IsZeroConstant(left))
            {
                // The borrow from 0 - address depends only on nullness, so
                // it remains representable without exposing managed addresses.
                LoadOperand(right, method, locals, writeLine, referenceType);
                il.Add(CilOpCodes.Ldnull);
                il.Add(CilOpCodes.Ceq);
                il.Add(CilOpCodes.Ldc_I4_0);
                il.Add(CilOpCodes.Ceq);
                return;
            }
            if (width != 64 || flag != IntegerFlag.Zero)
                throw new DecompilerException("Cannot recover integer address flags from a managed reference");
            if (!test)
            {
                LoadOperand(left, method, locals, writeLine, referenceType);
                LoadOperand(right, method, locals, writeLine, referenceType);
                il.Add(CilOpCodes.Ceq);
            }
            else if (ReferenceEquals(left, right) || left.Equals(right))
            {
                LoadOperand(left, method, locals, writeLine, referenceType);
                il.Add(CilOpCodes.Ldnull);
                il.Add(CilOpCodes.Ceq);
            }
            else if (IsZeroConstant(left) || IsZeroConstant(right))
                il.Add(CilOpCodes.Ldc_I4_1);
            else
                throw new DecompilerException("Cannot recover a bitwise test of managed references");
            return;
        }

        var factory = method.DeclaringModule!.CorLibTypeFactory;
        CilLocalVariable Temporary()
        {
            var local = new CilLocalVariable(factory.UInt64);
            method.CilMethodBody.LocalVariables.Add(local);
            return local;
        }
        var a = Temporary(); var b = Temporary();
        Load(left); il.Add(CilOpCodes.Stloc, a);
        Load(right); il.Add(CilOpCodes.Stloc, b);
        if (flag == IntegerFlag.Carry)
        {
            il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.Ldloc, b); il.Add(CilOpCodes.Clt_Un);
            return;
        }
        if (flag == IntegerFlag.Zero && !test)
        {
            il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.Ldloc, b); il.Add(CilOpCodes.Ceq);
            return;
        }
        var result = Temporary();
        il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.Ldloc, b);
        il.Add(test ? CilOpCodes.And : CilOpCodes.Sub); Normalize(); il.Add(CilOpCodes.Stloc, result);
        switch (flag)
        {
            case IntegerFlag.Zero:
                il.Add(CilOpCodes.Ldloc, result); il.Add(CilOpCodes.Ldc_I8, 0L); il.Add(CilOpCodes.Ceq);
                break;
            case IntegerFlag.Sign:
                il.Add(CilOpCodes.Ldloc, result); il.Add(CilOpCodes.Ldc_I8, 1L << (width - 1)); il.Add(CilOpCodes.And);
                Nonzero();
                break;
            case IntegerFlag.Overflow:
                il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.Ldloc, b); il.Add(CilOpCodes.Xor);
                il.Add(CilOpCodes.Ldloc, a); il.Add(CilOpCodes.Ldloc, result); il.Add(CilOpCodes.Xor); il.Add(CilOpCodes.And);
                il.Add(CilOpCodes.Ldc_I8, 1L << (width - 1)); il.Add(CilOpCodes.And);
                Nonzero();
                break;
            case IntegerFlag.Parity:
                // Fold the low byte to its population-count parity. Bits above
                // bit 7 cannot reach bit 0 through these three shifts.
                foreach (var shift in new[] { 4, 2, 1 })
                {
                    il.Add(CilOpCodes.Ldloc, result); il.Add(CilOpCodes.Ldloc, result);
                    il.Add(CilOpCodes.Ldc_I4, shift); il.Add(CilOpCodes.Shr_Un); il.Add(CilOpCodes.Xor); il.Add(CilOpCodes.Stloc, result);
                }
                il.Add(CilOpCodes.Ldloc, result); il.Add(CilOpCodes.Ldc_I8, 1L); il.Add(CilOpCodes.And);
                il.Add(CilOpCodes.Ldc_I8, 0L); il.Add(CilOpCodes.Ceq);
                break;
        }

        void Load(IOperand operand)
        {
            // CMP/TEST consume physical register bits. A scalar aggregate
            // must pass the same layout and defined-byte proof as extraction.
            if (!TryLoadScalarRegisterBits(operand, width, method, locals, writeLine))
                LoadIntegerBits(operand, method, locals, writeLine);
            Normalize();
        }
        void Normalize()
        {
            if (width != 64)
                il.Add(width switch { 8 => CilOpCodes.Conv_U1, 16 => CilOpCodes.Conv_U2, _ => CilOpCodes.Conv_U4 });
            il.Add(CilOpCodes.Conv_U8);
        }
        void Nonzero()
        {
            il.Add(CilOpCodes.Ldc_I8, 0L); il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Ceq);
        }
        IOperand ReferenceArgument(IOperand operand)
        {
            if (DestinationType(operand) is not { IsValueType: true } value
                || !NativeReferenceValueCopies.ContainsReferences(value)) return operand;
            if (width != 64 || !(flag == IntegerFlag.Zero || !test && flag == IntegerFlag.Carry && IsZeroConstant(left))
                || context.AppContext.Binary is not LibCpp2IL.PE.PE { is32Bit: false }
                || context.AppContext.InstructionSet is not InstructionSets.X86InstructionSet
                || operand is not LocalVariable { ParameterIndex: { } index, IsThis: false } argument
                || argument.Register.IsStorage || argument.Register.IsNativeValueStorage
                || index < 0 || index >= context.Parameters.Count
                || !NativeMethodInfoDispatchRecovery.SameType(value, context.Parameters[index].ParameterType)
                || Utils.TypeSizes.UnboxedSize(value, 8) != 8
                || value.Fields.Where(field => !field.IsStatic && (field.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToArray()
                    is not [var field]
                || field.Offset != 0 || ManagedReference(field.FieldType) == null
                || field.BackingData?.Field.RawFieldType is not { NumMods: 0, Byref: 0 })
                throw new DecompilerException("Cannot prove a single-reference native value argument comparison");
            NativeStackValueArguments.RequireStorageLayout(value, emitted: true, allowReferences: true);
            return new FieldReference(field, argument, 0);
        }
        bool IsReferenceOperand(IOperand operand) => operand is StringLiteral || IsZeroConstant(operand)
            || ManagedReference(DestinationType(operand)) != null;
        static TypeAnalysisContext? ManagedReference(TypeAnalysisContext? type) => type is { IsValueType: false }
            && type is not (RuntimeClassTypeAnalysisContext or RuntimeTypeMetadataAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
                or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext
                or PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
            ? type : null;
    }

    private static void EmitWideMultiply(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        var width = (int)((Immediate)instruction.Operands[3]).Value;
        var low = instruction.OpCode == OpCode.MultiplyLow;
        var signed = instruction.OpCode == OpCode.MultiplyHighSigned;
        if (width is not (8 or 16 or 32 or 64)) throw new DecompilerException($"Invalid integer multiplication width: {width}");

        if (low || width != 64)
        {
            LoadIntegerBits(instruction.Operands[1], method, locals, writeLine);
            ConvertInput();
            LoadIntegerBits(instruction.Operands[2], method, locals, writeLine);
            ConvertInput();
            il.Add(CilOpCodes.Mul);
            if (!low)
            {
                il.Add(CilOpCodes.Ldc_I4, width);
                il.Add(signed ? CilOpCodes.Shr : CilOpCodes.Shr_Un);
            }
            if (width != 64)
            {
                il.Add(CilOpCodes.Ldc_I8, (1L << width) - 1);
                il.Add(CilOpCodes.And);
            }
            return;
        }

        // Compute the high 64 bits with four 32-bit limbs. This is valid on
        // Unity's original corlib as well as the host, without a new BCL API.
        var factory = method.DeclaringModule!.CorLibTypeFactory;
        CilLocalVariable Temporary()
        {
            var local = new CilLocalVariable(factory.UInt64);
            method.CilMethodBody.LocalVariables.Add(local);
            return local;
        }
        var a = Temporary(); var b = Temporary();
        var a0 = Temporary(); var a1 = Temporary();
        var b0 = Temporary(); var b1 = Temporary();
        var u = Temporary(); var v = Temporary();
        LoadIntegerBits(instruction.Operands[1], method, locals, writeLine);
        il.Add(CilOpCodes.Conv_U8); il.Add(CilOpCodes.Stloc, a);
        LoadIntegerBits(instruction.Operands[2], method, locals, writeLine);
        il.Add(CilOpCodes.Conv_U8); il.Add(CilOpCodes.Stloc, b);
        Split(a, a0, a1); Split(b, b0, b1);
        il.Add(CilOpCodes.Ldloc, a1); il.Add(CilOpCodes.Ldloc, b0); il.Add(CilOpCodes.Mul);
        il.Add(CilOpCodes.Ldloc, a0); il.Add(CilOpCodes.Ldloc, b0); il.Add(CilOpCodes.Mul);
        il.Add(CilOpCodes.Ldc_I4, 32); il.Add(CilOpCodes.Shr_Un); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, u);
        il.Add(CilOpCodes.Ldloc, a0); il.Add(CilOpCodes.Ldloc, b1); il.Add(CilOpCodes.Mul);
        il.Add(CilOpCodes.Ldloc, u); il.Add(CilOpCodes.Ldc_I8, 0xffffffffL); il.Add(CilOpCodes.And);
        il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, v);
        il.Add(CilOpCodes.Ldloc, a1); il.Add(CilOpCodes.Ldloc, b1); il.Add(CilOpCodes.Mul);
        il.Add(CilOpCodes.Ldloc, u); il.Add(CilOpCodes.Ldc_I4, 32); il.Add(CilOpCodes.Shr_Un); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Ldloc, v); il.Add(CilOpCodes.Ldc_I4, 32); il.Add(CilOpCodes.Shr_Un); il.Add(CilOpCodes.Add);
        if (signed)
        {
            SubtractSignCorrection(a, b);
            SubtractSignCorrection(b, a);
        }

        void ConvertInput()
        {
            if (!low && width != 64)
                il.Add((width, signed) switch
                {
                    (8, true) => CilOpCodes.Conv_I1, (8, false) => CilOpCodes.Conv_U1,
                    (16, true) => CilOpCodes.Conv_I2, (16, false) => CilOpCodes.Conv_U2,
                    (32, true) => CilOpCodes.Conv_I4, (32, false) => CilOpCodes.Conv_U4,
                    _ => throw new DecompilerException("Invalid multiply operand width")
                });
            il.Add(signed ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
        }
        void Split(CilLocalVariable value, CilLocalVariable lower, CilLocalVariable upper)
        {
            il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Ldc_I8, 0xffffffffL); il.Add(CilOpCodes.And); il.Add(CilOpCodes.Stloc, lower);
            il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Ldc_I4, 32); il.Add(CilOpCodes.Shr_Un); il.Add(CilOpCodes.Stloc, upper);
        }
        void SubtractSignCorrection(CilLocalVariable signOf, CilLocalVariable value)
        {
            il.Add(CilOpCodes.Ldloc, signOf); il.Add(CilOpCodes.Ldc_I4, 63); il.Add(CilOpCodes.Shr);
            il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.And); il.Add(CilOpCodes.Sub);
        }
    }

    private static bool TryRequireReferenceCompleteLayout(TypeAnalysisContext type)
    {
        try { NativeReferenceValueCopies.RequireCompleteLayout(type); return true; }
        catch (DecompilerException) { return false; }
    }

    private static bool IsExceptionType(TypeAnalysisContext type)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (TypeAnalysisContext? current = type; current != null && seen.Add(current); current = current.BaseType)
            if (current.FullName == "System.Exception") return true;
        return false;
    }

    private static void LoadOperand(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine,
        TypeAnalysisContext? expectedType = null, bool allowZeroDefaultRefStruct = false)
    {
        var instructions = method.CilMethodBody!.Instructions;

        var module = method.DeclaringModule!;

        if (expectedType is { IsEnumType: true, EnumUnderlyingType: { } underlying })
            expectedType = underlying;

        // A scalar floating formal consumes the low bits of an XMM register.
        // The preserved register may carry a complete aggregate, whose first
        // dword/qword must be read as bits rather than converted numerically.
        if (expectedType?.FullName is "System.Single" or "System.Double"
            && operand is LocalVariable { Type: { IsValueType: true, IsEnumType: false } vector } vectorLocal
            && vectorLocal.Register.Name.StartsWith("xmm", System.StringComparison.Ordinal)
            && Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(vector, 8) == 16)
        {
            NativeAggregateFieldAnalysisContext.Create(vector).RequireManagedLayout();
            var copy = new CilLocalVariable(vector.ToTypeSignature());
            method.CilMethodBody.LocalVariables.Add(copy);
            LoadLocal(vectorLocal, method, locals);
            instructions.Add(CilOpCodes.Stloc, copy);
            instructions.Add(CilOpCodes.Ldloca, copy);
            instructions.Add(expectedType.FullName == "System.Single" ? CilOpCodes.Ldind_R4 : CilOpCodes.Ldind_R8);
            return;
        }

        // A zero constant targeting an open generic parameter T must use initobj !T (valid for both
        // value and reference instantiations in verifiable CIL) rather than ldnull.
        if (expectedType is GenericParameterTypeAnalysisContext && IsZeroConstant(operand))
        {
            var defaultLocal = new CilLocalVariable(expectedType.ToTypeSignature());
            method.CilMethodBody.LocalVariables.Add(defaultLocal);
            instructions.Add(CilOpCodes.Ldloca, defaultLocal);
            instructions.Add(CilOpCodes.Initobj, expectedType.ToTypeSignature().ToTypeDefOrRef());
            instructions.Add(CilOpCodes.Ldloc, defaultLocal);
            return;
        }

        // Pointer and byref contexts consume an address, not an object reference.
        // Keep native zero on the integer stack instead of emitting ldnull.
        if (IsZeroConstant(operand) && (expectedType is PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            || expectedType?.FullName is "System.IntPtr" or "System.UIntPtr"))
        {
            instructions.Add(CilOpCodes.Ldc_I4_0);
            instructions.Add(CilOpCodes.Conv_U);
            return;
        }

        // A null reference reaches us as an integer zero, which would otherwise be emitted as a literal 0
        // and read back as a cast from a number.
        if (expectedType is { IsValueType: false } && IsZeroConstant(operand))
        {
            instructions.Add(CilOpCodes.Ldnull);
            return;
        }

        // Coercions between an open generic parameter T and a reference type (e.g. System.Object or
        // a base/interface constraint): box !T -> object, and object -> unbox.any !T.
        if (expectedType != null && operand is LocalVariable or FieldReference or ArrayAccess)
        {
            var actualOpType = DestinationType(operand);
            if (actualOpType is GenericParameterTypeAnalysisContext actualGp
                && expectedType is not GenericParameterTypeAnalysisContext && !expectedType.IsValueType)
            {
                LoadOperand(operand, method, locals, writeLine, actualGp);
                instructions.Add(CilOpCodes.Box, actualGp.ToTypeSignature().ToTypeDefOrRef());
                return;
            }
            if (expectedType is PointerTypeAnalysisContext expectedPtrType
                && actualOpType is ByRefTypeAnalysisContext actualByRefType
                && NativeMethodInfoDispatchRecovery.SameType(actualByRefType.ElementType, expectedPtrType.ElementType)
                && NativeScalarValueLayout.Width(expectedPtrType.ElementType) != null)
            {
                var pinnedLocal = new CilLocalVariable(new PinnedTypeSignature(actualByRefType.ElementType.ToTypeSignature().MakeByReferenceType()));
                method.CilMethodBody!.LocalVariables.Add(pinnedLocal);
                LoadOperand(operand, method, locals, writeLine, actualByRefType);
                instructions.Add(CilOpCodes.Stloc, pinnedLocal);
                instructions.Add(CilOpCodes.Ldloc, pinnedLocal);
                instructions.Add(CilOpCodes.Conv_U);
                return;
            }
            if (expectedType is GenericParameterTypeAnalysisContext expectedGp
                && actualOpType is { IsValueType: false } and not GenericParameterTypeAnalysisContext)
            {
                LoadOperand(operand, method, locals, writeLine, actualOpType);
                instructions.Add(CilOpCodes.Unbox_Any, expectedGp.ToTypeSignature().ToTypeDefOrRef());
                return;
            }
        }

        // A scalar stack argument can carry a complete reference-free value
        // structure. Load that value from its proved bytes, rather than leave
        // an integer on the evaluation stack for a structure parameter.
        if (operand is MemoryOperand { IsLocalStorage: true } scalarBytes
            && expectedType is { IsValueType: true, IsEnumType: false }
            && NativeFieldSpanAnalysisContext.Width(expectedType) == null
            && expectedType.FullName is not ("System.IntPtr" or "System.UIntPtr")
            && expectedType.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
            && expectedType.AppContext.InstructionSet is InstructionSets.X86InstructionSet)
        {
            if (scalarBytes.WidthBits == 128 && scalarBytes.Addend == 0
                && scalarBytes.Base is LocalVariable { Register.IsNativeValueStorage: true, Type: { } wholeSrcType } wholeSrcLocal
                && NativeMethodInfoDispatchRecovery.SameType(wholeSrcType, expectedType)
                && Utils.TypeSizes.UnboxedSize(wholeSrcType, wholeSrcType.AppContext.Binary.PointerSizeBytes) == 16
                && NativeStackValueArguments.IsManagedWholeValueLayout(wholeSrcType))
            {
                NativeAggregateFieldAnalysisContext.CreateWholeValue(wholeSrcType).RequireManagedLayout();
                LoadLocal(wholeSrcLocal, method, locals);
                return;
            }
            if (NativeScalarValueLayout.MemoryWidth(expectedType) is { } width)
            {
                if (scalarBytes.WidthBits != width)
                    throw new DecompilerException("Scalar stack value read differs from its native width");
                LoadNativeMemoryAddress(scalarBytes, method, locals, writeLine, expectedType);
                instructions.Add(CilOpCodes.Ldobj, expectedType.ToTypeSignature().ToTypeDefOrRef());
                return;
            }
            if (NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(expectedType, true, out var stackPlan))
            {
                if (scalarBytes.WidthBits != stackPlan.SizeBytes * 8)
                    throw new DecompilerException("Scalar stack value read differs from its native width");
                EmitLoadAutoLayoutFromStack(scalarBytes, expectedType, stackPlan, method, locals, writeLine);
                return;
            }
            throw new DecompilerException("Cannot recover a scalar stack value with an unproven layout");
        }

        // A scalar floating register can hold every byte of a small native
        // value. Read those bytes with the same layout and width proof as an
        // integer register, without introducing a numeric conversion.
        if (expectedType is { IsValueType: true, IsEnumType: false }
            && NativeFieldSpanAnalysisContext.Width(expectedType) == null
            && (IsNativeIntegerValue(operand) || operand is FloatLiteral or DoubleLiteral
                || DestinationType(operand)?.FullName is "System.Single" or "System.Double")
            && expectedType.FullName is not ("System.IntPtr" or "System.UIntPtr")
            && expectedType.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
            && expectedType.AppContext.InstructionSet is InstructionSets.X86InstructionSet)
        {
            if (NativeScalarValueLayout.RegisterWidth(expectedType) is { } width)
            {
                LoadScalarFieldBits(operand, width / 8, method, locals, writeLine);
                var bits = new CilLocalVariable(width == 64 ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.Int32);
                method.CilMethodBody!.LocalVariables.Add(bits);
                instructions.Add(CilOpCodes.Stloc, bits);
                instructions.Add(CilOpCodes.Ldloca, bits);
                instructions.Add(CilOpCodes.Ldobj, expectedType.ToTypeSignature().ToTypeDefOrRef());
                return;
            }
            if (NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(expectedType, true, out var regPlan))
            {
                EmitLoadAutoLayoutFromBits(operand, expectedType, regPlan, method, locals, writeLine);
                return;
            }
            if (allowZeroDefaultRefStruct && operand is Immediate { Value: 0 }
                && Utils.TypeSizes.UnboxedSize(expectedType, expectedType.AppContext.Binary.PointerSizeBytes) is 1 or 2 or 4 or 8
                && NativeReferenceValueCopies.ContainsReferences(expectedType)
                && (NativeStackValueArguments.IsManagedWholeValueLayout(expectedType)
                    || TryRequireReferenceCompleteLayout(expectedType)))
            {
                var defLocal = new CilLocalVariable(expectedType.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(defLocal);
                instructions.Add(CilOpCodes.Ldloca, defLocal);
                instructions.Add(CilOpCodes.Initobj, expectedType.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Ldloc, defLocal);
                return;
            }
            throw new DecompilerException("Cannot recover a native scalar value from integer bits with an unproven layout");
        }

        // Native registers retain their full bits, but a managed signature
        // consumes its declared integer width. Literal magnitude is not a
        // substitute for that width (e.g. uint.MaxValue and a small Int64).
        if (operand is Immediate integer && expectedType != null)
        {
            int? narrow = expectedType.FullName switch
            {
                "System.Boolean" => unchecked((byte)integer.Value) == 0 ? 0 : 1,
                "System.Byte" => unchecked((byte)integer.Value),
                "System.SByte" => unchecked((sbyte)integer.Value),
                "System.Int16" => unchecked((short)integer.Value),
                "System.UInt16" or "System.Char" => unchecked((ushort)integer.Value),
                "System.Int32" or "System.UInt32" => unchecked((int)integer.Value),
                _ => null,
            };
            if (narrow is { } value)
            {
                instructions.Add(CilOpCodes.Ldc_I4, value);
                return;
            }
            if (expectedType.FullName is "System.Int64" or "System.UInt64")
            {
                instructions.Add(CilOpCodes.Ldc_I8, integer.Value);
                return;
            }
        }

        // Managed signatures consume their declared width, while a preserved
        // partial native register is represented by its full 64-bit value.
        if (expectedType != null && operand is LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } wide)
        {
            var conversion = expectedType.FullName switch
            {
                "System.Boolean" or "System.Byte" => (CilOpCode?)CilOpCodes.Conv_U1,
                "System.SByte" => CilOpCodes.Conv_I1,
                "System.Int16" => CilOpCodes.Conv_I2,
                "System.UInt16" or "System.Char" => CilOpCodes.Conv_U2,
                "System.Int32" => CilOpCodes.Conv_I4,
                "System.UInt32" => CilOpCodes.Conv_U4,
                _ => null,
            };
            if (conversion is { } narrow)
            {
                LoadLocal(wide, method, locals); instructions.Add(narrow);
                if (expectedType.FullName == "System.Boolean")
                {
                    instructions.Add(CilOpCodes.Ldc_I4_0); instructions.Add(CilOpCodes.Cgt_Un);
                }
                return;
            }
        }

        switch (operand)
        {
            case VectorZeroLiteral:
                if (expectedType is { IsValueType: true } && expectedType.FullName is not ("System.Int64" or "System.UInt64")
                    && NativeFieldSpanAnalysisContext.Width(expectedType) == null)
                {
                    if (NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(expectedType, true, out _)
                        || ((expectedType is GenericInstanceTypeAnalysisContext
                                || (NativeStackValueArguments.HasNestedAutoOrGenericLayout(expectedType)
                                    && (Utils.TypeSizes.UnboxedSize(expectedType, expectedType.AppContext.Binary.PointerSizeBytes) > 16
                                        || NativeReferenceValueCopies.ContainsReferences(expectedType))))
                            && NativeStackValueArguments.IsManagedWholeValueLayout(expectedType)))
                    { /* initobj zero-initializes every managed field cleanly */ }
                    else if (NativeReferenceValueCopies.ContainsReferences(expectedType))
                        NativeReferenceValueCopies.RequireCompleteLayout(expectedType);
                    else if (Utils.TypeSizes.UnboxedSize(expectedType, expectedType.AppContext.Binary.PointerSizeBytes) >= 16
                        && NativeStackValueArguments.IsManagedWholeValueLayout(expectedType))
                        NativeStackValueArguments.RequireStorageLayout(expectedType, emitted: true, allowReferences: true);
                    else
                        NativeAggregateFieldAnalysisContext.Create(expectedType).RequireManagedLayout();
                    var value = new CilLocalVariable(expectedType.ToTypeSignature()); method.CilMethodBody.LocalVariables.Add(value);
                    instructions.Add(CilOpCodes.Ldloca, value); instructions.Add(CilOpCodes.Initobj, expectedType.ToTypeSignature().ToTypeDefOrRef());
                    instructions.Add(CilOpCodes.Ldloc, value);
                }
                else if (expectedType?.FullName == "System.Single") instructions.Add(CilOpCodes.Ldc_R4, 0f);
                else if (expectedType?.FullName == "System.Double") instructions.Add(CilOpCodes.Ldc_R8, 0d);
                else if (expectedType?.FullName is "System.Int64" or "System.UInt64") instructions.Add(CilOpCodes.Ldc_I8, 0L);
                else if (expectedType is { IsValueType: false } && expectedType is not PointerTypeAnalysisContext) instructions.Add(CilOpCodes.Ldnull);
                else instructions.Add(CilOpCodes.Ldc_I4_0);
                break;
            case Immediate { Value: >= int.MinValue and <= int.MaxValue } immediate:
                instructions.Add(CilOpCodes.Ldc_I4, (int)immediate.Value);
                break;
            case Immediate immediate:
                instructions.Add(CilOpCodes.Ldc_I8, immediate.Value);
                break;
            case FloatLiteral f:
                if (float.IsNaN(f.Value))
                    LoadFloatingConstantBits(System.BitConverter.ToInt32(System.BitConverter.GetBytes(f.Value), 0), false, method);
                else instructions.Add(CilOpCodes.Ldc_R4, f.Value);
                break;
            case DoubleLiteral d:
                if (double.IsNaN(d.Value))
                    LoadFloatingConstantBits(System.BitConverter.DoubleToInt64Bits(d.Value), true, method);
                else instructions.Add(CilOpCodes.Ldc_R8, d.Value);
                break;
            case StringLiteral s:
                instructions.Add(CilOpCodes.Ldstr, s.Value);
                break;
            case LocalVariable local:
                if (expectedType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } byRefElem }
                    && local is { ParameterIndex: not null, IsThis: false, Type: { } actualParamType }
                    && byRefElem.AppContext.Binary is LibCpp2IL.PE.PE { is32Bit: false }
                    && NativeScalarValueLayout.Width(byRefElem) == null
                    && NativeMethodInfoDispatchRecovery.SameType(actualParamType, byRefElem))
                {
                    // On Win64, >8B by-value struct parameters are passed by hidden pointer; when forwarded
                    // directly to a callee taking `ref/in T` (e.g. Unity `*_Injected`), pass `ldarga`.
                    LoadLocalAddress(local, method, locals);
                    break;
                }
                if (local.Register.IsNativeValueStorage)
                {
                    var nativeArgType = local.Type ?? throw new DecompilerException("Untyped native value argument storage");
                    if (!((nativeArgType is GenericInstanceTypeAnalysisContext || NativeStackValueArguments.HasNestedAutoOrGenericLayout(nativeArgType))
                        && NativeStackValueArguments.IsManagedWholeValueLayout(nativeArgType)))
                        NativeStackValueArguments.RequireLayout(nativeArgType, true, true);
                }
                LoadLocal(local, method, locals);
                break;
            case ArrayLength arrayLength:
                LoadLocal(arrayLength.Array, method, locals);
                if (arrayLength.Array.Type?.FullName == "System.Array"
                    && arrayLength.Array.Type.Methods.FirstOrDefault(m => !m.IsStatic && m.Name == "get_Length" && m.Parameters.Count == 0) is { } getLen)
                {
                    instructions.Add(CilOpCodes.Callvirt, getLen.ToMethodDescriptor());
                }
                else
                {
                    instructions.Add(CilOpCodes.Ldlen);
                    instructions.Add(CilOpCodes.Conv_I4);
                }
                break;
            case AddressOf { Target: LocalVariable addressed }:
                LoadLocalAddress(addressed, method, locals);
                break;
            case AddressOf { Target: MemoryOperand { IsLocalStorage: true, ValueViewType: { } valueView } viewAddress }:
                if (viewAddress.Base is not LocalVariable { Type: { } viewOwnerType } viewOwner
                    || viewAddress.Index != null || viewAddress.Scale != 0 || viewAddress.Addend != 0
                    || expectedType is not ByRefTypeAnalysisContext expectedReference
                    || !NativeMethodInfoDispatchRecovery.SameType(expectedReference.ElementType, valueView)
                    || NativeReferenceValueCopies.ContainsReferences(viewOwnerType) || NativeReferenceValueCopies.ContainsReferences(valueView))
                    throw new DecompilerException("Cannot prove a managed native value storage view");
                NativeStackValueArguments.RequireLayout(viewOwnerType, true);
                NativeStackValueArguments.RequireLayout(valueView, true);
                var viewSize = Utils.TypeSizes.UnboxedSize(valueView, valueView.AppContext.Binary.PointerSizeBytes);
                if (viewSize <= 0 || viewSize > NativeLocalStorageSize(viewOwner) || viewAddress.WidthBits != viewSize * 8)
                    throw new DecompilerException("Native value view exceeds its original storage");
                LoadLocalAddress(viewOwner, method, locals);
                var viewFrom = new GenericParameterSignature(GenericParameterType.Method, 0).MakeByReferenceType();
                var viewTo = new GenericParameterSignature(GenericParameterType.Method, 1).MakeByReferenceType();
                var viewApi = module.DefaultImporter.ImportType(typeof(System.Runtime.CompilerServices.Unsafe))
                    .CreateMemberReference("As", MethodSignature.CreateStatic(viewTo, 2, [viewFrom]));
                instructions.Add(CilOpCodes.Call, viewApi.MakeGenericInstanceMethod([viewOwnerType.ToTypeSignature(), valueView.ToTypeSignature()]));
                break;
            case AddressOf { Target: MemoryOperand { IsLocalStorage: true } stackAddress }:
                var addressType = expectedType is ByRefTypeAnalysisContext reference ? reference.ElementType
                    : expectedType is PointerTypeAnalysisContext pointer ? pointer.ElementType : expectedType?.AppContext.SystemTypes.SystemByteType
                        ?? ((LocalVariable)stackAddress.Base!).Type!.AppContext.SystemTypes.SystemByteType;
                LoadNativeMemoryAddress(stackAddress, method, locals, writeLine, addressType);
                break;
            case AddressOf { Target: FieldReference addressedField }:
                if (addressedField.Field is NativeScalarFieldAccessAnalysisContext addressedScalar)
                {
                    if (addressedScalar.IsManagedReferenceLeaf) LoadManagedReferenceLeafAddress(addressedField, method, locals);
                    else LoadScalarFieldAddress(addressedField, method, locals);
                    break;
                }
                if (addressedField.Field is NativeAggregateFieldAnalysisContext)
                {
                    LoadAggregateAddress(addressedField, method, locals);
                    break;
                }
                if (addressedField.Field is NativeFieldSpanAnalysisContext)
                {
                    LoadFieldSpanAddress(addressedField, method, locals);
                    break;
                }
                if (NativePropertyFieldReads.IsPrivateOutsideOwner(addressedField, method))
                {
                    LoadPrivateFieldStorage(addressedField, method, locals, true);
                    break;
                }
                if (addressedField.Field.IsStatic)
                    instructions.Add(CilOpCodes.Ldsflda, addressedField.Field.ToFieldDescriptor());
                else
                {
                    LoadFieldOwner(addressedField.Local, method, locals);
                    instructions.Add(CilOpCodes.Ldflda, addressedField.Field.ToFieldDescriptor());
                }
                break;
            case AddressOf { Target: ArrayAccess elementAddress }:
                LoadLocal(elementAddress.Array, method, locals);
                LoadOperand(elementAddress.Index, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldelema,
                    ((SzArrayTypeAnalysisContext)elementAddress.Array.Type!).ElementType.ToTypeSignature().ToTypeDefOrRef());
                break;
            case ArrayAccess arrayAccess:
                LoadLocal(arrayAccess.Array, method, locals);
                LoadOperand(arrayAccess.Index, method, locals, writeLine);
                if (DestinationType(arrayAccess.Index)?.FullName is "System.Int64" or "System.UInt64")
                    instructions.Add(CilOpCodes.Conv_I);
                instructions.Add(CilOpCodes.Ldelem,
                    ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType.ToTypeSignature().ToTypeDefOrRef());
                break;
            case FieldReference field:
                if (field.Field is NativeScalarFieldAccessAnalysisContext scalarAccess)
                {
                    // A complete native word consumed as its actual value type
                    // is a typed field copy. Loading integer bits instead would
                    // invent a numeric-to-struct conversion in IL/CSharp, and
                    // taking a readonly field address is unnecessary for a read.
                    if (scalarAccess.FieldPath.Count == 0
                        && expectedType != null && NativeMethodInfoDispatchRecovery.SameType(expectedType, scalarAccess.Storage.FieldType)
                        && NativeScalarValueLayout.MemoryWidth(scalarAccess.Storage.FieldType) is { } valueWidth)
                    {
                        if (scalarAccess.ByteOffset != 0 || scalarAccess.ClearUpper32 || valueWidth != scalarAccess.WidthBytes * 8)
                            throw new DecompilerException("Native scalar field read does not provide a complete managed value");
                        LoadFieldValue(new FieldReference(scalarAccess.Storage, field.Local, scalarAccess.Storage.Offset), method, locals);
                        break;
                    }
                    if (scalarAccess.IsManagedReferenceLeaf)
                    {
                        if (expectedType != null && !NativeReferenceValueCopies.IsReference(expectedType))
                            throw new DecompilerException("Cannot represent a managed reference field read as native scalar bits");
                        LoadScalarFieldParentAddress(field, method, locals, allowCopy: true);
                        var referenceLeaf = scalarAccess.FieldPath[^1];
                        if (NativePropertyFieldReads.IsPrivateOutsideOwner(referenceLeaf, method))
                        {
                            var copy = NativePropertyFieldReads.StorageHelper(referenceLeaf, false);
                            var getter = copy == null ? NativePropertyFieldReads.FindGetter(referenceLeaf, method) : null;
                            if (copy == null && getter == null)
                            {
                                if (!NativePropertyFieldReads.IsSingleReferenceStorage(referenceLeaf))
                                    throw new DecompilerException("Cannot recover an inaccessible managed reference field read");
                                // A value containing exactly one native/CLR
                                // reference has that reference at offset zero.
                                // Reinterpret its managed address, preserving
                                // GC tracking without a private field access.
                                var from = new GenericParameterSignature(GenericParameterType.Method, 0).MakeByReferenceType();
                                var to = new GenericParameterSignature(GenericParameterType.Method, 1).MakeByReferenceType();
                                var api = module.DefaultImporter.ImportType(typeof(System.Runtime.CompilerServices.Unsafe))
                                    .CreateMemberReference("As", MethodSignature.CreateStatic(to, 2, [from]));
                                instructions.Add(CilOpCodes.Call, api.MakeGenericInstanceMethod([referenceLeaf.DeclaringType.ToTypeSignature(), referenceLeaf.FieldType.ToTypeSignature()]));
                                instructions.Add(CilOpCodes.Ldind_Ref);
                            }
                            else instructions.Add(CilOpCodes.Call, getter?.ToMethodDescriptor() ?? copy!);
                        }
                        else instructions.Add(CilOpCodes.Ldfld, referenceLeaf.ToFieldDescriptor());
                        break;
                    }
                    if (expectedType?.FullName is "System.Single" or "System.Double"
                        && scalarAccess.FieldType.FullName is not ("System.Single" or "System.Double"))
                    {
                        var bytes = expectedType.FullName == "System.Single" ? 4 : 8;
                        if (scalarAccess.WidthBytes != bytes)
                            throw new DecompilerException("Native scalar field bits do not supply the floating consumer width");
                        var floatPin = LoadScalarFieldAddress(field, method, locals, true, true);
                        instructions.Add(bytes == 4 ? CilOpCodes.Ldind_R4 : CilOpCodes.Ldind_R8);
                        ReleaseScalarFieldPin(floatPin, method, expectedType.ToTypeSignature());
                        break;
                    }
                    var pinned = LoadScalarFieldAddress(field, method, locals, true, true);
                    var leaf = scalarAccess.FieldPath.LastOrDefault() ?? scalarAccess.Storage;
                    if (scalarAccess.ByteOffset == 0 && scalarAccess.WidthBytes is 4 or 8
                        && NativeScalarValueLayout.Width(leaf.FieldType) == scalarAccess.WidthBytes
                        && leaf.FieldType.FullName != field.Field.FieldType.FullName
                        && leaf.FieldType is not PointerTypeAnalysisContext)
                    {
                        // Copy the declared scalar before a bit view. A copied
                        // struct property is a value, not a C# ref expression.
                        var scalarCopy = new CilLocalVariable(leaf.FieldType.ToTypeSignature());
                        method.CilMethodBody.LocalVariables.Add(scalarCopy);
                        instructions.Add(CilOpCodes.Ldobj, leaf.FieldType.ToTypeSignature().ToTypeDefOrRef());
                        instructions.Add(CilOpCodes.Stloc, scalarCopy); instructions.Add(CilOpCodes.Ldloca, scalarCopy);
                    }
                    instructions.Add(field.Field.FieldType.FullName switch
                    {
                        "System.SByte" => CilOpCodes.Ldind_I1, "System.Byte" => CilOpCodes.Ldind_U1,
                        "System.Int16" => CilOpCodes.Ldind_I2, "System.UInt16" => CilOpCodes.Ldind_U2,
                        "System.Int32" => CilOpCodes.Ldind_I4, "System.UInt32" => CilOpCodes.Ldind_U4,
                        "System.Single" => CilOpCodes.Ldind_R4, "System.Double" => CilOpCodes.Ldind_R8,
                        _ => CilOpCodes.Ldind_I8,
                    });
                    ReleaseScalarFieldPin(pinned, method, scalarAccess.FieldType.ToTypeSignature());
                    if (expectedType?.FullName is "System.Int64" or "System.UInt64" && field.Field.FieldType.FullName is not ("System.Double" or "System.UInt64"))
                    {
                        if (scalarAccess.ClearUpper32)
                            instructions.Add(CilOpCodes.Conv_U4);
                        instructions.Add(!scalarAccess.ClearUpper32 && field.Field.FieldType.FullName is ("System.SByte" or "System.Int16" or "System.Int32")
                            ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
                    }
                    break;
                }
                if (field.Field is NativeAggregateFieldAnalysisContext aggregate)
                {
                    LoadAggregateAddress(field, method, locals, allowCopy: true);
                    instructions.Add(CilOpCodes.Ldobj, aggregate.ValueType.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                if (field.Field is NativeFieldSpanAnalysisContext span)
                {
                    LoadFieldSpanAddress(field, method, locals);
                    instructions.Add(span.FloatingRead ? CilOpCodes.Ldind_R8 : CilOpCodes.Ldind_I8);
                    if (!span.FloatingRead) instructions.Add(CilOpCodes.Conv_U8);
                    break;
                }
                LoadFieldValue(field, method, locals);
                if (expectedType?.FullName is "System.Int64" or "System.UInt64" && field.Field.FieldType.FullName == "System.Byte")
                    instructions.Add(CilOpCodes.Conv_U8);
                break;
            case MemoryOperand memory:
                if (expectedType is { IsValueType: true } constantType
                    && NativeReadOnlyValueConstants.TryRead(memory, constantType.AppContext.Binary, out var constantBytes))
                {
                    NativeReadOnlyValueConstants.Emit(constantType, method, constantBytes);
                    break;
                }
                if (memory.Base is LocalVariable { Type.FullName: "System.IntPtr" or "System.UIntPtr" }
                    && expectedType is { IsValueType: false } and not PointerTypeAnalysisContext)
                    throw new DecompilerException("Cannot recover a managed reference through an opaque native address");
                if (NativeMemoryStorageType(memory) is { } memoryType)
                {
                    LoadNativeMemoryAddress(memory, method, locals, writeLine, memoryType);
                    var loadCode = memoryType.FullName switch
                    {
                        "System.Boolean" or "System.Byte" => CilOpCodes.Ldind_U1,
                        "System.SByte" => CilOpCodes.Ldind_I1,
                        "System.Int16" => CilOpCodes.Ldind_I2,
                        "System.UInt16" or "System.Char" => CilOpCodes.Ldind_U2,
                        "System.Int32" => CilOpCodes.Ldind_I4,
                        "System.UInt32" => CilOpCodes.Ldind_U4,
                        "System.Int64" or "System.UInt64" => CilOpCodes.Ldind_I8,
                        "System.Single" => CilOpCodes.Ldind_R4,
                        "System.Double" => CilOpCodes.Ldind_R8,
                        "System.IntPtr" or "System.UIntPtr" => CilOpCodes.Ldind_I,
                        _ when memoryType is PointerTypeAnalysisContext => CilOpCodes.Ldind_I,
                        _ => memoryType.IsValueType || memoryType is GenericParameterTypeAnalysisContext ? CilOpCodes.Ldobj : CilOpCodes.Ldind_Ref,
                    };
                    instructions.Add(loadCode == CilOpCodes.Ldobj
                        ? new CilInstruction(loadCode, memoryType.ToTypeSignature().ToTypeDefOrRef()) : new CilInstruction(loadCode));
                    // A byte/char interior reference can be consumed by a
                    // signed native load. Retain its explicit interpretation
                    // when a C# decompiler follows the reference's type.
                    if (memory.Base is LocalVariable { Type: ByRefTypeAnalysisContext })
                    {
                        if (memoryType.FullName == "System.SByte") instructions.Add(CilOpCodes.Conv_I1);
                        else if (memoryType.FullName == "System.Int16") instructions.Add(CilOpCodes.Conv_I2);
                    }
                    if (expectedType?.FullName is "System.Int64" or "System.UInt64"
                        && memoryType.FullName is "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Char" or "System.Boolean")
                    {
                        if (memory.ClearUpper32)
                            instructions.Add(CilOpCodes.Conv_U4);
                        instructions.Add(!memory.ClearUpper32 && memoryType.FullName is "System.SByte" or "System.Int16" or "System.Int32" ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
                    }
                    else if (expectedType?.FullName is "System.Int32" or "System.UInt32"
                        && memoryType.FullName is "System.Int64" or "System.UInt64")
                        instructions.Add(CilOpCodes.Conv_I4);
                    else if (expectedType is PointerTypeAnalysisContext)
                        instructions.Add(CilOpCodes.Conv_U);
                    break;
                }
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unmanaged memory load: " + operand, method));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Ldc_I4_0);
                instructions.Add(CilOpCodes.Conv_I);
                break;
            case RuntimeMethodInfoAnalysisContext runtimeMethod:
                // A delegate constructor takes its target as a native pointer, which is exactly ldftn.
                if (expectedType?.FullName == "System.IntPtr")
                {
                    instructions.Add(CilOpCodes.Ldftn, runtimeMethod.RepresentedMethod.ToMethodDescriptor());
                    break;
                }

                throw new DecompilerException("Cannot represent an unrecovered native method-metadata pointer");
            case RuntimeFieldInfoAnalysisContext runtimeField:
                // fieldof(F), e.g. the handle InitializeArray takes.
                if (expectedType?.FullName == "System.RuntimeFieldHandle")
                {
                    instructions.Add(CilOpCodes.Ldtoken, runtimeField.RepresentedField.ToFieldDescriptor());
                    break;
                }

                throw new DecompilerException("Cannot represent an unrecovered native field-metadata pointer");
            case RuntimeTypeMetadataAnalysisContext nativeType:
                if (expectedType?.FullName == "System.RuntimeTypeHandle")
                {
                    instructions.Add(CilOpCodes.Ldtoken, nativeType.RepresentedType.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                throw new DecompilerException("Cannot represent an unrecovered native type-metadata pointer");
            case RuntimeClassTypeAnalysisContext or RgctxTableTypeAnalysisContext
                or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext:
                throw new DecompilerException("Cannot represent an unrecovered native runtime-metadata pointer");
            case TypeAnalysisContext type:
                if (expectedType?.FullName == "System.RuntimeTypeHandle")
                {
                    instructions.Add(CilOpCodes.Ldtoken, type.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                if (expectedType != null && expectedType.FullName != "System.Type")
                    throw new DecompilerException("Cannot represent a native class pointer as a managed type object");
                //typeof(T)
                var corLibScope = module.CorLibTypeFactory.CorLibScope;
                var typeFromHandle = corLibScope
                    .CreateTypeReference("System", "Type")
                    .CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(
                        corLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false),
                        [corLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));

                instructions.Add(CilOpCodes.Ldtoken, type.ToTypeSignature().ToTypeDefOrRef());
                instructions.Add(CilOpCodes.Call, typeFromHandle);
                break;
            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unknown operand: " + operand, method));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Ldnull);
                break;
        }
    }
    
    private static bool TryEmitExactTypeComparison(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var left = instruction.Operands[1];
        var right = instruction.Operands[2];

        IOperand typeOperand;
        LocalVariable objLocal;

        if (left is TypeAnalysisContext && IsKlassPointerLoad(right, out var rightLocal))
            (typeOperand, objLocal) = (left, rightLocal);
        else if (right is TypeAnalysisContext && IsKlassPointerLoad(left, out var leftLocal))
            (typeOperand, objLocal) = (right, leftLocal);
        else
            return false;

        var module = method.DeclaringModule!;
        var instructions = method.CilMethodBody!.Instructions;

        var getType = module.CorLibTypeFactory.CorLibScope
            .CreateTypeReference("System", "Object")
            .CreateMemberReference("GetType", MethodSignature.CreateInstance(
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false)));

        LoadLocal(objLocal, method, locals);
        instructions.Add(CilOpCodes.Callvirt, getType);
        LoadOperand(typeOperand, method, locals, writeLine); // emits typeof(T)
        instructions.Add(CilOpCodes.Ceq);

        if (instruction.OpCode == OpCode.CheckNotEqual)
        {
            instructions.Add(CilOpCodes.Ldc_I4_0);
            instructions.Add(CilOpCodes.Ceq);
        }

        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
        return true;
    }
    
    private static bool IsKlassPointerLoad(IOperand operand, out LocalVariable local)
    {
        if (operand is MemoryOperand { Index: null, Addend: 0, Scale: 0, Base: LocalVariable { Type.IsValueType: false } baseLocal })
        {
            local = baseLocal;
            return true;
        }

        local = null!;
        return false;
    }

    private static bool IsBoolean(IOperand operand, MethodAnalysisContext context) =>
        operand is LocalVariable { Type: { } type } && type == context.AppContext.SystemTypes.SystemBooleanType;

    private static bool IsZeroConstant(IOperand operand) => operand is Immediate { Value: 0 } or VectorZeroLiteral;
    
    private static TypeAnalysisContext? DestinationType(IOperand destination) =>
        destination switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null
        };

    private static void LoadLocalAddress(LocalVariable local, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var instructions = method.CilMethodBody!.Instructions;
        if (local.IsThis)
        {
            // Value-type this is already a managed reference to the instance.
            if (local.Type is { IsValueType: true })
                instructions.Add(CilOpCodes.Ldarg_0);
            else
                instructions.Add(CilOpCodes.Ldarga, method.Parameters.ThisParameter!);
            return;
        }
        if (local.ParameterIndex is { } index)
        {
            instructions.Add(CilOpCodes.Ldarga, method.Parameters.GetBySignatureIndex(index + method.Parameters.MethodSignatureIndexBase));
            return;
        }
        var parameter = method.Parameters.FirstOrDefault(p => p.Name == local.Name);
        if (parameter != null)
            instructions.Add(CilOpCodes.Ldarga, parameter);
        else
            instructions.Add(CilOpCodes.Ldloca, locals[local]);
    }

    private static void EmitFloatingBitwise(Instruction instruction, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.Operands is not [var destination, var first, var second, Immediate operation, Immediate precision]
            || precision.Value is not (32 or 64) || operation.Value is < 0 or > 2)
            throw new DecompilerException("Cannot prove scalar floating bitwise operands");
        var type = precision.Value == 32 ? "System.Single" : "System.Double";
        if (DestinationType(destination)?.FullName != type || !Input(first) || !Input(second))
            throw new DecompilerException("Cannot prove scalar floating bitwise precision");
        var body = method.CilMethodBody!;
        LoadScalarFieldBits(first, (int)precision.Value / 8, method, locals, writeLine);
        LoadScalarFieldBits(second, (int)precision.Value / 8, method, locals, writeLine);
        body.Instructions.Add(operation.Value switch { 0 => CilOpCodes.And, 1 => CilOpCodes.Or, _ => CilOpCodes.Xor });
        var factory = method.DeclaringModule!.CorLibTypeFactory;
        var storage = new CilLocalVariable(precision.Value == 32 ? factory.Int32 : factory.Int64);
        body.LocalVariables.Add(storage);
        body.Instructions.Add(CilOpCodes.Stloc, storage); body.Instructions.Add(CilOpCodes.Ldloca, storage);
        body.Instructions.Add(precision.Value == 32 ? CilOpCodes.Ldind_R4 : CilOpCodes.Ldind_R8);
        return;

        bool Input(IOperand operand) => operand is VectorZeroLiteral
            || precision.Value == 32 && operand is FloatLiteral || precision.Value == 64 && operand is DoubleLiteral
            || DestinationType(operand)?.FullName == type
            || precision.Value == 32 && DestinationType(operand)?.FullName == "System.Double";
    }

    private static List<FieldAnalysisContext>? TryGetSingleFieldChainAtZero(TypeAnalysisContext outer, TypeAnalysisContext inner)
    {
        var chain = new List<FieldAnalysisContext>();
        var cur = outer;
        for (var depth = 0; depth < 6; depth++)
        {
            if (!cur.IsValueType || cur.IsEnumType || cur is GenericInstanceTypeAnalysisContext) return null;
            var instanceFields = cur.Fields.Where(f => !f.IsStatic && (f.Attributes & System.Reflection.FieldAttributes.Literal) == 0).ToArray();
            if (instanceFields.Length != 1 || instanceFields[0].Offset != 0) return null;
            chain.Add(instanceFields[0]);
            cur = instanceFields[0].FieldType;
            if (NativeMethodInfoDispatchRecovery.SameType(cur, inner))
                return chain;
        }
        return null;
    }

    private static void LoadFloatingConstantBits(long bits, bool wide, MethodDefinition method)
    {
        // Source decompilers canonicalize floating NaN literals. An integer
        // local and a bitwise load retain the sign, payload and signaling bit
        // without arithmetic, allocations or framework initialization.
        var body = method.CilMethodBody!;
        var factory = method.DeclaringModule!.CorLibTypeFactory;
        var storage = new CilLocalVariable(wide ? factory.Int64 : factory.Int32);
        body.LocalVariables.Add(storage);
        if (wide) body.Instructions.Add(CilOpCodes.Ldc_I8, bits);
        else body.Instructions.Add(CilOpCodes.Ldc_I4, unchecked((int)bits));
        body.Instructions.Add(CilOpCodes.Stloc, storage);
        body.Instructions.Add(CilOpCodes.Ldloca, storage);
        body.Instructions.Add(wide ? CilOpCodes.Ldind_R8 : CilOpCodes.Ldind_R4);
    }

    private static void LoadScalarFieldParentAddress(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals,
        bool allowCopy = false)
    {
        var access = (NativeScalarFieldAccessAnalysisContext)field.Field;
        if (!access.Storage.IsStatic) LoadFieldOwner(field.Local, method, locals);
        Address(access.Storage);
        foreach (var component in access.FieldPath.Take(access.FieldPath.Count - 1)) Address(component);

        void Address(FieldAnalysisContext component)
        {
            var il = method.CilMethodBody!.Instructions;
            var emitted = component.GetFieldDefinition();
            if (emitted.IsInitOnly && !CanAddressReadonlyField(emitted, method))
            {
                if (!allowCopy) throw new DecompilerException("Cannot expose readonly managed reference parent storage for mutation");
                if (NativePropertyFieldReads.IsPrivateOutsideOwner(component, method))
                {
                    var readonlyCopy = NativePropertyFieldReads.StorageHelper(component, false);
                    var getter = readonlyCopy == null ? NativePropertyFieldReads.FindGetter(component, method) : null;
                    if (readonlyCopy == null && getter == null)
                        throw new DecompilerException("Cannot recover an inaccessible readonly managed reference parent field");
                    il.Add(CilOpCodes.Call, getter?.ToMethodDescriptor() ?? readonlyCopy!);
                }
                else il.Add(component.IsStatic ? CilOpCodes.Ldsfld : CilOpCodes.Ldfld, component.ToFieldDescriptor());
                var readonlyLocal = new CilLocalVariable(component.FieldType.ToTypeSignature()); method.CilMethodBody!.LocalVariables.Add(readonlyLocal);
                il.Add(CilOpCodes.Stloc, readonlyLocal); il.Add(CilOpCodes.Ldloca, readonlyLocal);
                return;
            }
            if (!NativePropertyFieldReads.IsPrivateOutsideOwner(component, method))
            {
                il.Add(component.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, component.ToFieldDescriptor());
                return;
            }
            var address = NativePropertyFieldReads.StorageHelper(component, true);
            var copy = address == null && allowCopy ? NativePropertyFieldReads.StorageHelper(component, false) : null;
            var copyGetter = address == null && copy == null && allowCopy ? NativePropertyFieldReads.FindGetter(component, method) : null;
            if (address == null && copy == null && copyGetter == null)
                throw new DecompilerException("Cannot recover an inaccessible managed reference parent field");
            il.Add(CilOpCodes.Call, copyGetter?.ToMethodDescriptor() ?? address ?? copy!);
            if (address != null) return;
            var local = new CilLocalVariable(component.FieldType.ToTypeSignature()); method.CilMethodBody.LocalVariables.Add(local);
            il.Add(CilOpCodes.Stloc, local); il.Add(CilOpCodes.Ldloca, local);
        }
    }

    private static void LoadManagedReferenceLeafAddress(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var leaf = ((NativeScalarFieldAccessAnalysisContext)field.Field).FieldPath[^1];
        var emitted = leaf.GetFieldDefinition();
        if (emitted.IsInitOnly && !CanAddressReadonlyField(emitted, method))
            throw new DecompilerException("Cannot expose readonly managed reference field storage for mutation");
        LoadScalarFieldParentAddress(field, method, locals);
        if (NativePropertyFieldReads.IsPrivateOutsideOwner(leaf, method))
        {
            if (NativePropertyFieldReads.StorageHelper(leaf, true) is not { } address)
                throw new DecompilerException("Cannot recover an inaccessible managed reference field address");
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, address);
        }
        else method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldflda, leaf.ToFieldDescriptor());
    }

    private static bool CanAddressReadonlyField(FieldDefinition field, MethodDefinition method) =>
        ReferenceEquals(method.DeclaringType, field.DeclaringType) && method.Name == (field.IsStatic ? ".cctor" : ".ctor");

    private static void LoadPrivateFieldStorage(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, bool address)
    {
        var helper = NativePropertyFieldReads.StorageHelper(field.Field, address);
        var getter = helper == null && !address ? NativePropertyFieldReads.FindGetter(field.Field, method) : null;
        if (helper == null && getter == null && !address && FrameworkFieldMethod(field, method, false) is { } reflected)
        {
            LoadFrameworkFieldIdentity(field, method, locals);
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, reflected);
            method.CilMethodBody.Instructions.Add(field.Field.FieldType.IsValueType ? CilOpCodes.Unbox_Any : CilOpCodes.Castclass,
                field.Field.FieldType.ToTypeSignature().ToTypeDefOrRef());
            return;
        }
        if (helper == null && getter == null)
            throw new DecompilerException($"Cannot recover inaccessible field storage {field.Field.DeclaringType.FullName}.{field.Field.Name} with an exact owner-side accessor");
        if (!field.Field.IsStatic) LoadFieldOwner(field.Local, method, locals);
        method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, getter?.ToMethodDescriptor() ?? helper!);
    }

    private static bool TryInitializeReadonlyReference(Instruction instruction, FieldReference field, MethodAnalysisContext context,
        MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (field.Field is NativeScalarFieldAccessAnalysisContext or NativeAggregateFieldAnalysisContext or NativeFieldSpanAnalysisContext
            || field.Field.IsStatic || field.Offset != field.Field.Offset || !NativeReferenceValueCopies.IsReference(field.Field.FieldType))
            return false;
        var declaration = field.Field.GetFieldDefinition();
        var owner = field.Field.DeclaringType;
        var template = owner is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : owner;
        if (!declaration.IsInitOnly || declaration.IsStatic || declaration.IsLiteral
            || declaration.Name != field.Field.Name || declaration.Signature!.FieldType is CustomModifierTypeSignature
            || template.GetExtraData<TypeDefinition>("AsmResolverType") != declaration.DeclaringType
            || declaration.DeclaringType!.Fields.Count(candidate => candidate.Name == declaration.Name) != 1
            || !NativePropertyFieldReads.HasAccessibleStorageType(owner, method)
            || !NativePropertyFieldReads.HasAccessibleStorageType(field.Field.FieldType, method)
            || !BoxableConstructorArgument(field.Field.FieldType)
            || instruction.Operands[1] is not (LocalVariable or Immediate { Value: 0 })
            || FrameworkReferenceFieldEmitter.GetPrepared(method.DeclaringModule!, true) is not { } helper
            || !NativeFreshObjectInitialization.IsUnescaped(context, instruction, field)) return false;
        var stored = new CilLocalVariable(field.Field.FieldType.ToTypeSignature());
        method.CilMethodBody!.LocalVariables.Add(stored);
        LoadOperand(instruction.Operands[1], method, locals, writeLine, field.Field.FieldType);
        var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Stloc, stored);
        LoadFrameworkFieldIdentity(field, method, locals);
        il.Add(CilOpCodes.Ldloc, stored);
        il.Add(CilOpCodes.Call, helper);
        return true;
    }

    private static MethodDefinition? FrameworkFieldMethod(FieldReference field, MethodDefinition method, bool write)
    {
        var owner = field.Field.DeclaringType;
        var declaration = field.Field.GetFieldDefinition();
        var template = owner is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : owner;
        if (field.Field is NativeScalarFieldAccessAnalysisContext or NativeAggregateFieldAnalysisContext or NativeFieldSpanAnalysisContext
            || template.GetExtraData<TypeDefinition>("AsmResolverType") != declaration.DeclaringType
            || declaration.Name != field.Field.Name
            || declaration.DeclaringType!.Fields.Count(candidate => candidate.Name == declaration.Name) != 1
            || field.Field.IsStatic || declaration.IsStatic || declaration.IsLiteral || write && declaration.IsInitOnly
            || declaration.Signature!.FieldType is CustomModifierTypeSignature
            || owner.IsValueType || owner.IsInterface || owner.IsDelegate || owner.FullName == "System.String"
            || owner.GenericParameters.Count != 0 || (owner.Attributes & TypeAttributes.Import) != 0
            || field.Local.Type is not { IsValueType: false } receiver || receiver is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || !NativeMethodInfoDispatchRecovery.IsReferenceAssignableTo(receiver, owner)
            || !CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringAssembly.Name)
            || !NativePropertyFieldReads.HasAccessibleStorageType(owner, method)
            || !NativePropertyFieldReads.HasAccessibleStorageType(field.Field.FieldType, method)
            || !BoxableConstructorArgument(field.Field.FieldType)) return null;
        return FrameworkReferenceFieldEmitter.GetPrepared(method.DeclaringModule!, write);
    }

    private static void LoadFrameworkFieldIdentity(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var il = method.CilMethodBody!.Instructions; var factory = method.DeclaringModule!.CorLibTypeFactory;
        LoadLocal(field.Local, method, locals);
        il.Add(CilOpCodes.Ldtoken, field.Field.DeclaringType.ToTypeSignature().ToTypeDefOrRef());
        var type = factory.CorLibScope.CreateTypeReference("System", "Type");
        il.Add(CilOpCodes.Call, type.CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(type.ToTypeSignature(false),
            [factory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)])));
        il.Add(CilOpCodes.Ldstr, field.Field.Name);
    }

    private static void LoadFieldValue(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        if (NativePropertyFieldReads.IsPrivateOutsideOwner(field, method)) LoadPrivateFieldStorage(field, method, locals, false);
        else if (field.Field.IsStatic) method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldsfld, field.Field.ToFieldDescriptor());
        else
        {
            LoadFieldOwner(field.Local, method, locals);
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldfld, field.Field.ToFieldDescriptor());
        }
    }

    private static void LoadFieldOwner(LocalVariable local, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        // A value-type receiver lives in its local or argument storage. Loading
        // its value cannot identify that storage for stfld/ldflda. ByRef<T> and
        // value-type this already carry a managed address, handled by these
        // existing loaders without boxing or taking another pointer level.
        if (local.Type is { IsValueType: true })
            LoadLocalAddress(local, method, locals);
        else
        {
            LoadLocal(local, method, locals);
            if (local.Type is GenericParameterTypeAnalysisContext gp)
                method.CilMethodBody!.Instructions.Add(CilOpCodes.Box, gp.ToTypeSignature().ToTypeDefOrRef());
        }
    }

    private static CilLocalVariable? LoadScalarFieldAddress(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals,
        bool allowGetterCopy = false, bool pinPointer = false)
    {
        var access = (NativeScalarFieldAccessAnalysisContext)field.Field;
        var storage = access.Storage;
        if (storage.GetFieldDefinition() is { IsInitOnly: true } readonlyStorage && !CanAddressReadonlyField(readonlyStorage, method))
        {
            if (!allowGetterCopy) throw new DecompilerException("Cannot expose readonly scalar field storage for mutation");
            if (access.FieldPath.Count == 0) RequireScalarCopyRange(storage.FieldType, access.ByteOffset, access.WidthBytes);
            LoadFieldValue(new FieldReference(storage, field.Local, storage.Offset), method, locals);
            var copy = new CilLocalVariable(storage.FieldType.ToTypeSignature()); method.CilMethodBody!.LocalVariables.Add(copy);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Stloc, copy); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloca, copy);
        }
        else if (NativePropertyFieldReads.IsPrivateOutsideOwner(storage, method))
        {
            var address = NativePropertyFieldReads.StorageHelper(storage, true);
            var helper = address ?? (allowGetterCopy ? NativePropertyFieldReads.StorageHelper(storage, false) : null);
            var getter = allowGetterCopy && helper == null ? NativePropertyFieldReads.FindGetter(storage, method) : null;
            if (helper == null && getter == null) throw new DecompilerException("Cannot recover an inaccessible private scalar field address");
            if (!storage.IsStatic) LoadFieldOwner(field.Local, method, locals);
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, getter?.ToMethodDescriptor() ?? helper!);
            if (address == null)
            {
                if (access.FieldPath.Count == 0) RequireScalarCopyRange(storage.FieldType, access.ByteOffset, access.WidthBytes);
                var copy = new CilLocalVariable(storage.FieldType.ToTypeSignature()); method.CilMethodBody.LocalVariables.Add(copy);
                method.CilMethodBody.Instructions.Add(CilOpCodes.Stloc, copy); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloca, copy);
            }
        }
        else
        {
            if (!storage.IsStatic) LoadFieldOwner(field.Local, method, locals);
            method.CilMethodBody!.Instructions.Add(storage.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, storage.ToFieldDescriptor());
        }
        for (var index = 0; index < access.FieldPath.Count; index++)
        {
            var component = access.FieldPath[index];
            if (NativePropertyFieldReads.IsPrivateOutsideOwner(component, method))
            {
                if (!allowGetterCopy || index != access.FieldPath.Count - 1 || access.ByteOffset != 0)
                    throw new DecompilerException("Cannot recover an inaccessible private scalar field address");
                TypeSignature copyType;
                if (NativePropertyFieldReads.FindGetter(component, method) is { } getter)
                {
                    RequireScalarCopyRange(component.FieldType, access.ByteOffset, access.WidthBytes);
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Call, getter.ToMethodDescriptor());
                    copyType = component.FieldType.ToTypeSignature();
                }
                else if (NativePropertyFieldReads.ScalarHelper(component, access.FieldType, access.WidthBytes, false) is { } helper)
                {
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Call, helper);
                    copyType = access.FieldType.ToTypeSignature();
                }
                else if (NativePropertyFieldReads.StorageHelper(component, false) is { } reader)
                {
                    // A prepared typed reader also covers private fields in
                    // closed framework values. Copy their exact stored value
                    // before reading its consumed bits, including flag bits
                    // that a public property may remove.
                    RequireScalarCopyRange(component.FieldType, access.ByteOffset, access.WidthBytes);
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Call, reader);
                    copyType = component.FieldType.ToTypeSignature();
                }
                else throw new DecompilerException("Cannot recover an inaccessible private scalar field address");
                var copy = new CilLocalVariable(copyType);
                method.CilMethodBody.LocalVariables.Add(copy);
                method.CilMethodBody.Instructions.Add(CilOpCodes.Stloc, copy);
                method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloca, copy);
            }
            else method.CilMethodBody.Instructions.Add(CilOpCodes.Ldflda, component.ToFieldDescriptor());
        }
        CilLocalVariable? pinned = null;
        var leaf = access.FieldPath.LastOrDefault() ?? storage;
        if (pinPointer && leaf.FieldType is PointerTypeAnalysisContext)
        {
            // A raw pointer cannot be a C# Unsafe.As<T> type argument. Keep
            // the field's managed address pinned while a typed native pointer
            // performs exactly this access, then release it before continuing.
            pinned = new CilLocalVariable(leaf.FieldType.ToTypeSignature().MakeByReferenceType().MakePinnedType());
            method.CilMethodBody!.LocalVariables.Add(pinned);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Stloc, pinned);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloc, pinned);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Conv_U);
        }
        if (access.ByteOffset != 0)
        {
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, access.ByteOffset);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        }
        if (pinned != null)
        {
            var pointer = new CilLocalVariable(access.FieldType.ToTypeSignature().MakePointerType());
            method.CilMethodBody!.LocalVariables.Add(pointer);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Stloc, pointer);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloc, pointer);
        }
        return pinned;
    }

    private static void RequireScalarCopyRange(TypeAnalysisContext type, int offset, int width)
    {
        var size = NativeScalarValueLayout.Width(type)
            ?? (NativeReferenceValueCopies.IsReference(type) ? type.AppContext.Binary.PointerSizeBytes : Utils.TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes));
        if (size <= 0 || offset < 0 || (long)offset + width > size)
            throw new DecompilerException("Native scalar read exceeds the copied managed field value");
    }

    private static void ReleaseScalarFieldPin(CilLocalVariable? pinned, MethodDefinition method, TypeSignature? resultType = null)
    {
        if (pinned == null) return;
        var il = method.CilMethodBody!.Instructions;
        var result = resultType == null ? null : new CilLocalVariable(resultType);
        if (result != null) { method.CilMethodBody.LocalVariables.Add(result); il.Add(CilOpCodes.Stloc, result); }
        il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Stloc, pinned);
        if (result != null) il.Add(CilOpCodes.Ldloc, result);
    }

    private static bool TryStorePrivateScalarField(FieldReference field, IOperand source, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var access = (NativeScalarFieldAccessAnalysisContext)field.Field;
        if (access.ByteOffset != 0) return false;
        if (access.FieldPath.Count == 0)
        {
            var storage = access.Storage;
            if (!NativePropertyFieldReads.IsPrivateOutsideOwner(storage, method)
                || NativeScalarValueLayout.Width(storage.FieldType) is { } scalar && scalar != access.WidthBytes
                || NativeScalarValueLayout.Width(storage.FieldType) == null && NativeScalarValueLayout.RegisterWidth(storage.FieldType) != access.WidthBytes * 8
                || NativePropertyFieldReads.FindSetter(storage, method) is not { } setter) return false;
            LoadFieldOwner(field.Local, method, locals);
            LoadOperand(source, method, locals, writeLine, storage.FieldType);
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, setter.ToMethodDescriptor());
            return true;
        }
        var leaf = access.FieldPath[^1];
        if (!NativePropertyFieldReads.IsPrivateOutsideOwner(leaf, method)) return false;
        if (NativePropertyFieldReads.FindSetter(leaf, method) is { } leafSetter
            && (NativeScalarValueLayout.Width(leaf.FieldType) is { } leafScalar && leafScalar == access.WidthBytes
                || NativeScalarValueLayout.Width(leaf.FieldType) == null && NativeScalarValueLayout.RegisterWidth(leaf.FieldType) == access.WidthBytes * 8))
        {
            LoadPrivateScalarOwnerAddress(field, method, locals);
            LoadOperand(source, method, locals, writeLine, leaf.FieldType);
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, leafSetter.ToMethodDescriptor());
            return true;
        }
        if (NativePropertyFieldReads.ScalarHelper(leaf, access.FieldType, access.WidthBytes, true) is not { } helper) return false;
        LoadPrivateScalarOwnerAddress(field, method, locals);
        LoadScalarStackBits(source, access.WidthBytes, method, locals, writeLine);
        method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, helper);
        return true;
    }

    private static void LoadPrivateScalarOwnerAddress(FieldReference field, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var access = (NativeScalarFieldAccessAnalysisContext)field.Field;
        var storage = access.Storage;
        if (NativePropertyFieldReads.IsPrivateOutsideOwner(storage, method))
        {
            if (NativePropertyFieldReads.StorageHelper(storage, true) is not { } address)
                throw new DecompilerException("Cannot recover an inaccessible private scalar field address");
            if (!storage.IsStatic) LoadFieldOwner(field.Local, method, locals);
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, address);
        }
        else
        {
            if (!storage.IsStatic) LoadFieldOwner(field.Local, method, locals);
            method.CilMethodBody!.Instructions.Add(storage.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, storage.ToFieldDescriptor());
        }
        var il = method.CilMethodBody!.Instructions;
        foreach (var component in access.FieldPath.Take(access.FieldPath.Count - 1))
        {
            if (NativePropertyFieldReads.IsPrivateOutsideOwner(component, method))
                throw new DecompilerException("Cannot recover an inaccessible private scalar field address");
            il.Add(CilOpCodes.Ldflda, component.ToFieldDescriptor());
        }
    }

    private static void LoadScalarFieldBits(IOperand source, int widthBytes, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        if (source is VectorZeroLiteral) il.Add(CilOpCodes.Ldc_I4_0);
        else if (source is FloatLiteral literal)
        {
            if (widthBytes > 4) throw new DecompilerException("Cannot prove all field bits from a narrower floating value");
            il.Add(CilOpCodes.Ldc_I4, System.BitConverter.ToInt32(System.BitConverter.GetBytes(literal.Value), 0));
        }
        else if (source is DoubleLiteral wideLiteral) il.Add(CilOpCodes.Ldc_I8, System.BitConverter.DoubleToInt64Bits(wideLiteral.Value));
        else if (DestinationType(source) is { FullName: "System.Single" or "System.Double" } floating)
        {
            var sourceWidth = floating.FullName == "System.Single" ? 4 : 8;
            if (widthBytes > sourceWidth) throw new DecompilerException("Cannot prove all field bits from a narrower floating value");
            var temporary = new CilLocalVariable(floating.ToTypeSignature()); method.CilMethodBody.LocalVariables.Add(temporary);
            LoadOperand(source, method, locals, writeLine, floating); il.Add(CilOpCodes.Stloc, temporary); il.Add(CilOpCodes.Ldloca, temporary);
            il.Add(sourceWidth == 4 ? CilOpCodes.Ldind_I4 : CilOpCodes.Ldind_I8);
        }
        else if (IsNativeIntegerValue(source))
        {
            if (source is not Immediate && (DestinationType(source) is not { } integer
                || NativeFieldSpanAnalysisContext.Width(integer) is not { } size || size < widthBytes))
                throw new DecompilerException("Cannot prove all field bits from a narrower native integer");
            LoadIntegerBits(source, method, locals, writeLine);
        }
        else throw new DecompilerException("Cannot recover a native scalar field bit store");
        il.Add(widthBytes switch { 1 => CilOpCodes.Conv_U1, 2 => CilOpCodes.Conv_U2, 4 => CilOpCodes.Conv_I4, _ => CilOpCodes.Conv_I8 });
    }

    private static void LoadScalarStackBits(IOperand source, int widthBytes, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (DestinationType(source) is { IsValueType: true, IsEnumType: false } value
            && NativeScalarValueLayout.Width(value) == null)
        {
            if (NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(value, true, out var autoPlan))
            {
                if (widthBytes <= 0 || widthBytes > autoPlan.SizeBytes)
                    throw new DecompilerException("Cannot prove all copied native scalar value bytes");
                EmitPackAutoLayoutBits(source, value, autoPlan, widthBytes, method, locals, writeLine);
                return;
            }
            NativeScalarValueLayout.RequireCopy(value, widthBytes);
            var temporary = new CilLocalVariable(value.ToTypeSignature()); method.CilMethodBody!.LocalVariables.Add(temporary);
            LoadOperand(source, method, locals, writeLine, value);
            var il = method.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Stloc, temporary); il.Add(CilOpCodes.Ldloca, temporary);
            il.Add(widthBytes switch { 1 => CilOpCodes.Ldind_U1, 2 => CilOpCodes.Ldind_U2, 4 => CilOpCodes.Ldind_U4, _ => CilOpCodes.Ldind_I8 });
        }
        else LoadScalarFieldBits(source, widthBytes, method, locals, writeLine);
    }

    private static void EmitLoadAutoLayoutFromStack(MemoryOperand scalarBytes, TypeAnalysisContext expectedType,
        NativeScalarValueLayout.AutoLayoutFieldPlan plan, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        var result = new CilLocalVariable(expectedType.ToTypeSignature());
        method.CilMethodBody.LocalVariables.Add(result);
        il.Add(CilOpCodes.Ldloca, result);
        il.Add(CilOpCodes.Initobj, expectedType.ToTypeSignature().ToTypeDefOrRef());

        foreach (var f in plan.Fields)
        {
            il.Add(CilOpCodes.Ldloca, result);
            var slice = new MemoryOperand(scalarBytes.Base, addend: scalarBytes.Addend + f.NativeOffset)
            {
                IsLocalStorage = true,
                WidthBits = f.WidthBytes * 8,
            };
            var underlying = f.InstantiatedType.IsEnumType && f.InstantiatedType.EnumUnderlyingType is { } u ? u : f.InstantiatedType;
            LoadNativeMemoryAddress(slice, method, locals, writeLine, underlying);
            il.Add(underlying.FullName switch
            {
                "System.Boolean" or "System.Byte" => CilOpCodes.Ldind_U1,
                "System.SByte" => CilOpCodes.Ldind_I1,
                "System.UInt16" or "System.Char" => CilOpCodes.Ldind_U2,
                "System.Int16" => CilOpCodes.Ldind_I2,
                "System.UInt32" => CilOpCodes.Ldind_U4,
                "System.Int32" => CilOpCodes.Ldind_I4,
                "System.Int64" or "System.UInt64" => CilOpCodes.Ldind_I8,
                "System.Single" => CilOpCodes.Ldind_R4,
                "System.Double" => CilOpCodes.Ldind_R8,
                _ => CilOpCodes.Ldind_I,
            });
            if (underlying.FullName == "System.Boolean")
            {
                il.Add(CilOpCodes.Ldc_I4_0);
                il.Add(CilOpCodes.Cgt_Un);
            }
            il.Add(CilOpCodes.Stfld, f.Field.ToFieldDescriptor());
        }

        il.Add(CilOpCodes.Ldloc, result);
    }

    private static void EmitLoadAutoLayoutFromBits(IOperand source, TypeAnalysisContext expectedType,
        NativeScalarValueLayout.AutoLayoutFieldPlan plan, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        var factory = method.DeclaringModule!.CorLibTypeFactory;
        LoadScalarFieldBits(source, plan.SizeBytes, method, locals, writeLine);
        il.Add(CilOpCodes.Conv_U8);
        var bits = new CilLocalVariable(factory.UInt64);
        method.CilMethodBody.LocalVariables.Add(bits);
        il.Add(CilOpCodes.Stloc, bits);

        var result = new CilLocalVariable(expectedType.ToTypeSignature());
        method.CilMethodBody.LocalVariables.Add(result);
        il.Add(CilOpCodes.Ldloca, result);
        il.Add(CilOpCodes.Initobj, expectedType.ToTypeSignature().ToTypeDefOrRef());

        foreach (var f in plan.Fields)
        {
            il.Add(CilOpCodes.Ldloca, result);
            il.Add(CilOpCodes.Ldloc, bits);
            if (f.NativeOffset != 0)
            {
                il.Add(CilOpCodes.Ldc_I4, f.NativeOffset * 8);
                il.Add(CilOpCodes.Shr_Un);
            }
            var underlying = f.InstantiatedType.IsEnumType && f.InstantiatedType.EnumUnderlyingType is { } u ? u : f.InstantiatedType;
            if (underlying.FullName == "System.Single")
            {
                var tmpI4 = new CilLocalVariable(factory.Int32);
                method.CilMethodBody.LocalVariables.Add(tmpI4);
                il.Add(CilOpCodes.Conv_I4);
                il.Add(CilOpCodes.Stloc, tmpI4);
                il.Add(CilOpCodes.Ldloca, tmpI4);
                il.Add(CilOpCodes.Ldind_R4);
            }
            else if (underlying.FullName == "System.Double")
            {
                var tmpI8 = new CilLocalVariable(factory.Int64);
                method.CilMethodBody.LocalVariables.Add(tmpI8);
                il.Add(CilOpCodes.Conv_I8);
                il.Add(CilOpCodes.Stloc, tmpI8);
                il.Add(CilOpCodes.Ldloca, tmpI8);
                il.Add(CilOpCodes.Ldind_R8);
            }
            else
            {
                il.Add(underlying.FullName switch
                {
                    "System.Boolean" or "System.Byte" => CilOpCodes.Conv_U1,
                    "System.SByte" => CilOpCodes.Conv_I1,
                    "System.UInt16" or "System.Char" => CilOpCodes.Conv_U2,
                    "System.Int16" => CilOpCodes.Conv_I2,
                    "System.UInt32" => CilOpCodes.Conv_U4,
                    "System.Int32" => CilOpCodes.Conv_I4,
                    "System.Int64" => CilOpCodes.Conv_I8,
                    "System.UInt64" => CilOpCodes.Conv_U8,
                    "System.IntPtr" => CilOpCodes.Conv_I,
                    _ => CilOpCodes.Conv_U,
                });
                if (underlying.FullName == "System.Boolean")
                {
                    il.Add(CilOpCodes.Ldc_I4_0);
                    il.Add(CilOpCodes.Cgt_Un);
                }
            }
            il.Add(CilOpCodes.Stfld, f.Field.ToFieldDescriptor());
        }

        il.Add(CilOpCodes.Ldloc, result);
    }

    private static void EmitPackAutoLayoutBits(IOperand source, TypeAnalysisContext valueType,
        NativeScalarValueLayout.AutoLayoutFieldPlan plan, int widthBytes, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var il = method.CilMethodBody!.Instructions;
        var factory = method.DeclaringModule!.CorLibTypeFactory;
        var temp = new CilLocalVariable(valueType.ToTypeSignature());
        method.CilMethodBody.LocalVariables.Add(temp);
        LoadOperand(source, method, locals, writeLine, valueType);
        il.Add(CilOpCodes.Stloc, temp);

        var packed = new CilLocalVariable(factory.UInt64);
        method.CilMethodBody.LocalVariables.Add(packed);
        il.Add(CilOpCodes.Ldc_I8, 0L);
        il.Add(CilOpCodes.Stloc, packed);

        foreach (var f in plan.Fields)
        {
            if (f.NativeOffset >= widthBytes) continue;
            il.Add(CilOpCodes.Ldloc, packed);
            il.Add(CilOpCodes.Ldloca, temp);
            il.Add(CilOpCodes.Ldfld, f.Field.ToFieldDescriptor());
            var underlying = f.InstantiatedType.IsEnumType && f.InstantiatedType.EnumUnderlyingType is { } u ? u : f.InstantiatedType;
            if (underlying.FullName == "System.Single")
            {
                var tmpF = new CilLocalVariable(factory.Single);
                method.CilMethodBody.LocalVariables.Add(tmpF);
                il.Add(CilOpCodes.Stloc, tmpF);
                il.Add(CilOpCodes.Ldloca, tmpF);
                il.Add(CilOpCodes.Ldind_U4);
                il.Add(CilOpCodes.Conv_U8);
            }
            else if (underlying.FullName == "System.Double")
            {
                var tmpD = new CilLocalVariable(factory.Double);
                method.CilMethodBody.LocalVariables.Add(tmpD);
                il.Add(CilOpCodes.Stloc, tmpD);
                il.Add(CilOpCodes.Ldloca, tmpD);
                il.Add(CilOpCodes.Ldind_I8);
                il.Add(CilOpCodes.Conv_U8);
            }
            else
            {
                if (f.WidthBytes == 1) il.Add(CilOpCodes.Conv_U1);
                else if (f.WidthBytes == 2) il.Add(CilOpCodes.Conv_U2);
                else if (f.WidthBytes == 4) il.Add(CilOpCodes.Conv_U4);
                il.Add(CilOpCodes.Conv_U8);
            }
            if (f.NativeOffset != 0)
            {
                il.Add(CilOpCodes.Ldc_I4, f.NativeOffset * 8);
                il.Add(CilOpCodes.Shl);
            }
            il.Add(CilOpCodes.Or);
            il.Add(CilOpCodes.Stloc, packed);
        }

        il.Add(CilOpCodes.Ldloc, packed);
        il.Add(widthBytes switch { 1 => CilOpCodes.Conv_U1, 2 => CilOpCodes.Conv_U2, 4 => CilOpCodes.Conv_U4, _ => CilOpCodes.Conv_I8 });
    }

    private static bool TryStoreScalarFieldBits(FieldReference field, IOperand source, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var destination = field.Field.FieldType;
        var sourceType = DestinationType(source);
        var destinationWidth = NativeFieldSpanAnalysisContext.Width(destination);
        var sourceWidth = source is FloatLiteral ? 4 : source is DoubleLiteral ? 8 : sourceType == null ? null : NativeFieldSpanAnalysisContext.Width(sourceType);
        var floatingDestination = destination.FullName is "System.Single" or "System.Double";
        var floatingSource = source is FloatLiteral or DoubleLiteral || sourceType?.FullName is "System.Single" or "System.Double";
        if (floatingDestination && source is MemoryOperand { IsLocalStorage: true } memory)
        {
            if (destinationWidth is not (4 or 8) || memory.WidthBits < destinationWidth * 8)
                throw new DecompilerException("Cannot prove all floating field bits from narrower native stack storage");
            Address();
            LoadNativeMemoryAddress(memory, method, locals, writeLine, destination);
            method.CilMethodBody!.Instructions.Add(destinationWidth == 4 ? CilOpCodes.Ldind_I4 : CilOpCodes.Ldind_I8);
            method.CilMethodBody.Instructions.Add(destinationWidth == 4 ? CilOpCodes.Stind_I4 : CilOpCodes.Stind_I8);
            return true;
        }
        if (floatingDestination && source is FloatLiteral or DoubleLiteral && sourceWidth == destinationWidth)
        {
            Address(); LoadScalarFieldBits(source, destinationWidth!.Value, method, locals, writeLine);
            method.CilMethodBody!.Instructions.Add(destinationWidth == 4 ? CilOpCodes.Stind_I4 : CilOpCodes.Stind_I8);
            return true;
        }
        if (floatingDestination && IsNativeIntegerValue(source))
        {
            if (source is not Immediate && (sourceWidth == null || sourceWidth < destinationWidth))
                throw new DecompilerException("Cannot prove all floating field bits from a narrower native integer");
            Address(); LoadIntegerBits(source, method, locals, writeLine);
            method.CilMethodBody!.Instructions.Add(destinationWidth == 4 ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_I8);
            method.CilMethodBody.Instructions.Add(destinationWidth == 4 ? CilOpCodes.Stind_I4 : CilOpCodes.Stind_I8);
            return true;
        }
        if (!floatingSource || destinationWidth is not (4 or 8)
            || floatingDestination && sourceWidth == destinationWidth) return false;
        if (sourceWidth < destinationWidth)
            throw new DecompilerException("Cannot prove all native field bits from a narrower floating value");
        Address(); LoadOperand(source, method, locals, writeLine, sourceType);
        if (sourceWidth == destinationWidth)
            method.CilMethodBody!.Instructions.Add(sourceWidth == 4 ? CilOpCodes.Stind_R4 : CilOpCodes.Stind_R8);
        else
        {
            // A dword MOV takes the low 32 bits of a double's native storage.
            var temporary = new CilLocalVariable(method.DeclaringModule!.CorLibTypeFactory.Double);
            method.CilMethodBody!.LocalVariables.Add(temporary);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Stloc, temporary);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloca, temporary);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldind_I4);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I4);
        }
        return true;

        void Address()
        {
            if (NativePropertyFieldReads.IsPrivateOutsideOwner(field, method))
            {
                LoadPrivateFieldStorage(field, method, locals, true);
                return;
            }
            if (!field.Field.IsStatic) LoadFieldOwner(field.Local, method, locals);
            method.CilMethodBody!.Instructions.Add(field.Field.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, field.Field.ToFieldDescriptor());
        }
    }

    private static void LoadFieldSpanAddress(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        var span = (NativeFieldSpanAnalysisContext)field.Field;
        span.RequireManagedLayout();
        LoadFieldOwner(field.Local, method, locals);
        method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldflda, span.First.ToFieldDescriptor());
    }

    private static void LoadAggregateAddress(FieldReference field, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, bool allowCopy = false)
    {
        var aggregate = (NativeAggregateFieldAnalysisContext)field.Field;
        aggregate.RequireManagedLayout();
        if (aggregate.StorageField is { } member)
        {
            if (NativePropertyFieldReads.IsPrivateOutsideOwner(member, method))
            {
                var address = NativePropertyFieldReads.StorageHelper(member, true);
                var helper = address ?? (allowCopy && NativeMethodInfoDispatchRecovery.SameType(member.FieldType, aggregate.ValueType)
                    ? NativePropertyFieldReads.StorageHelper(member, false) : null)
                    ?? throw new DecompilerException("Cannot recover inaccessible native aggregate storage");
                if (!member.IsStatic) LoadFieldOwner(field.Local, method, locals);
                method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, helper);
                if (address == null)
                {
                    var copy = new CilLocalVariable(member.FieldType.ToTypeSignature()); method.CilMethodBody.LocalVariables.Add(copy);
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Stloc, copy); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldloca, copy);
                }
            }
            else if (member.IsStatic) method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldsflda, member.ToFieldDescriptor());
            else
            {
                LoadFieldOwner(field.Local, method, locals);
                method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldflda, member.ToFieldDescriptor());
            }
        }
        else
        {
            if (field.Local.Type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                && field.Local.Type?.FullName != aggregate.ValueType.FullName)
                throw new DecompilerException("Cannot prove the native aggregate address");
            LoadFieldOwner(field.Local, method, locals);
        }
    }

    private static void LoadFieldSpanWord(IOperand input, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var type = DestinationType(input);
        if (type?.FullName == "System.Single" || input is FloatLiteral)
            throw new DecompilerException("Cannot prove all word bits from a scalar single value");
        if (type != null && type.FullName is not ("System.Int64" or "System.UInt64" or "System.Double"))
            throw new DecompilerException("Cannot prove all native word bits from a narrower scalar value");
        if (type?.FullName == "System.Double" || input is DoubleLiteral)
        {
            LoadOperand(input, method, locals, writeLine, type);
            var factory = method.DeclaringModule!.CorLibTypeFactory;
            var bits = factory.CorLibScope.CreateTypeReference("System", "BitConverter")
                .CreateMemberReference("DoubleToInt64Bits", MethodSignature.CreateStatic(factory.Int64, [factory.Double]));
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, bits);
        }
        else
            LoadOperand(input, method, locals, writeLine);
        method.CilMethodBody!.Instructions.Add(CilOpCodes.Conv_I8);
    }

    private static void EmitCompareExchange(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var width = ((Immediate)instruction.Operands[4]).Value;
        if (width is not (32 or 64))
            throw new DecompilerException("Unsupported atomic compare-exchange width");
        var type = width == 32 ? context.AppContext.SystemTypes.SystemInt32Type : context.AppContext.SystemTypes.SystemInt64Type;
        var storage = instruction.Operands[1];
        var storageType = CompareExchangeRecovery.StorageType(storage, context.AppContext.Binary.PointerSizeBytes);
        if (width == 64 && CompareExchangeRecovery.IsManagedReference(storageType))
        {
            if (storage is MemoryOperand referenceMemory)
                LoadNativeMemoryAddress(referenceMemory, method, locals, writeLine, storageType!);
            else
                LoadOperand(new AddressOf(storage), method, locals, writeLine);
            LoadOperand(instruction.Operands[2], method, locals, writeLine, storageType);
            LoadOperand(instruction.Operands[3], method, locals, writeLine, storageType);
            var referenceModule = method.DeclaringModule!;
            var genericType = new GenericParameterSignature(GenericParameterType.Method, 0);
            var genericExchange = referenceModule.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Interlocked")
                .CreateMemberReference("CompareExchange", MethodSignature.CreateStatic(genericType, 1,
                    [genericType.MakeByReferenceType(), genericType, genericType]));
            var specialized = new MethodSpecification(genericExchange, new GenericInstanceMethodSignature([storageType!.ToTypeSignature()]));
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, specialized);
            StoreToOperand(instruction.Operands[0], method, locals, writeLine);
            return;
        }
        if (storage is MemoryOperand memory && NativeMemoryStorageType(memory) is { } nativeType
            && nativeType.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
            LoadNativeMemoryAddress(memory, method, locals, writeLine, type);
        else if (storage is FieldReference or ArrayAccess && DestinationType(storage) is { } managedType
            && managedType.FullName == type.FullName)
            LoadOperand(new AddressOf(storage), method, locals, writeLine);
        else
            throw new DecompilerException("Cannot prove atomic compare-exchange integer storage");
        LoadOperand(instruction.Operands[2], method, locals, writeLine, type);
        LoadOperand(instruction.Operands[3], method, locals, writeLine, type);
        var module = method.DeclaringModule!;
        var signatureType = width == 32 ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Int64;
        var exchange = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Interlocked")
            .CreateMemberReference("CompareExchange", MethodSignature.CreateStatic(signatureType,
                [signatureType.MakeByReferenceType(), signatureType, signatureType]));
        method.CilMethodBody!.Instructions.Add(CilOpCodes.Call, exchange);
        StoreToOperand(instruction.Operands[0], method, locals, writeLine);
    }

    private static void EmitAtomicOr(Instruction instruction, MethodAnalysisContext context, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        if (instruction.Operands is not [LocalVariable result, var storage, LocalVariable or Immediate, Immediate { Value: 32 or 64 } width])
            throw new DecompilerException("Cannot recover atomic OR without integer operands and width");
        var type = width.Value == 32 ? context.AppContext.SystemTypes.SystemInt32Type : context.AppContext.SystemTypes.SystemInt64Type;
        var module = method.DeclaringModule!;
        var signature = width.Value == 32 ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Int64;
        var il = method.CilMethodBody!.Instructions;
        var value = new CilLocalVariable(signature);
        var expected = new CilLocalVariable(signature);
        var updated = new CilLocalVariable(signature);
        var observed = new CilLocalVariable(signature);
        foreach (var local in new[] { value, expected, updated, observed }) method.CilMethodBody.LocalVariables.Add(local);

        // Validate the address before emitting any fallback. A managed object
        // reference is not integer storage, even when the access has that width.
        void Address()
        {
            if (storage is MemoryOperand memory && memory.WidthBits == width.Value
                && (memory.IsLocalStorage || memory.Base is LocalVariable { Type: PointerTypeAnalysisContext { ElementType.IsValueType: true } }
                    || memory.Base is LocalVariable { Type: ByRefTypeAnalysisContext reference } && reference.ElementType.FullName == type.FullName)
                && NativeMemoryStorageType(memory)?.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
                LoadNativeMemoryAddress(memory, method, locals, writeLine, type);
            else if (storage is FieldReference or ArrayAccess && DestinationType(storage)?.FullName == type.FullName)
                LoadOperand(new AddressOf(storage), method, locals, writeLine);
            else
                throw new DecompilerException("Cannot prove atomic OR integer storage");
        }
        Address();
        il.Add(width.Value == 32 ? CilOpCodes.Ldind_I4 : CilOpCodes.Ldind_I8);
        il.Add(CilOpCodes.Stloc, expected);
        LoadOperand(instruction.Operands[2], method, locals, writeLine, type);
        il.Add(width.Value == 32 ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_I8);
        il.Add(CilOpCodes.Stloc, value);
        var loop = new CilInstruction(CilOpCodes.Ldloc, expected);
        var done = new CilInstruction(CilOpCodes.Ldloc, updated);
        il.Add(loop);
        il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Or); il.Add(CilOpCodes.Stloc, updated);
        Address();
        il.Add(CilOpCodes.Ldloc, updated); il.Add(CilOpCodes.Ldloc, expected);
        var exchange = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Threading", "Interlocked")
            .CreateMemberReference("CompareExchange", MethodSignature.CreateStatic(signature, [signature.MakeByReferenceType(), signature, signature]));
        il.Add(CilOpCodes.Call, exchange); il.Add(CilOpCodes.Stloc, observed);
        il.Add(CilOpCodes.Ldloc, observed); il.Add(CilOpCodes.Ldloc, expected); il.Add(CilOpCodes.Beq, done.CreateLabel());
        il.Add(CilOpCodes.Ldloc, observed); il.Add(CilOpCodes.Stloc, expected); il.Add(CilOpCodes.Br, loop.CreateLabel());
        il.Add(done);
        StoreToOperand(result, method, locals, writeLine);
    }

    internal static TypeAnalysisContext? NativeIntegerReferenceMemoryType(MemoryOperand memory)
    {
        if (memory is not { IsLocalStorage: false, Index: null, Scale: 0, Addend: 0, RequiredAlignment: 0,
                IsFloatingPoint: false, WidthBits: 8 or 16 or 32 or 64,
                Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } } }
            || referent.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Char"
                or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
            || NativeScalarValueLayout.Width(referent) == null) return null;
        var physical = NativeMemoryStorageType(memory);
        return physical?.FullName == referent.FullName ? null : physical;
    }

    private static TypeAnalysisContext? NativeMemoryStorageType(MemoryOperand memory)
    {
        if (memory.IsLocalStorage)
        {
            if (memory.Base is not LocalVariable { Type: { } localType } local
                || memory.Index != null || memory.Scale != 0)
                throw new DecompilerException("Cannot prove native scalar local storage");
            if (memory.WidthBits == 128 && memory.Addend == 0
                && local.Register.IsNativeValueStorage
                && Utils.TypeSizes.UnboxedSize(localType, localType.AppContext.Binary.PointerSizeBytes) == 16)
            {
                if (localType is GenericInstanceTypeAnalysisContext
                    || NativeStackValueArguments.HasNestedAutoOrGenericLayout(localType)
                    || NativeReferenceValueCopies.ContainsReferences(localType)
                    || NativeStackValueArguments.IsManagedWholeValueLayout(localType))
                    NativeAggregateFieldAnalysisContext.CreateWholeValue(localType).RequireManagedLayout();
                else
                    NativeAggregateFieldAnalysisContext.Create(localType).RequireManagedLayout();
                return localType;
            }
            if (NativeLocalStorageSize(local) <= 0)
                throw new DecompilerException("Cannot prove native scalar local storage");
            if (memory.WidthBits is not (8 or 16 or 32 or 64))
                throw new DecompilerException("Cannot prove native scalar local storage");
            if (memory.Addend < 0 || memory.Addend + memory.WidthBits / 8 > NativeLocalStorageSize(local))
                throw new DecompilerException("Native scalar local access exceeds its byte storage");
            var system = localType.AppContext.SystemTypes;
            return (memory.WidthBits, memory.IsFloatingPoint, memory.SignExtend) switch
            {
                (8, false, false) => system.SystemByteType, (8, false, true) => system.SystemSByteType,
                (16, false, false) => system.SystemUInt16Type, (16, false, true) => system.SystemInt16Type,
                (32, false, false) => system.SystemUInt32Type, (32, false, true) => system.SystemInt32Type,
                (64, false, _) => system.SystemInt64Type,
                (32, true, _) => system.SystemSingleType, (64, true, _) => system.SystemDoubleType,
                _ => throw new DecompilerException("Cannot interpret native scalar local bits"),
            };
        }
        var referent = memory.Base switch
        {
            LocalVariable { Type: PointerTypeAnalysisContext pointer } => pointer.ElementType,
            LocalVariable { Type: ByRefTypeAnalysisContext reference } => reference.ElementType,
            LocalVariable { Type: { FullName: "System.IntPtr" or "System.UIntPtr" } address } when memory.WidthBits != 0
                => address.AppContext.SystemTypes.SystemByteType,
            _ => null,
        };
        if (referent == null)
            return null;
        if (memory.WidthBits == 0)
            return referent.FullName == "System.Void" ? null : referent;
        var app = referent.AppContext;
        if (memory.WidthBits == app.Binary.PointerSizeBytes * 8
            && (referent is PointerTypeAnalysisContext || !referent.IsValueType && referent is not ByRefTypeAnalysisContext))
            return referent;
        if (memory.IsFloatingPoint)
            return memory.WidthBits switch { 32 => app.SystemTypes.SystemSingleType, 64 => app.SystemTypes.SystemDoubleType, _ => null };
        return memory.WidthBits switch
        {
            8 => app.AssembliesByName["mscorlib"].GetTypeByFullName(memory.SignExtend ? "System.SByte" : "System.Byte"),
            16 => app.AssembliesByName["mscorlib"].GetTypeByFullName(memory.SignExtend ? "System.Int16" : "System.UInt16"),
            32 => app.AssembliesByName["mscorlib"].GetTypeByFullName(memory.SignExtend ? "System.Int32" : "System.UInt32"),
            64 => app.SystemTypes.SystemInt64Type,
            _ => null,
        };
    }

    private static int NativeLocalStorageSize(LocalVariable local)
    {
        if (!local.Register.IsNativeValueStorage) return local.Register.LocalStorageSizeBytes;
        var type = local.Type ?? throw new DecompilerException("Untyped native value argument storage");
        NativeStackValueArguments.RequireLayout(type, true);
        return checked((int)Utils.TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes));
    }

    private static void LoadNativeMemoryAddress(MemoryOperand memory, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine, TypeAnalysisContext storageType)
    {
        var instructions = method.CilMethodBody!.Instructions;
        if (memory.IsLocalStorage)
        {
            if (memory.Base is not LocalVariable local || NativeLocalStorageSize(local) <= 0
                || memory.Index != null || memory.Scale != 0 || memory.Addend < 0
                || memory.Addend + memory.WidthBits / 8 > NativeLocalStorageSize(local))
                throw new DecompilerException("Cannot address a native scalar local byte range");
            LoadLocalAddress(local, method, locals);
            if (NativeReferenceValueCopies.ContainsReferences(local.Type!))
                throw new DecompilerException("Cannot address native reference value storage as untracked bytes");
            // This reference-free stack storage cannot move during a GC.
            // Byte-pointer arithmetic needs no modern Unsafe.AddByteOffset.
            instructions.Add(CilOpCodes.Conv_U);
        }
        else
        {
            LoadOperand(memory.Base!, method, locals, writeLine);
            if (NativeIntegerReferenceMemoryType(memory) != null
                && memory.Base is LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } referent } })
            {
                // Carry the physical type into source while retaining a
                // tracked managed reference through the reinterpretation.
                var input = new GenericParameterSignature(GenericParameterType.Method, 0);
                var output = new GenericParameterSignature(GenericParameterType.Method, 1);
                var reinterpret = method.DeclaringModule!.DefaultImporter.ImportType(typeof(System.Runtime.CompilerServices.Unsafe))
                    .CreateMemberReference("As", MethodSignature.CreateStatic(output.MakeByReferenceType(), 2, [input.MakeByReferenceType()]));
                instructions.Add(CilOpCodes.Call, reinterpret.MakeGenericInstanceMethod([referent.ToTypeSignature(), storageType.ToTypeSignature()]));
            }
        }
        if (memory.Index != null)
        {
            LoadOperand(memory.Index, method, locals, writeLine);
            instructions.Add(CilOpCodes.Conv_I);
            if (memory.Scale is not (0 or 1))
            {
                instructions.Add(CilOpCodes.Ldc_I4, memory.Scale);
                instructions.Add(CilOpCodes.Conv_I);
                instructions.Add(CilOpCodes.Mul);
            }
            instructions.Add(CilOpCodes.Add);
        }
        if (memory.Addend != 0)
        {
            instructions.Add(CilOpCodes.Ldc_I8, memory.Addend);
            instructions.Add(CilOpCodes.Conv_I);
            instructions.Add(CilOpCodes.Add);
        }
        if (memory.IsLocalStorage || memory.Base is LocalVariable { Type.FullName: "System.IntPtr" or "System.UIntPtr" }
            || memory.Base is LocalVariable { Type: PointerTypeAnalysisContext pointer } && pointer.ElementType.FullName != storageType.FullName)
        {
            // Carry the actual access type into C# decompilation. ILSpy can
            // otherwise infer a byte* dereference for ldind.i1 and lose its sign.
            var typedAddress = new CilLocalVariable(storageType.ToTypeSignature().MakePointerType());
            method.CilMethodBody!.LocalVariables.Add(typedAddress);
            instructions.Add(CilOpCodes.Conv_U);
            instructions.Add(CilOpCodes.Stloc, typedAddress);
            instructions.Add(CilOpCodes.Ldloc, typedAddress);
        }
    }

    private static TypeDefinition ScalarStackStorageType(ModuleDefinition module, int size)
    {
        return NativeScalarStackTypes.Get(module, size);
    }

    private static void LoadLocal(LocalVariable local, MethodDefinition method, Dictionary<LocalVariable, CilLocalVariable> locals)
    {
        if (local.Register.Name.Contains("_SCALAR_LANE_")) RequireAvailableScalar(local, method);
        var instructions = method.CilMethodBody!.Instructions;

        if (local.IsThis)
        {
            instructions.Add(CilOpCodes.Ldarg_0);
            return;
        }

        if (local.ParameterIndex is { } index)
        {
            instructions.Add(CilOpCodes.Ldarg, method.Parameters.GetBySignatureIndex(index + method.Parameters.MethodSignatureIndexBase));
            return;
        }

        // SSA version -1 is an incoming value. A native stack slot that is
        // not a formal parameter has no corresponding initialized CLR local.
        // In particular a zero-OR fence does not write or initialize its bytes.
        if (local.Register.Version == -1 && local.Register.Name.StartsWith("stack_"))
            throw new DecompilerException("Cannot recover an uninitialized native stack value");

        var parameter = method.Parameters.FirstOrDefault(p => p.Name == local.Name);

        if (parameter != null)
            instructions.Add(CilOpCodes.Ldarg, parameter);
        else
            instructions.Add(CilOpCodes.Ldloc, locals[local]);
    }

    private static void StoreToOperand(IOperand operand, MethodDefinition method,
        Dictionary<LocalVariable, CilLocalVariable> locals, IMethodDescriptor writeLine)
    {
        var instructions = method.CilMethodBody!.Instructions;

        switch (operand)
        {
            case LocalVariable local:
                if (local.ParameterIndex is { } storeIndex)
                {
                    instructions.Add(CilOpCodes.Starg, method.Parameters.GetBySignatureIndex(storeIndex + method.Parameters.MethodSignatureIndexBase));
                    break;
                }
                var storeParam = method.Parameters.FirstOrDefault(p => p.Name == local.Name);
                if (storeParam != null)
                    instructions.Add(CilOpCodes.Starg, storeParam);
                else
                    instructions.Add(CilOpCodes.Stloc, locals[local]);
                break;

            case FieldReference field:
                if (field.Field is NativeScalarFieldAccessAnalysisContext scalar)
                {
                    if (scalar.IsManagedReferenceLeaf)
                    {
                        var refVal = new CilLocalVariable(scalar.FieldType.ToTypeSignature()); method.CilMethodBody!.LocalVariables.Add(refVal);
                        instructions.Add(CilOpCodes.Stloc, refVal);
                        LoadManagedReferenceLeafAddress(field, method, locals);
                        instructions.Add(CilOpCodes.Ldloc, refVal);
                        instructions.Add(CilOpCodes.Stind_Ref);
                        break;
                    }
                    var value = new CilLocalVariable(scalar.FieldType.ToTypeSignature()); method.CilMethodBody!.LocalVariables.Add(value);
                    if (scalar.FieldType.FullName is not ("System.Single" or "System.Double"))
                        instructions.Add(scalar.WidthBytes switch { 1 => CilOpCodes.Conv_U1, 2 => CilOpCodes.Conv_U2, 4 => CilOpCodes.Conv_I4, _ => CilOpCodes.Conv_I8 });
                    instructions.Add(CilOpCodes.Stloc, value);
                    if (scalar.ByteOffset == 0 && scalar.FieldPath.Count != 0
                        && NativePropertyFieldReads.IsPrivateOutsideOwner(scalar.FieldPath[^1], method)
                        && NativePropertyFieldReads.ScalarHelper(scalar.FieldPath[^1], scalar.FieldType, scalar.WidthBytes, true) is { } helper)
                    {
                        LoadPrivateScalarOwnerAddress(field, method, locals);
                        instructions.Add(CilOpCodes.Ldloca, value);
                        instructions.Add(scalar.WidthBytes switch { 1 => CilOpCodes.Ldind_U1, 2 => CilOpCodes.Ldind_U2,
                            4 => CilOpCodes.Ldind_U4, _ => CilOpCodes.Ldind_I8 });
                        instructions.Add(CilOpCodes.Call, helper);
                        break;
                    }
                    var pinned = LoadScalarFieldAddress(field, method, locals, pinPointer: true); instructions.Add(CilOpCodes.Ldloc, value);
                    instructions.Add(scalar.FieldType.FullName switch
                    {
                        "System.Single" => CilOpCodes.Stind_R4, "System.Double" => CilOpCodes.Stind_R8,
                        _ => scalar.WidthBytes switch { 1 => CilOpCodes.Stind_I1, 2 => CilOpCodes.Stind_I2, 4 => CilOpCodes.Stind_I4, _ => CilOpCodes.Stind_I8 },
                    });
                    ReleaseScalarFieldPin(pinned, method);
                    break;
                }
                if (field.Field is NativeAggregateFieldAnalysisContext aggregate)
                {
                    var value = new CilLocalVariable(aggregate.ValueType.ToTypeSignature()); method.CilMethodBody!.LocalVariables.Add(value);
                    instructions.Add(CilOpCodes.Stloc, value); LoadAggregateAddress(field, method, locals); instructions.Add(CilOpCodes.Ldloc, value);
                    instructions.Add(CilOpCodes.Stobj, aggregate.ValueType.ToTypeSignature().ToTypeDefOrRef());
                    break;
                }
                if (field.Field is NativeFieldSpanAnalysisContext)
                {
                    var word = new CilLocalVariable(method.DeclaringModule!.CorLibTypeFactory.Int64);
                    method.CilMethodBody!.LocalVariables.Add(word);
                    instructions.Add(CilOpCodes.Stloc, word);
                    LoadFieldSpanAddress(field, method, locals);
                    instructions.Add(CilOpCodes.Ldloc, word);
                    instructions.Add(CilOpCodes.Stind_I8);
                    break;
                }
                var fieldDescriptor = field.Field.ToFieldDescriptor();
                // The descriptor retains the definition's generic variables.
                // Locals and stobj need this field's instantiated value type.
                var fieldStorageType = field.Field.FieldType.ToTypeSignature();

                if (NativePropertyFieldReads.IsPrivateOutsideOwner(field, method))
                {
                    if (NativePropertyFieldReads.StorageHelper(field.Field, true) == null
                        && FrameworkFieldMethod(field, method, true) is { } reflected)
                    {
                        var storedType = field.Field.FieldType.ToTypeSignature();
                        var stored = new CilLocalVariable(storedType); method.CilMethodBody!.LocalVariables.Add(stored);
                        instructions.Add(CilOpCodes.Stloc, stored);
                        LoadFrameworkFieldIdentity(field, method, locals); instructions.Add(CilOpCodes.Ldloc, stored);
                        if (field.Field.FieldType.IsValueType) instructions.Add(CilOpCodes.Box, storedType.ToTypeDefOrRef());
                        instructions.Add(CilOpCodes.Call, reflected);
                        break;
                    }
                    var value = new CilLocalVariable(fieldStorageType);
                    method.CilMethodBody!.LocalVariables.Add(value);
                    instructions.Add(CilOpCodes.Stloc, value);
                    LoadPrivateFieldStorage(field, method, locals, true);
                    instructions.Add(CilOpCodes.Ldloc, value);
                    instructions.Add(CilOpCodes.Stobj, fieldStorageType.ToTypeDefOrRef());
                    break;
                }

                if (field.Field.IsStatic)
                {
                    instructions.Add(CilOpCodes.Stsfld, fieldDescriptor);
                    break;
                }

                // stfld wants the object underneath the value, but the value is already on the stack, so
                // park it in a temporary while we load the object.
                var scratch = new CilLocalVariable(fieldStorageType);
                method.CilMethodBody!.LocalVariables.Add(scratch);

                instructions.Add(CilOpCodes.Stloc, scratch);
                LoadFieldOwner(field.Local, method, locals);
                instructions.Add(CilOpCodes.Ldloc, scratch);
                instructions.Add(CilOpCodes.Stfld, fieldDescriptor);
                break;

            case ArrayAccess arrayAccess:
                // stelem needs array and index before the value, so the same trick as stfld
                var elementType = ((SzArrayTypeAnalysisContext)arrayAccess.Array.Type!).ElementType;
                var elementScratch = new CilLocalVariable(elementType.ToTypeSignature());
                method.CilMethodBody!.LocalVariables.Add(elementScratch);

                instructions.Add(CilOpCodes.Stloc, elementScratch);
                LoadLocal(arrayAccess.Array, method, locals);
                LoadOperand(arrayAccess.Index, method, locals, writeLine);
                instructions.Add(CilOpCodes.Ldloc, elementScratch);
                instructions.Add(CilOpCodes.Stelem, elementType.ToTypeSignature().ToTypeDefOrRef());
                break;

            case MemoryOperand memory:
                if (NativeMemoryStorageType(memory) is { } memoryType)
                {
                    var scratchValue = new CilLocalVariable(memoryType.ToTypeSignature());
                    method.CilMethodBody!.LocalVariables.Add(scratchValue);
                    if (memoryType.FullName is "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Char" or "System.Boolean")
                        instructions.Add(CilOpCodes.Conv_I4);
                    else if (memoryType.FullName is "System.Int64" or "System.UInt64")
                        instructions.Add(CilOpCodes.Conv_I8);
                    else if (memoryType is PointerTypeAnalysisContext)
                        instructions.Add(CilOpCodes.Conv_U);
                    instructions.Add(CilOpCodes.Stloc, scratchValue);
                    LoadNativeMemoryAddress(memory, method, locals, writeLine, memoryType);
                    instructions.Add(CilOpCodes.Ldloc, scratchValue);
                    instructions.Add(memoryType.IsValueType || memoryType is PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext
                        ? new CilInstruction(CilOpCodes.Stobj, memoryType.ToTypeSignature().ToTypeDefOrRef())
                        : new CilInstruction(CilOpCodes.Stind_Ref));
                    break;
                }
                instructions.Add(CilOpCodes.Ldstr, Diagnostic("Unmanaged memory store: " + memory, method));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Pop);
                break;

            default:
                instructions.Add(CilOpCodes.Ldstr, Diagnostic($"Store into unknown operand: {operand}", method));
                instructions.Add(CilOpCodes.Call, writeLine);
                instructions.Add(CilOpCodes.Pop);
                break;
        }
    }
}
