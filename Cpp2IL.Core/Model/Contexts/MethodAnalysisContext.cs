using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.Metadata;
using StableNameDotNet.Providers;

namespace Cpp2IL.Core.Model.Contexts;

/// <summary>
/// Represents one method within the application. Can be analyzed to attempt to reconstruct the function body.
/// </summary>
public class MethodAnalysisContext : HasGenericParameters, IMethodInfoProvider, ISIL.IOperand
{
    /// <summary>
    /// The underlying metadata for the method.
    ///
    /// Nullable iff this is a subclass.
    /// </summary>
    public readonly Il2CppMethodDefinition? Definition;

    /// <summary>
    /// The analysis context for the declaring type of this method.
    /// </summary>
    public readonly TypeAnalysisContext? DeclaringType;

    /// <summary>
    /// The address of this method as defined in the underlying metadata.
    /// </summary>
    public virtual ulong UnderlyingPointer => Definition?.MethodPointer ?? throw new("Subclasses of MethodAnalysisContext should override UnderlyingPointer");

    public ulong Rva => UnderlyingPointer == 0 ? 0 : AppContext.Binary.GetRva(UnderlyingPointer);

    /// <summary>
    /// The raw method body as machine code in the active instruction set.
    /// </summary>
    public BinarySlice RawBytes = BinarySlice.Empty;

    /// <summary>
    /// The first-stage-analyzed Instruction-Set-Independent Language Instructions.
    /// </summary>
    public List<Instruction>? ConvertedIsil;

    /// <summary>
    /// All ISIL local variables.
    /// </summary>
    public List<LocalVariable> Locals = [];

    /// <summary>
    /// Operands used as parameters.
    /// </summary>
    public List<ISIL.IOperand> ParameterOperands = [];

    /// <summary>
    /// The control flow graph for this method, if one is built.
    /// </summary>
    public ISILControlFlowGraph? ControlFlowGraph;

    /// <summary>
    /// Dominance info for the control flow graph.
    /// </summary>
    public DominatorInfo? DominatorInfo;

    public List<string> AnalysisWarnings = [];

    public static int MaxMethodSizeBytes = 30000; // 30KB

    public List<ParameterAnalysisContext> Parameters = [];

    public List<LocalVariable> ParameterLocals = [];

    /// <summary>
    /// Does this method return void?
    /// </summary>
    public bool IsVoid => ReturnType == AppContext.SystemTypes.SystemVoidType;

    public bool IsStatic => (Attributes & MethodAttributes.Static) != 0;

    public bool IsVirtual => (Attributes & MethodAttributes.Virtual) != 0;

    public bool IsAbstract => (Attributes & MethodAttributes.Abstract) != 0;

    public bool IsNewSlot => (Attributes & MethodAttributes.NewSlot) != 0;

    public bool IsFinal => (Attributes & MethodAttributes.Final) != 0;

    protected override int CustomAttributeIndex => Definition?.customAttributeIndex ?? throw new("Subclasses of MethodAnalysisContext should override CustomAttributeIndex if they have custom attributes");

    public override AssemblyAnalysisContext CustomAttributeAssembly => DeclaringType?.DeclaringAssembly ?? throw new("Subclasses of MethodAnalysisContext should override CustomAttributeAssembly if they have custom attributes");

    public override string DefaultName => Definition?.Name ?? throw new("Subclasses of MethodAnalysisContext should override DefaultName");

    public string FullName => DeclaringType == null ? Name : $"{DeclaringType.FullName}::{Name}";

    public string FullNameWithSignature => $"{ReturnType.FullName} {FullName}({string.Join(", ", Parameters.Select(p => p.HumanReadableSignature))})";

    public virtual MethodAttributes DefaultAttributes => Definition?.Attributes ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultAttributes)}");

    public virtual MethodAttributes? OverrideAttributes { get; set; }

    public MethodAttributes Attributes
    {
        get => OverrideAttributes ?? DefaultAttributes;
        set => OverrideAttributes = value;
    }

    public virtual MethodImplAttributes DefaultImplAttributes => Definition?.MethodImplAttributes ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultImplAttributes)}");

    public virtual MethodImplAttributes? OverrideImplAttributes { get; set; }

    public MethodImplAttributes ImplAttributes
    {
        get => OverrideImplAttributes ?? DefaultImplAttributes;
        set => OverrideImplAttributes = value;
    }

    public MethodAttributes Visibility
    {
        get
        {
            return Attributes & MethodAttributes.MemberAccessMask;
        }
        set
        {
            Attributes = (Attributes & ~MethodAttributes.MemberAccessMask) | (value & MethodAttributes.MemberAccessMask);
        }
    }

    private List<GenericParameterTypeAnalysisContext>? _genericParameters;
    public override List<GenericParameterTypeAnalysisContext> GenericParameters
    {
        get
        {
            // Lazy load the generic parameters
            _genericParameters ??= Definition?.GenericContainer?.GenericParameters.Select(p => new GenericParameterTypeAnalysisContext(p, this)).ToList() ?? [];
            return _genericParameters;
        }
    }

    private ushort Slot => Definition?.slot ?? ushort.MaxValue;

    public virtual TypeAnalysisContext DefaultReturnType => AppContext.ResolveIl2CppType(Definition?.RawReturnType) ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultReturnType)}");

    public TypeAnalysisContext? OverrideReturnType { get; set; }

    //TODO Support custom attributes on return types (v31 feature)
    public TypeAnalysisContext ReturnType
    {
        get => OverrideReturnType ?? DefaultReturnType;
        set => OverrideReturnType = value;
    }

    public MethodAnalysisContext? BaseMethod
    {
        get
        {
            if (Definition == null)
                return null;

            var vtable = DeclaringType?.Definition?.VTable;
            if (vtable == null)
                return null;

            for (var i = 0; i < vtable.Length; ++i)
            {
                var vtableEntry = vtable[i];
                if (vtableEntry is null or { Type: not MetadataUsageType.MethodDef } || vtableEntry.AsMethod() != Definition)
                    continue;

                if (IsInterfaceSlot(this, i))
                {
                    continue;
                }

                var baseType = DeclaringType?.DefaultBaseType;
                while (baseType is not null)
                {
                    if (TryGetMethodForSlot(baseType, i, out var method))
                    {
                        return method;
                    }
                    baseType = baseType.DefaultBaseType;
                }
            }
            return null;
        }
    }

    private List<MethodAnalysisContext>? _overrides;

    /// <summary>
    /// The set of interface methods which this method explicitly overrides.
    /// </summary>
    public List<MethodAnalysisContext> Overrides
    {
        get
        {
            // Lazy load the overrides
            return _overrides ??= GetOverrides().ToList();
        }
    }

    private IEnumerable<MethodAnalysisContext> GetOverrides()
    {
        if (Definition == null)
            return [];

        var declaringTypeDefinition = DeclaringType?.Definition;
        if (declaringTypeDefinition == null)
            return [];

        var vtable = declaringTypeDefinition.VTable;
        if (vtable == null)
            return [];

        return GetOverriddenMethods(declaringTypeDefinition, vtable);

        IEnumerable<MethodAnalysisContext> GetOverriddenMethods(Il2CppTypeDefinition declaringTypeDefinition, MetadataUsage?[] vtable)
        {
            for (var i = 0; i < vtable.Length; ++i)
            {
                var vtableEntry = vtable[i];
                if (vtableEntry is null or { Type: not MetadataUsageType.MethodDef })
                    continue;

                if (vtableEntry.AsMethod() != Definition)
                    continue;

                // Interface inheritance
                foreach (var interfaceOffset in declaringTypeDefinition.InterfaceOffsets)
                {
                    if (i >= interfaceOffset.offset)
                    {
                        var interfaceTypeContext = AppContext.ResolveIl2CppType(interfaceOffset.Type);
                        var slot = i - interfaceOffset.offset;
                        if (TryGetMethodForSlot(interfaceTypeContext, slot, out var method) && !IsInterfaceSlot(method, slot))
                        {
                            yield return method;
                        }
                    }
                }
            }
        }
    }

    private static bool IsInterfaceSlot(MethodAnalysisContext method, int slot)
    {
        var declaringTypeDefinition = method.DeclaringType?.Definition;
        if (declaringTypeDefinition == null)
            return false;

        foreach (var interfaceOffset in declaringTypeDefinition.InterfaceOffsets)
        {
            if (slot >= interfaceOffset.offset)
            {
                var interfaceTypeContext = method.AppContext.ResolveIl2CppType(interfaceOffset.Type);
                if (HasMethodForSlot(interfaceTypeContext, slot - interfaceOffset.offset))
                {
                    return true;
                }
            }
        }
        return false;
    }

    private static bool HasMethodForSlot(TypeAnalysisContext declaringType, int slot)
    {
        if (declaringType is GenericInstanceTypeAnalysisContext genericInstanceType)
        {
            return genericInstanceType.GenericType.Methods.Any(m => m.Slot == slot);
        }
        else
        {
            return declaringType.Methods.Any(m => m.Slot == slot);
        }
    }

    private static bool TryGetMethodForSlot(TypeAnalysisContext declaringType, int slot, [NotNullWhen(true)] out MethodAnalysisContext? method)
    {
        if (declaringType is GenericInstanceTypeAnalysisContext genericInstanceType)
        {
            var genericMethod = genericInstanceType.GenericType.Methods.FirstOrDefault(m => m.Slot == slot);
            if (genericMethod is not null)
            {
                method = new ConcreteGenericMethodAnalysisContext(genericMethod, genericInstanceType.GenericArguments, []);
                return true;
            }
        }
        else
        {
            var baseMethod = declaringType.Methods.FirstOrDefault(m => m.Slot == slot);
            if (baseMethod is not null)
            {
                method = baseMethod;
                return true;
            }
        }

        method = null;
        return false;
    }

    public MethodAnalysisContext(Il2CppMethodDefinition? definition, TypeAnalysisContext parent) : base(definition?.token ?? 0, parent.AppContext)
    {
        DeclaringType = parent;
        Definition = definition;

        if (Definition != null)
        {
            InitCustomAttributeData();

            for (var i = 0; i < Definition.InternalParameterData!.Length; i++)
            {
                var parameterDefinition = Definition.InternalParameterData![i];
                Parameters.Add(new(parameterDefinition, i, this));
            }
        }
    }

    public void EnsureRawBytes()
    {
        //Some abstract methods (on interfaces, no less) apparently have a body? Unity doesn't support default interface methods so idk what's going on here.
        //E.g. UnityEngine.Purchasing.AppleCore.dll: UnityEngine.Purchasing.INativeAppleStore::SetUnityPurchasingCallback on among us (itch.io build)
        if (UnderlyingPointer != 0 && !DefaultAttributes.HasFlag(MethodAttributes.Abstract))
        {
            RawBytes = AppContext.InstructionSet.GetRawBytesForMethod(this, this is AttributeGeneratorMethodAnalysisContext);

            if (RawBytes.Length == 0)
            {
                Logger.VerboseNewline("\t\t\tUnexpectedly got 0-byte method body for " + this + $". Pointer was 0x{UnderlyingPointer:X}", "MAC");
            }
        }
    }

    protected MethodAnalysisContext(ApplicationAnalysisContext context) : base(0, context)
    { }

    protected MethodAnalysisContext(MethodAnalysisContext source) : base(source.Token, source.AppContext)
    {
        DeclaringType = source.DeclaringType;
        Definition = source.Definition;
        Parameters = source.Parameters;
        _genericParameters = source.GenericParameters;
        OverrideAttributes = source.OverrideAttributes;
        OverrideImplAttributes = source.OverrideImplAttributes;
        OverrideReturnType = source.OverrideReturnType;
        OverrideName = source.OverrideName;
    }

    [MemberNotNull(nameof(ConvertedIsil))]
    public void Analyze() => Analyze(allowLargeMethods: false);

    [MemberNotNull(nameof(ConvertedIsil))]
    public void Analyze(bool allowLargeMethods)
    {
        if (!allowLargeMethods && MaxMethodSizeBytes != -1 && RawBytes.Length > MaxMethodSizeBytes)
        {
            Logger.WarnNewline($"Method {FullName} is too big ({RawBytes.Length} bytes), skipping analysis.");
            PutExtraData("AnalysisSkippedForSize", "SizeLimit");
            ConvertedIsil = [];
            return;
        }

        if (allowLargeMethods && GetExtraData<string>("AnalysisSkippedForSize") == "SizeLimit")
        {
            ConvertedIsil = null;
            RemoveExtraData("AnalysisSkippedForSize");
        }

        if (ConvertedIsil != null)
            return;

        if (UnderlyingPointer == 0)
        {
            ConvertedIsil = [];
            return;
        }

        ConvertedIsil = AppContext.InstructionSet.GetIsilFromMethod(this);
        ParameterOperands = AppContext.InstructionSet.GetParameterOperandsFromMethod(this);

        if (ConvertedIsil.Count == 0)
            return;

        ControlFlowGraph = new ISILControlFlowGraph(ConvertedIsil);

        // A complete native accessor proof already supplies the managed body.
        // Bulk value getters need that proof before scalar field resolution.
        if (GetExtraData<AsmResolver.DotNet.MethodDefinition>("AsmResolverMethod") is { } accessor
            && (NativeArraySpanGetterRecovery.TryFill(this, accessor) || NativePropertyFieldReads.TryFill(this, accessor))) return;

        // Indirect jumps/calls should probably be resolved here before stack analysis

        StackAnalyzer.Analyze(this);
        DominatorInfo = new DominatorInfo(ControlFlowGraph);

        SsaForm.Build(this);
        LocalVariables.CreateAll(this);
        NativeReferenceValueCopies.Run(this);
        IntegerSliceRecovery.Run(ControlFlowGraph);

        FlagConditionRecovery.Run(this);
        DeadCodeEliminator.Run(this);

        MetadataResolver.ResolveAll(this);
        CallResultRecovery.Run(this);
        IntegerCallArgumentRecovery.Run(this);

        KeyFunctionRecovery.Run(this);
        DeadCodeEliminator.Run(this);

        // Delete proven inlined GC write barriers, preserving application values.
        WriteBarrierRecovery.Run(this);
        InjectedCheckRemover.Run(this);
        InterfaceDispatchRecovery.Run(this);

        LocalVariables.ResolveTypesAndFields(this);
        ClassInitializationGuardRecovery.Run(this);
        StaticStorageReadRecovery.Run(this);
        MetadataResolver.RemoveUnusedVirtualDispatchLookups(this);

        DelegateInvokeRecovery.Run(this);
        BooleanFlagSimplifier.Run(this);
        DeadCodeEliminator.Run(this);
        NativeReferenceValueCopies.Run(this);

        SsaSimplifier.Run(this);
        if (MetadataResolver.ResolveFieldOffsets(this))
            LocalVariables.ResolveTypesAndFields(this);

        for (var i = 0; i < 8 && (ConstantFolder.Run(this) | ConstantBranchFolder.Run(ControlFlowGraph!)); i++)
            SsaSimplifier.Run(this);

        if (RuntimeMetadataInitializationRecovery.Run(this, latePass: false))
        {
            SsaSimplifier.Run(this);
            DeadCodeEliminator.Run(this);
            NativeReferenceValueCopies.Run(this);
            LocalVariables.ResolveTypesAndFields(this);
            SsaSimplifier.Run(this);
        }

        KeyFunctionRecovery.Run(this);
        // Slice 8/16-bit partial-write flag sequences before hierarchy/cast recovery
        // so dead upper-bit dependencies don't pin Il2CppClass* loads or block CFG matching.
        if (IntegerSliceRecovery.Run(this))
        {
            SsaSimplifier.Run(this);
            DeadCodeEliminator.Run(this);
        }
        for (var castPass = 0; castPass < 4; castPass++)
        {
            var castRecovered = HierarchyIsInstRecovery.Run(this);
            castRecovered |= SealedIsInstRecovery.Run(this);
            castRecovered |= InlinedIsInstRecovery.Run(this);
            castRecovered |= CastClassRecovery.Run(this);
            castRecovered |= UnboxRecovery.Run(this);
            if (!castRecovered) break;
            LocalVariables.ResolveTypesAndFields(this);
            SsaSimplifier.Run(this);
        }

        // Later resolution/copy propagation can prove more guards. Keep the full
        // live-value check while SSA still describes every incoming edge.
        WriteBarrierRecovery.Run(this);
        ClassInitializationGuardRecovery.Run(this);
        StaticStorageReadRecovery.Run(this);
        if (InterfaceDispatchRecovery.Run(this))
        {
            LocalVariables.ResolveTypesAndFields(this);
            SsaSimplifier.Run(this);
            var postIfCast = HierarchyIsInstRecovery.Run(this);
            postIfCast |= SealedIsInstRecovery.Run(this);
            postIfCast |= InlinedIsInstRecovery.Run(this);
            postIfCast |= CastClassRecovery.Run(this);
            postIfCast |= UnboxRecovery.Run(this);
            if (postIfCast)
            {
                LocalVariables.ResolveTypesAndFields(this);
                SsaSimplifier.Run(this);
            }
        }

        // Ensure newly recovered Newobj allocations carry their exact type BEFORE ResolveAmbiguousCalls
        // so COMDAT-folded exception constructors (e.g. ArgumentException/InvalidOperationException) disambiguate.
        if (ObjectAllocationRecovery.ResolveKnownTypes(this))
            LocalVariables.ResolveTypesAndFields(this);

        // Copy propagation can expose the exact captured stack MethodInfo or outlined helper return types.
        // Run a bounded fixpoint loop so recovering an outlined helper (e.g. get_Parser / ToList) or
        // generic call (e.g. TryGetValue) immediately unlocks downstream generic/virtual calls.
        for (var latePass = 0; latePass < 4; latePass++)
        {
            var lateResolved = NativeMethodInfoDispatchRecovery.Run(this);
            lateResolved |= NativeGenericMethodCallRecovery.Run(this);
            lateResolved |= NativeOrdinarySharedCallRecovery.Run(this);
            lateResolved |= NativeInterfaceCallRecovery.Run(this);
            lateResolved |= MetadataResolver.ResolveAmbiguousCalls(this);
            lateResolved |= NativeDelegateConstructorRecovery.Run(this);
            lateResolved |= VirtualDelegateRecovery.Run(this);
            lateResolved |= NativeOutlinedHelperRecovery.Run(this);
            if (!lateResolved) break;
            LocalVariables.ResolveTypesAndFields(this);
            SsaSimplifier.Run(this);
            var lateCastRecovered = HierarchyIsInstRecovery.Run(this);
            lateCastRecovered |= SealedIsInstRecovery.Run(this);
            lateCastRecovered |= InlinedIsInstRecovery.Run(this);
            lateCastRecovered |= CastClassRecovery.Run(this);
            lateCastRecovered |= UnboxRecovery.Run(this);
            if (lateCastRecovered)
            {
                LocalVariables.ResolveTypesAndFields(this);
                SsaSimplifier.Run(this);
            }
            DelegateInvokeRecovery.Run(this);
            NativeInterfaceCallRecovery.Run(this);
            WriteBarrierRecovery.Run(this);
            ClassInitializationGuardRecovery.Run(this);
            StaticStorageReadRecovery.Run(this);
        }
        CallResultRecovery.Run(this);
        IntegerCallArgumentRecovery.Run(this);
        ObjectAllocationRecovery.ResolveKnownTypes(this);
        ThrowHelperRecovery.RecoverLateMessageFactories(this);
        ThrowHelperRecovery.RecoverLateStackResetRaisers(this);
        NativeListClearRecovery.Run(this);
        NativeListEnumeratorRecovery.Run(this);
        if (NativeEmptyStringInitializationRecovery.Run(this))
            // A late slot read now names managed String storage. Resolve its
            // native length and character addresses before lowering SSA.
            LocalVariables.ResolveTypesAndFields(this);
        ExactTypeIdentityRecovery.Run(this);
        IntegerSliceRecovery.Run(this);
        IntegerStorageRecovery.Run(this);
        WriteBarrierRecovery.Run(this);
        KeyFunctionRecovery.RecoverClassInitializers(this);
        ClassInitializationGuardRecovery.Run(this);
        StaticStorageReadRecovery.Run(this);
        DeadCodeEliminator.Run(this);
        // Late recovery can expose uniform Phi inputs before SSA is lowered.
        SsaSimplifier.Run(this);
        SsaForm.Remove(this);

        CopyCoalescer.Run(this);
        Simplifier.Simplify(this);
        FloatLiteralRecovery.Run(this);
        ArrayRecovery.Run(this);
        LocalVariables.TypeAddressedLocals(this);
        ConstantBranchFolder.Run(this);
        EqualityBranchInverter.Run(this);
        // Types and dead native return slots are now known. Preserve the exact
        // exception constructor of proven null-check wrappers before trimming.
        NativeNullCheckRecovery.Run(this);
        ThrowHelperRecovery.RecoverLateStackResetRaisers(this);

        // Copy coalescing can finally expose a private generic enumerator and
        // its complete current snapshot. Revisit the exact storage proof before
        // resolving calls that consume those newly typed reference values.
        for (var currentPass = 0; currentPass < 4; currentPass++)
        {
            if (!NativeGenericCurrentReads.Run(this)) break;
            NativeMethodInfoDispatchRecovery.Run(this);
        }

        // Every call that was going to resolve now has. Any argument registers it ended up
        // not using are just keeping their definitions alive, so drop them.
        CallArgumentTrimmer.Run(this);
        DeadCodeEliminator.Run(this);
        // Proven managed calls no longer retain guessed ABI inputs. An unused
        // return slot and exact edge-selected MethodInfo can now be exposed.
        if (NativeMethodInfoBranchRecovery.Run(this))
        {
            for (var branchPass = 0; branchPass < 4; branchPass++)
            {
                var branchRecovered = NativeGenericCurrentReads.Run(this);
                branchRecovered |= NativeMethodInfoDispatchRecovery.Run(this);
                if (!branchRecovered) break;
            }
            CallArgumentTrimmer.Run(this);
            DeadCodeEliminator.Run(this);
        }
        NativeKeyEnumeratorRecovery.Run(this);
        NativeReferenceResizeCloneRecovery.Run(this);
        NativeReferenceValueCopies.Run(this);
        NativeNullCheckRecovery.Run(this);
        ThrowHelperRecovery.RecoverLateStackResetRaisers(this);
        DynamicArrayTypeTestRecovery.Run(this);
        NativeArrayHelperRecovery.Run(this);
        KeyFunctionRecovery.RecoverClassInitializers(this);
        // Late call/result simplification can make an initializer's target
        // exact. Revisit its guard and static storage before emitting pointers.
        ClassInitializationGuardRecovery.Run(this);
        StaticStorageReadRecovery.Run(this);
        ExactTypeIdentityRecovery.Run(this);
        DeadCodeEliminator.Run(this);
        if (RuntimeMetadataInitializationRecovery.Run(this, latePass: true))
            DeadCodeEliminator.Run(this);
        MetadataResolver.RemoveUnusedVirtualDispatchLookups(this);
        DeadCodeEliminator.RunPostSsa(this);
        if (NativeUnobservedWideStorage.Run(this))
            DeadCodeEliminator.RunPostSsa(this);
        NativeStackReturnBuffers.RemoveUnobservedReads(this);

        NativeArrayDataRecovery.Run(this);
        NativeRegisteredExceptionRecovery.Run(this);

        LocalVariables.ResolveLateCallResultTypes(this);
        LocalVariables.RemoveUnused(this);
    }

    public void AddWarning(string warning) => AnalysisWarnings.Add(warning);

    public void ReleaseAnalysisData()
    {
        ConvertedIsil = null;
        ControlFlowGraph = null;
        DominatorInfo = null;
        // These lists belong to the released analysis as well. Keeping them
        // roots every recovered local until the entire application is dropped.
        // Replace the lists so their backing arrays are released too.
        Locals = [];
        ParameterLocals = [];
        ParameterOperands = [];
        RemoveExtraData(NativeScalarStackStorage.SizesKey);
        RemoveExtraData(NativeStackWideSpills.SizesKey);
        RemoveExtraData(StackAnalyzer.StackSlotAccessesKey);
        RemoveExtraData(NativeAddressedValueArguments.CopiesKey);
        RemoveExtraData(NativeAddressedValueArguments.CallFramesKey);
        RemoveExtraData(NativeStackReturnBuffers.TypesKey);
        RemoveExtraData(NativeStackValueArguments.TypesKey);
        RemoveExtraData(NativeRegisteredExceptionRecovery.PlansKey);
    }

    public ConcreteGenericMethodAnalysisContext MakeGenericInstanceMethod(params IEnumerable<TypeAnalysisContext> methodGenericParameters)
    {
        if (this is ConcreteGenericMethodAnalysisContext methodOnGenericInstanceType)
        {
            return new ConcreteGenericMethodAnalysisContext(methodOnGenericInstanceType.BaseMethodContext, methodOnGenericInstanceType.TypeGenericParameters, methodGenericParameters);
        }
        else
        {
            return new ConcreteGenericMethodAnalysisContext(this, [], methodGenericParameters);
        }
    }

    public ConcreteGenericMethodAnalysisContext MakeConcreteGenericMethod(IEnumerable<TypeAnalysisContext> typeGenericParameters, IEnumerable<TypeAnalysisContext> methodGenericParameters)
    {
        if (this is ConcreteGenericMethodAnalysisContext)
        {
            throw new InvalidOperationException($"Attempted to make a {nameof(ConcreteGenericMethodAnalysisContext)} concrete: {this}");
        }
        else
        {
            return new ConcreteGenericMethodAnalysisContext(this, typeGenericParameters, methodGenericParameters);
        }
    }

    public override string ToString() => $"Method: {FullName}";

    #region StableNameDot implementation

    ITypeInfoProvider IMethodInfoProvider.ReturnType =>
        Definition!.RawReturnType!.ThisOrElementIsGenericParam()
            ? new GenericParameterTypeInfoProviderWrapper(Definition.RawReturnType!.GetGenericParamName())
            : TypeAnalysisContext.GetSndnProviderForType(AppContext, Definition!.RawReturnType);

    IEnumerable<IParameterInfoProvider> IMethodInfoProvider.ParameterInfoProviders => Parameters;

    string IMethodInfoProvider.MethodName => Name;

    MethodAttributes IMethodInfoProvider.MethodAttributes => Attributes;

    MethodSemantics IMethodInfoProvider.MethodSemantics
    {
        get
        {
            if (DeclaringType != null)
            {
                //This one is a bit trickier, as il2cpp doesn't use semantics.
                foreach (var prop in DeclaringType.Properties)
                {
                    if (prop.Getter == this)
                        return MethodSemantics.Getter;
                    if (prop.Setter == this)
                        return MethodSemantics.Setter;
                }

                foreach (var evt in DeclaringType.Events)
                {
                    if (evt.Adder == this)
                        return MethodSemantics.AddOn;
                    if (evt.Remover == this)
                        return MethodSemantics.RemoveOn;
                    if (evt.Invoker == this)
                        return MethodSemantics.Fire;
                }
            }

            return 0;
        }
    }

    #endregion
}
