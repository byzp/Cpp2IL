using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Extensions;
using FieldReference = Cpp2IL.Core.ISIL.FieldReference;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// An inlined property read can expose an inaccessible backing field in another
// type. Use the original accessor only after proving its entire native body
// is exactly that field read, with no calls, branches or other effects.
internal static class NativePropertyFieldReads
{
    internal static bool IsPrivateOutsideOwner(FieldAnalysisContext field, MethodDefinition caller)
    {
        while (field is ConcreteGenericFieldAnalysisContext concrete)
            field = concrete.BaseFieldContext;
        var emitted = field.GetExtraData<FieldDefinition>("AsmResolverField");
        if (emitted == null || emitted.IsPublic) return false;
        if ((emitted.IsAssembly || emitted.IsFamilyOrAssembly)
            && emitted.DeclaringModule?.Assembly == caller.DeclaringModule?.Assembly) return false;
        var owner = emitted.DeclaringType;
        for (var current = caller.DeclaringType; current != null; current = current.DeclaringType)
            if (ReferenceEquals(current, owner)) return false;
        return true;
    }

    internal static bool IsPrivateOutsideOwner(FieldReference reference, MethodDefinition caller)
    {
        if (!IsPrivateOutsideOwner(reference.Field, caller)) return false;
        var emitted = reference.Field.GetFieldDefinition();
        if (!(emitted.IsFamily || emitted.IsFamilyOrAssembly || emitted.IsFamilyAndAssembly
                && emitted.DeclaringModule?.Assembly == caller.DeclaringModule?.Assembly)
            || reference.Field.IsStatic) return true;
        // C# permits protected instance storage through this caller type or
        // a type derived from it. A base-typed or sibling receiver is illegal.
        var throughCaller = false;
        for (var receiver = reference.Local.Type; receiver != null; receiver = receiver.BaseType)
        {
            if (ReferenceEquals(receiver, reference.Field.DeclaringType)) return !throughCaller;
            // Qualifying a hidden protected field through its base type is
            // illegal for an arbitrary receiver in C#. Keep that case explicit.
            if (receiver.Fields.Any(field => field.Name == reference.Field.Name)
                || receiver.Properties.Any(property => property.Name == reference.Field.Name)
                || receiver.Methods.Any(method => method.Name == reference.Field.Name)) return true;
            if (ReferenceEquals(receiver.GetExtraData<TypeDefinition>("AsmResolverType"), caller.DeclaringType))
                throughCaller = receiver.IsAssignableTo(reference.Field.DeclaringType);
        }
        return true;
    }

    internal static MethodAnalysisContext? FindGetter(FieldAnalysisContext field, MethodDefinition caller)
    {
        if (field.DeclaringType is GenericInstanceTypeAnalysisContext generic)
        {
            // A closed generic context has no copied property table. Resolve
            // each original getter through the actual runtime registration,
            // retaining the closed managed signature and native body proof.
            var candidates = generic.GenericType.Properties.Select(property => property.Getter)
                .Where(getter => getter != null)
                .Select(getter => RuntimeGenericMethodResolution.Resolve(getter!, generic.GenericArguments.ToArray(), [], true))
                .Where(getter => getter != null && getter.IsStatic == field.IsStatic && IsAccessible(getter, caller) && Prove(field, getter))
                .ToArray();
            return candidates.Length == 1 ? candidates[0] : null;
        }
        var autoCandidates = field.DeclaringType.Properties.Where(property => field.Name == "<" + property.Name + ">k__BackingField"
            && property.Getter is { } getter && IsAccessible(getter, caller) && Prove(field, getter)).Select(property => property.Getter!).ToArray();
        if (autoCandidates.Length == 1) return autoCandidates[0];
        if (autoCandidates.Length > 1) return null;

        // Also match proven pure property getters for non-auto-property private backing fields
        // (e.g. UnityEngine.Vector2.zeroVector -> Vector2.get_zero, Vector3.zeroVector -> Vector3.get_zero).
        var proven = field.DeclaringType.Properties
            .Where(property => property.Getter is { } getter && getter.IsStatic == field.IsStatic
                && IsAccessible(getter, caller) && Prove(field, getter))
            .Select(property => property.Getter!)
            .ToArray();
        return proven.Length == 1 ? proven[0] : null;
    }

    internal static MethodAnalysisContext? FindGetterInCaller(FieldAnalysisContext field, MethodDefinition caller, MethodAnalysisContext context)
    {
        if (MetadataValueProof.IsClosedClassToken(field.DeclaringType)) return FindGetter(field, caller);
        if (context is not OpenGenericSharedMethodAnalysisContext
            || field is not ConcreteGenericFieldAnalysisContext concrete
            || field.DeclaringType is not GenericInstanceTypeAnalysisContext owner
            || !MetadataValueProof.IsValidClassTokenInMethod(owner, context)) return null;
        var canonicalOwner = (GenericInstanceTypeAnalysisContext)TypeSizes.SubstituteOpenParamsWithObject(owner,
            context.AppContext.SystemTypes.SystemObjectType);
        if (GenericInstanceFieldLayout.FindFieldAtOffset(canonicalOwner, field.Offset) is not ConcreteGenericFieldAnalysisContext canonicalField
            || !ReferenceEquals(canonicalField.BaseFieldContext, concrete.BaseFieldContext)
            || FindGetter(canonicalField, caller) is not ConcreteGenericMethodAnalysisContext canonicalGetter) return null;
        var getter = RuntimeGenericMethodResolution.ResolveInCaller(canonicalGetter.BaseMethodContext, owner.GenericArguments.ToArray(), [], context, true);
        return getter != null && NativeMethodInfoDispatchRecovery.SameType(getter.DeclaringType!, owner)
            && NativeMethodInfoDispatchRecovery.SameType(getter.ReturnType, field.FieldType) ? getter : null;
    }

    internal static MethodAnalysisContext? FindSetter(FieldAnalysisContext field, MethodDefinition caller)
    {
        var candidates = field.DeclaringType.Properties.Where(property => field.Name == "<" + property.Name + ">k__BackingField"
            && property.Setter is { } setter && IsAccessible(setter, caller) && Prove(field, setter, true)).Select(property => property.Setter!).ToArray();
        return candidates.Length == 1 ? candidates[0] : null;
    }

    internal static IMethodDescriptor? StorageHelper(FieldAnalysisContext field, bool address)
    {
        if (FrameworkFieldAccessors.GetDescriptor(field, address) is { } framework) return framework;
        if (field is ConcreteGenericFieldAnalysisContext concrete)
        {
            var definition = StorageHelper(concrete.BaseFieldContext, address);
            return definition == null ? null : new MemberReference(concrete.DeclaringType.ToTypeSignature().ToTypeDefOrRef(),
                definition.Name, definition.Signature);
        }
        var value = field.DeclaringType;
        var owner = value.GetExtraData<TypeDefinition>("AsmResolverType");
        var emitted = field.GetExtraData<FieldDefinition>("AsmResolverField");
        if (owner == null || emitted == null || emitted.DeclaringType != owner || emitted.IsPublic || emitted.IsLiteral
            || field.Name.StartsWith("<", StringComparison.Ordinal) && field.Name.EndsWith(">k__BackingField", StringComparison.Ordinal)
            || CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringModule!.Assembly!.Name!)
            || address && emitted.IsInitOnly
            || !field.IsStatic && value.IsValueType && (value.Definition?.HasCctor == true || value.Methods.Any(method => method.Name == ".cctor"))) return null;
        var key = address ? "NativePrivateStorageAddressHelper" : "NativePrivateStorageCopyHelper";
        if (field.GetExtraData<MethodDefinition>(key) is { } existing && existing.DeclaringType == owner) return existing;
        if (field.AppContext.GetExtraData<object>("NativePrivateStoragePrepared") != null || !HasPublicStorageType(field.FieldType)) return null;
        var resultType = address ? emitted.Signature!.FieldType.MakeByReferenceType() : emitted.Signature!.FieldType;
        var isStatic = emitted.IsStatic || value.IsValueType;
        var receiverType = value.GenericParameters.Count == 0 ? owner.ToTypeSignature()
            : new GenericInstanceTypeSignature(owner, value.IsValueType, value.GenericParameters.Select(parameter => parameter.ToTypeSignature()));
        var signature = !isStatic ? MethodSignature.CreateInstance(resultType)
            : MethodSignature.CreateStatic(resultType, emitted.IsStatic ? [] : [receiverType.MakeByReferenceType()]);
        var name = "Cpp2IL_" + (address ? "Address" : "Copy") + "PrivateStorage_" + field.Token.ToString("X8");
        var suffix = 0;
        while (owner.Methods.Any(method => method.Name == name + (suffix == 0 ? "" : "_" + suffix))) suffix++;
        var attributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public;
        if (isStatic) attributes |= AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static;
        var result = new MethodDefinition(name + (suffix == 0 ? "" : "_" + suffix), attributes, signature);
        owner.Methods.Add(result);
        result.CilMethodBody = new CilMethodBody { InitializeLocals = true, ComputeMaxStackOnBuild = false, MaxStack = 1 };
        if (!emitted.IsStatic) result.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        IFieldDescriptor storage = value.GenericParameters.Count == 0 ? emitted
            : new MemberReference(receiverType.ToTypeDefOrRef(), emitted.Name, emitted.Signature);
        result.CilMethodBody.Instructions.Add(emitted.IsStatic ? address ? CilOpCodes.Ldsflda : CilOpCodes.Ldsfld
            : address ? CilOpCodes.Ldflda : CilOpCodes.Ldfld, storage);
        result.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        field.PutExtraData(key, result);
        return result;
    }

    internal static void PrepareStorageHelpers(ApplicationAnalysisContext app)
    {
        // Streamed output fixes the member table before recovering any body.
        // Owner-side accessors must already belong to that table, including
        // owners in assemblies that are written before their callers.
        app.RemoveExtraData("NativePrivateStoragePrepared");
        var types = app.SystemTypes;
        var scalarTypes = new[] { types.SystemSByteType, types.SystemByteType, types.SystemInt16Type, types.SystemUInt16Type,
            types.SystemInt32Type, types.SystemUInt32Type, types.SystemUInt64Type, types.SystemSingleType, types.SystemDoubleType };
        foreach (var field in app.AllTypes.SelectMany(type => type.Fields))
        {
            _ = StorageHelper(field, false);
            _ = StorageHelper(field, true);
            foreach (var scalar in scalarTypes)
            {
                var width = NativeScalarValueLayout.Width(scalar)!.Value;
                _ = ScalarHelper(field, scalar, width, false);
                _ = ScalarHelper(field, scalar, width, true);
            }
        }
        app.PutExtraData("NativePrivateStoragePrepared", new object());
    }

    internal static bool HasPublicStorageType(TypeAnalysisContext type)
    {
        if (type is GenericParameterTypeAnalysisContext) return true;
        if (type is ByRefTypeAnalysisContext reference) return HasPublicStorageType(reference.ElementType);
        if (type is PointerTypeAnalysisContext pointer) return HasPublicStorageType(pointer.ElementType);
        if (type is SzArrayTypeAnalysisContext array) return HasPublicStorageType(array.ElementType);
        if (type is GenericInstanceTypeAnalysisContext generic)
            return HasPublicStorageType(generic.GenericType) && generic.GenericArguments.All(HasPublicStorageType);
        var definition = type.GetExtraData<TypeDefinition>("AsmResolverType");
        for (var current = definition; current != null; current = current.DeclaringType)
            if (!(current.IsPublic || current.IsNestedPublic)) return false;
        return definition != null;
    }

    internal static bool HasAssemblyStorageType(TypeAnalysisContext type, AssemblyDefinition assembly)
    {
        if (type is GenericParameterTypeAnalysisContext) return true;
        if (type is ByRefTypeAnalysisContext reference) return HasAssemblyStorageType(reference.ElementType, assembly);
        if (type is PointerTypeAnalysisContext pointer) return HasAssemblyStorageType(pointer.ElementType, assembly);
        if (type is SzArrayTypeAnalysisContext array) return HasAssemblyStorageType(array.ElementType, assembly);
        if (type is GenericInstanceTypeAnalysisContext generic)
            return HasAssemblyStorageType(generic.GenericType, assembly)
                && generic.GenericArguments.All(argument => HasAssemblyStorageType(argument, assembly));
        var definition = type.GetExtraData<TypeDefinition>("AsmResolverType");
        for (var current = definition; current != null; current = current.DeclaringType)
            if (!(current.IsPublic || current.IsNestedPublic
                || ReferenceEquals(current.DeclaringModule?.Assembly, assembly)
                    && (current.IsNotPublic || current.IsNestedAssembly || current.IsNestedFamilyOrAssembly))) return false;
        return definition != null;
    }

    internal static bool HasAccessibleStorageType(TypeAnalysisContext type, MethodDefinition caller)
    {
        if (type is GenericParameterTypeAnalysisContext) return true;
        if (type is ByRefTypeAnalysisContext reference) return HasAccessibleStorageType(reference.ElementType, caller);
        if (type is PointerTypeAnalysisContext pointer) return HasAccessibleStorageType(pointer.ElementType, caller);
        if (type is SzArrayTypeAnalysisContext array) return HasAccessibleStorageType(array.ElementType, caller);
        if (type is GenericInstanceTypeAnalysisContext generic)
            return HasAccessibleStorageType(generic.GenericType, caller)
                && generic.GenericArguments.All(argument => HasAccessibleStorageType(argument, caller));
        var definition = type.GetExtraData<TypeDefinition>("AsmResolverType");
        for (var current = definition; current != null; current = current.DeclaringType)
        {
            if (current.IsPublic || current.IsNestedPublic) continue;
            if (ReferenceEquals(current.DeclaringModule?.Assembly, caller.DeclaringModule?.Assembly)
                && (current.IsNotPublic || current.IsNestedAssembly || current.IsNestedFamilyOrAssembly)) continue;
            // A private nested type is a member of its enclosing type. That
            // enclosing scope can name the type, but cannot call its private
            // methods without a forwarding method inside their exact owner.
            if (current.IsNestedPrivate)
            {
                var accessible = false;
                for (var scope = caller.DeclaringType; scope != null; scope = scope.DeclaringType)
                    if (ReferenceEquals(scope, current.DeclaringType)) { accessible = true; break; }
                if (accessible) continue;
            }
            return false;
        }
        return definition != null;
    }

    internal static bool IsSingleReferenceStorage(FieldAnalysisContext field)
    {
        var owner = field.DeclaringType;
        var definition = owner is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : owner;
        var declared = field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field;
        var pointerSize = owner.AppContext.Binary.PointerSizeBytes;
        if (!owner.IsValueType || field.IsStatic || field.Offset != 0 || !NativeReferenceValueCopies.IsReference(field.FieldType)
            || !CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringAssembly.Name)
            || !HasPublicStorageType(owner)
            || definition.Definition?.HasCctor == true || definition.Methods.Any(method => method.Name == ".cctor")
            || declared.BackingData?.Field.RawFieldType is not { NumMods: 0, Byref: 0 }
            || definition.Fields.Where(candidate => !candidate.IsStatic && (candidate.Attributes & FieldAttributes.Literal) == 0).ToArray()
                is not [var only] || !ReferenceEquals(only, declared)
            || TypeSizes.UnboxedSize(owner, pointerSize) != pointerSize) return false;
        var runtime = typeof(object).Assembly.GetType(definition.FullName);
        var runtimeFields = runtime?.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic);
        if (runtime is not { IsValueType: true } || runtimeFields is not [var runtimeField]
            || runtimeField.FieldType.IsValueType || runtimeField.FieldType.IsPointer || runtimeField.FieldType.IsByRef
            || !SameTemplate(declared.FieldType, runtimeField.FieldType)) return false;
        if (!owner.AppContext.AssembliesByName.TryGetValue("mscorlib", out var core)
            || core.GetTypeByFullName("System.Runtime.CompilerServices.Unsafe")?.Methods.Any(method => method.Name == "As"
                && method.IsStatic && method.Visibility == MethodAttributes.Public && method.GenericParameters.Count == 2
                && method.Parameters is [{ ParameterType: ByRefTypeAnalysisContext source }]
                && source.ElementType == method.GenericParameters[0]
                && method.ReturnType is ByRefTypeAnalysisContext target && target.ElementType == method.GenericParameters[1]) != true) return false;
        if (owner is GenericInstanceTypeAnalysisContext)
            return GenericInstanceFieldLayout.TryCollectFieldsInRange(owner, 0, pointerSize, out var fields)
                && fields is [{ Offset: 0, Size: var size }] && size == pointerSize;
        return true;

        bool SameTemplate(TypeAnalysisContext native, System.Type managed)
        {
            if (native is GenericParameterTypeAnalysisContext parameter)
                return managed.IsGenericParameter && managed.DeclaringType == runtime && managed.GenericParameterPosition == parameter.Index;
            if (native is GenericInstanceTypeAnalysisContext genericType)
                return managed.IsGenericType && genericType.GenericType.FullName == managed.GetGenericTypeDefinition().FullName
                    && genericType.GenericArguments.Count == managed.GetGenericArguments().Length
                    && genericType.GenericArguments.Zip(managed.GetGenericArguments(), SameTemplate).All(same => same);
            return native.FullName == managed.FullName;
        }
    }

    internal static MethodDefinition? ScalarHelper(FieldAnalysisContext field, TypeAnalysisContext accessType, int width, bool write)
    {
        var value = field.DeclaringType;
        var owner = value.GetExtraData<TypeDefinition>("AsmResolverType");
        var emitted = field.GetExtraData<FieldDefinition>("AsmResolverField");
        // Named private fields remain named fields in C#. Put the bit access
        // inside their owner, where it is legal. Backing fields instead need
        // their original property accessors so source compilation retains the
        // original compiler-generated field names and readonly flags.
        if (field.Name.StartsWith("<", StringComparison.Ordinal) || field.IsStatic || emitted == null || owner == null
            || emitted.DeclaringType != owner || emitted.IsPublic || !value.IsValueType || value.GenericParameters.Count != 0
            || value.Definition?.HasCctor == true || value.Methods.Any(method => method.Name == ".cctor")
            || CsRecoveryOutputFormat.IsFrameworkAssembly(owner.DeclaringModule!.Assembly!.Name!)
            || NativeScalarValueLayout.Width(field.FieldType) is not { } size || width is not (1 or 2 or 4 or 8) || width > size
            || write && emitted.IsInitOnly) return null;
        var key = (write ? "Write_" : "Read_") + accessType.FullName + "_" + width;
        var helpers = field.GetExtraData<Dictionary<string, MethodDefinition>>("NativePrivateScalarHelpers") ?? new();
        if (helpers.TryGetValue(key, out var existing) && existing.DeclaringType == owner) return existing;
        if (field.AppContext.GetExtraData<object>("NativePrivateStoragePrepared") != null) return null;
        var module = owner.DeclaringModule!;
        var integer = width switch { 1 => module.CorLibTypeFactory.Byte, 2 => module.CorLibTypeFactory.UInt16,
            4 => module.CorLibTypeFactory.UInt32, _ => module.CorLibTypeFactory.UInt64 };
        var signature = write ? MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [owner.ToTypeSignature().MakeByReferenceType(), integer])
            : MethodSignature.CreateStatic(accessType.ToTypeSignature(), [owner.ToTypeSignature().MakeByReferenceType()]);
        var name = "Cpp2IL_" + (write ? "Write" : "Read") + "PrivateField_" + field.Token.ToString("X8") + "_" + accessType.Name;
        var suffix = 0;
        while (owner.Methods.Any(method => method.Name == name + (suffix == 0 ? "" : "_" + suffix))) suffix++;
        var result = new MethodDefinition(name + (suffix == 0 ? "" : "_" + suffix),
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static, signature);
        owner.Methods.Add(result);
        result.CilMethodBody = new CilMethodBody { InitializeLocals = true, ComputeMaxStackOnBuild = false, MaxStack = 2 };
        var il = result.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0);
        if (write)
        {
            il.Add(CilOpCodes.Ldflda, emitted); il.Add(CilOpCodes.Ldarg_1);
            il.Add(width switch { 1 => CilOpCodes.Stind_I1, 2 => CilOpCodes.Stind_I2, 4 => CilOpCodes.Stind_I4, _ => CilOpCodes.Stind_I8 });
        }
        else
        {
            // Read a typed copy before reinterpreting its consumed bits. This
            // also keeps readonly fields out of mutable C# ref expressions.
            var copy = new CilLocalVariable(emitted.Signature!.FieldType); result.CilMethodBody.LocalVariables.Add(copy);
            il.Add(CilOpCodes.Ldfld, emitted); il.Add(CilOpCodes.Stloc, copy); il.Add(CilOpCodes.Ldloca, copy);
            il.Add(accessType.FullName switch { "System.SByte" => CilOpCodes.Ldind_I1, "System.Byte" => CilOpCodes.Ldind_U1,
                "System.Int16" => CilOpCodes.Ldind_I2, "System.UInt16" => CilOpCodes.Ldind_U2,
                "System.Int32" => CilOpCodes.Ldind_I4, "System.UInt32" => CilOpCodes.Ldind_U4,
                "System.Single" => CilOpCodes.Ldind_R4, "System.Double" => CilOpCodes.Ldind_R8, _ => CilOpCodes.Ldind_I8 });
        }
        il.Add(CilOpCodes.Ret);
        helpers[key] = result; field.PutExtraData("NativePrivateScalarHelpers", helpers);
        return result;
    }

    internal static bool TryFill(MethodAnalysisContext context, MethodDefinition method)
    {
        if (context.IsStatic || !(context.Name.StartsWith("get_", StringComparison.Ordinal) || context.Name.StartsWith("set_", StringComparison.Ordinal))) return false;
        var setter = context.Name.StartsWith("set_", StringComparison.Ordinal);
        var properties = context.DeclaringType!.Properties.Where(property => ReferenceEquals(setter ? property.Setter : property.Getter, context)).ToArray();
        if (properties.Length != 1) return false;
        var fields = context.DeclaringType.Fields.Where(field => field.Name == "<" + properties[0].Name + ">k__BackingField").ToArray();
        if (fields.Length != 1 || !Prove(fields[0], context, setter)) return false;
        var field = fields[0].GetExtraData<FieldDefinition>("AsmResolverField");
        if (field == null || field.DeclaringType != method.DeclaringType || field.Signature == null || method.IsStatic
            || method.Signature is not { } signature || signature.ParameterTypes.Count != (setter ? 1 : 0)
            || !(setter ? signature.ReturnType.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Void
                    && SignatureComparer.Default.Equals(signature.ParameterTypes[0], field.Signature.FieldType)
                : SignatureComparer.Default.Equals(signature.ReturnType, field.Signature.FieldType))) return false;
        method.CilMethodBody = new CilMethodBody { InitializeLocals = true, ComputeMaxStackOnBuild = false, MaxStack = 2 };
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        if (setter) method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        method.CilMethodBody.Instructions.Add(setter ? CilOpCodes.Stfld : CilOpCodes.Ldfld, field);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        context.PutExtraData("IlGenerationIssues", Array.Empty<string>());
        return true;
    }

    private static bool IsAccessible(MethodAnalysisContext getter, MethodDefinition caller)
    {
        if (getter.Visibility == MethodAttributes.Public) return true;
        return getter.Visibility is MethodAttributes.Assembly or MethodAttributes.FamORAssem
            && getter.GetExtraData<MethodDefinition>("AsmResolverMethod")?.DeclaringModule?.Assembly == caller.DeclaringModule?.Assembly;
    }

    private static bool Prove(FieldAnalysisContext field, MethodAnalysisContext getter, bool setter = false)
    {
        var app = field.AppContext;
        var owner = field.DeclaringType is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : field.DeclaringType;
        var declaration = getter is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : getter;
        // A directly named public getter binds its final slot even when a
        // derived type hides that property. Explicit interface implementations
        // still need a sealed owner to exclude interface reimplementation.
        var finalNamedProperty = getter.Visibility == MethodAttributes.Public && owner.Properties.Any(property =>
            ReferenceEquals(property.Getter, declaration) && property.Name.IndexOf('.') < 0 && declaration.Name == "get_" + property.Name);
        if (app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet
            || field.Visibility == FieldAttributes.Public || field.IsStatic != getter.IsStatic
            || (setter && field.IsStatic)
            || getter.IsVirtual && ((getter.Attributes & MethodAttributes.Final) == 0 || !getter.DeclaringType!.IsSealed && !finalNamedProperty) || getter.IsAbstract
            || (getter.Attributes & MethodAttributes.PinvokeImpl) != 0 || (getter.ImplAttributes & MethodImplAttributes.Synchronized) != 0
            || getter.Parameters.Count != (setter ? 1 : 0) || getter.GenericParameters.Count != 0 || field.DeclaringType.GenericParameters.Count != 0
            || !field.IsStatic && field.DeclaringType.IsValueType && (owner.Definition?.HasCctor == true || owner.Methods.Any(method => method.Name == ".cctor"))
            || !(setter ? getter.ReturnType.FullName == "System.Void" && getter.Parameters[0].ParameterType.FullName == field.FieldType.FullName
                    && field.FieldType.IsValueType && (field.Attributes & FieldAttributes.InitOnly) == 0
                : NativeMethodInfoDispatchRecovery.SameType(getter.ReturnType, field.FieldType)) || !NativeMethodInfoDispatchRecovery.SameType(getter.DeclaringType!, field.DeclaringType)
            || getter.UnderlyingPointer == 0 || !pe.IsExceptionHandlerFree(getter.UnderlyingPointer)) return false;
        getter.EnsureRawBytes();
        var bytes = getter.RawBytes.ToArray();
        if (bytes.Length is < 2 or > 4096 || !pe.TryReadReadOnlyExecutableBytes(getter.UnderlyingPointer, bytes.Length, out var immutable)
            || !bytes.SequenceEqual(immutable) || !pe.TryReadReadOnlyUnrelocatedBytes(getter.UnderlyingPointer, bytes.Length, out _)) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        decoder.IP = getter.UnderlyingPointer;
        var body = new List<Instruction>();
        while (decoder.IP < getter.UnderlyingPointer + (ulong)bytes.Length)
        {
            var instruction = decoder.Decode(); body.Add(instruction);
            if (instruction.FlowControl == FlowControl.Return) break;
        }
        return field.IsStatic ? MatchStaticGetter(field, body, app, pe) : MatchBody(field, body, setter);
    }

    internal static bool MatchBody(FieldAnalysisContext field, IReadOnlyList<Instruction> body, bool setter = false)
    {
        var unboxedSize = field.FieldType.IsValueType ? TypeSizes.UnboxedSize(field.FieldType, field.AppContext.Binary.PointerSizeBytes) : 0;
        if (field.FieldType.IsValueType && unboxedSize > 8)
            return setter ? MatchValueSetter(field, body) : MatchValueGetter(field, body);
        var width = NativeScalarValueLayout.Width(field.FieldType)
            ?? NativeScalarValueLayout.AbiRegisterWidth(field.FieldType) / 8
            ?? (field.FieldType is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Nullable`1" }
                && unboxedSize is 1 or 2 or 4 or 8 ? (int)unboxedSize : (int?)null)
            ?? (NativeReferenceValueCopies.IsReference(field.FieldType) ? field.AppContext.Binary.PointerSizeBytes : 0);
        if (width == 0 || field.Offset < 0 || body.Count < 2 || body[^1].Mnemonic != Mnemonic.Ret || body[^1].OpCount != 0) return false;
        if (!setter && width == 8 && field.FieldType.IsValueType && NativeScalarValueLayout.RegisterWidth(field.FieldType) == 64
            && body.Count == 5 && MatchFloatPairLoad(field.Offset, body.Take(4).ToArray(), Register.RCX))
            return true;
        if (body.Count != 2) return false;
        return MatchSingleScalarLoadOrStore(field, width, body[0], Register.RCX, setter);
    }

    private static bool MatchSingleScalarLoadOrStore(FieldAnalysisContext field, int width, Instruction load, Register baseReg, bool setter)
    {
        if (load.IsInvalid || load.HasLockPrefix || load.HasXacquirePrefix || load.HasXreleasePrefix || load.SegmentPrefix != Register.None
            || load.OpCount != 2 || (setter ? load.Op0Kind != OpKind.Memory || load.Op1Kind != OpKind.Register
                : load.Op0Kind != OpKind.Register || load.Op1Kind != OpKind.Memory)
            || load.MemoryBase != baseReg || load.MemoryIndex != Register.None || load.MemoryDisplacement64 != (ulong)field.Offset
            || load.MemorySize.GetSize() != width) return false;
        if (field.FieldType.FullName is "System.Single" or "System.Double")
            return (setter ? load.Op1Register == Register.XMM1 : load.Op0Register == Register.XMM0)
                && load.Mnemonic == (width == 4 ? Mnemonic.Movss : Mnemonic.Movsd);
        if (setter) return load.Mnemonic == Mnemonic.Mov && (width, load.Op1Register) is (1, Register.DL) or (2, Register.DX) or (4, Register.EDX) or (8, Register.RDX);
        return load.Mnemonic == Mnemonic.Mov && (width, load.Op0Register) is (1, Register.AL) or (2, Register.AX) or (4, Register.EAX) or (8, Register.RAX)
            || width is 1 or 2 && load.Mnemonic is Mnemonic.Movsx or Mnemonic.Movzx && load.Op0Register == Register.EAX;
    }

    private static bool MatchFloatPairLoad(int fieldOffset, IReadOnlyList<Instruction> insns, Register baseReg)
    {
        if (insns.Count != 4) return false;
        foreach (var ins in insns)
            if (ins.IsInvalid || ins.HasLockPrefix || ins.HasXacquirePrefix || ins.HasXreleasePrefix || ins.SegmentPrefix != Register.None)
                return false;
        if (insns[0].Mnemonic != Mnemonic.Movss || insns[0].Op0Kind != OpKind.Register || !insns[0].Op0Register.IsXMM()
            || insns[0].Op1Kind != OpKind.Memory || insns[0].MemoryBase != baseReg || insns[0].MemoryIndex != Register.None
            || insns[0].MemorySize.GetSize() != 4) return false;
        if (insns[1].Mnemonic != Mnemonic.Movss || insns[1].Op0Kind != OpKind.Register || !insns[1].Op0Register.IsXMM()
            || insns[1].Op1Kind != OpKind.Memory || insns[1].MemoryBase != baseReg || insns[1].MemoryIndex != Register.None
            || insns[1].MemorySize.GetSize() != 4) return false;
        var off0 = unchecked((long)insns[0].MemoryDisplacement64);
        var off1 = unchecked((long)insns[1].MemoryDisplacement64);
        Register lowXmm, highXmm;
        if (off0 == fieldOffset && off1 == fieldOffset + 4) { lowXmm = insns[0].Op0Register; highXmm = insns[1].Op0Register; }
        else if (off1 == fieldOffset && off0 == fieldOffset + 4) { lowXmm = insns[1].Op0Register; highXmm = insns[0].Op0Register; }
        else return false;
        if (lowXmm == highXmm) return false;
        if (insns[2].Mnemonic != Mnemonic.Unpcklps || insns[2].Op0Kind != OpKind.Register || insns[2].Op1Kind != OpKind.Register
            || insns[2].Op0Register != lowXmm || insns[2].Op1Register != highXmm) return false;
        return insns[3].Mnemonic == Mnemonic.Movq && insns[3].Op0Kind == OpKind.Register && insns[3].Op0Register == Register.RAX
            && insns[3].Op1Kind == OpKind.Register && insns[3].Op1Register == lowXmm;
    }

    private static bool MatchStaticGetter(FieldAnalysisContext field, IReadOnlyList<Instruction> body, ApplicationAnalysisContext app, PE pe)
    {
        if (body.Count < 4 || body[^1].Mnemonic != Mnemonic.Ret || body[^1].OpCount != 0 || field.Offset < 0) return false;
        var idx = 0;
        var pushedRbx = false;
        long subRsp = 0;
        var destReg = Register.RCX;

        if (idx < body.Count && body[idx].Mnemonic == Mnemonic.Push && body[idx].Op0Kind == OpKind.Register && body[idx].Op0Register == Register.RBX)
        { pushedRbx = true; idx++; }
        if (idx < body.Count && body[idx].Mnemonic == Mnemonic.Sub && body[idx].Op0Kind == OpKind.Register && body[idx].Op0Register == Register.RSP
            && body[idx].Op1Kind.IsImmediate())
        { subRsp = (long)body[idx].GetImmediate(1); idx++; }

        var keys = app.GetOrCreateKeyFunctionAddresses();
        var initAddr = keys.il2cpp_codegen_initialize_runtime_metadata;

        // Optional metadata-init guard: cmp [flag], 0; [mov rbx, rcx]; jne after; lea rcx,[slot]; call init; lock or [rsp],0; mov [flag],1
        if (idx < body.Count && body[idx].Mnemonic == Mnemonic.Cmp && body[idx].Op0Kind == OpKind.Memory
            && body[idx].IsIPRelativeMemoryOperand && body[idx].MemorySize.GetSize() == 1
            && body[idx].Op1Kind.IsImmediate() && body[idx].GetImmediate(1) == 0
            && pe.IsUnwrittenWritableZeroFilledByte(body[idx].IPRelativeMemoryAddress))
        {
            var flagAddr = body[idx].IPRelativeMemoryAddress;
            idx++;
            if (pushedRbx && idx < body.Count && body[idx].Mnemonic == Mnemonic.Mov && body[idx].Op0Kind == OpKind.Register
                && body[idx].Op0Register == Register.RBX && body[idx].Op1Kind == OpKind.Register && body[idx].Op1Register == Register.RCX)
            { destReg = Register.RBX; idx++; }
            if (idx >= body.Count || body[idx].Mnemonic != Mnemonic.Jne || body[idx].Op0Kind != OpKind.NearBranch64) return false;
            var mergeIp = body[idx].NearBranchTarget;
            idx++;
            if (idx + 3 >= body.Count || body[idx].Mnemonic != Mnemonic.Lea || body[idx].Op0Register != Register.RCX
                || !body[idx].IsIPRelativeMemoryOperand || !IsTypeInfoSlotFor(app, body[idx].IPRelativeMemoryAddress, field.DeclaringType)) return false;
            idx++;
            if (body[idx].Mnemonic != Mnemonic.Call || body[idx].Op0Kind != OpKind.NearBranch64 || body[idx].NearBranchTarget != initAddr) return false;
            idx++;
            if (body[idx].Mnemonic != Mnemonic.Or || !body[idx].HasLockPrefix || body[idx].MemoryBase != Register.RSP
                || body[idx].MemoryIndex != Register.None || !body[idx].Op1Kind.IsImmediate() || body[idx].GetImmediate(1) != 0) return false;
            idx++;
            if (body[idx].Mnemonic != Mnemonic.Mov || body[idx].Op0Kind != OpKind.Memory || !body[idx].IsIPRelativeMemoryOperand
                || body[idx].IPRelativeMemoryAddress != flagAddr || !body[idx].Op1Kind.IsImmediate() || body[idx].GetImmediate(1) != 1) return false;
            if (body[idx].NextIP != mergeIp) return false;
            idx++;
        }

        // Optional class-init guard: mov reg, [slot]; cmp dword ptr [reg+0xE0], 0; jne after; call il2cpp_runtime_class_init_actual
        Register classReg = Register.None;
        if (idx < body.Count && body[idx].Mnemonic == Mnemonic.Mov && body[idx].Op0Kind == OpKind.Register && body[idx].Op0Register.GetSize() == 8
            && body[idx].Op1Kind == OpKind.Memory && body[idx].IsIPRelativeMemoryOperand && body[idx].MemorySize.GetSize() == 8
            && IsTypeInfoSlotFor(app, body[idx].IPRelativeMemoryAddress, field.DeclaringType))
        {
            classReg = body[idx].Op0Register;
            idx++;
        }
        else return false;

        if (idx + 2 < body.Count && body[idx].Mnemonic == Mnemonic.Cmp && body[idx].Op0Kind == OpKind.Memory
            && body[idx].MemoryBase == classReg && body[idx].MemoryIndex == Register.None && body[idx].MemoryDisplacement64 == 0xE0
            && body[idx].MemorySize.GetSize() == 4 && body[idx].Op1Kind.IsImmediate() && body[idx].GetImmediate(1) == 0
            && body[idx + 1].Mnemonic == Mnemonic.Jne && body[idx + 1].Op0Kind == OpKind.NearBranch64
            && body[idx + 2].Mnemonic == Mnemonic.Call && body[idx + 2].Op0Kind == OpKind.NearBranch64
            && X86ClassInitHelpers.IsClassInitializer(app, body[idx + 2].NearBranchTarget)
            && body[idx + 2].NextIP == body[idx + 1].NearBranchTarget)
        {
            idx += 3;
            // After call, classReg (if volatile) is reloaded from [slot].
            if (idx < body.Count && body[idx].Mnemonic == Mnemonic.Mov && body[idx].Op0Kind == OpKind.Register && body[idx].Op0Register.GetSize() == 8
                && body[idx].Op1Kind == OpKind.Memory && body[idx].IsIPRelativeMemoryOperand && body[idx].MemorySize.GetSize() == 8
                && IsTypeInfoSlotFor(app, body[idx].IPRelativeMemoryAddress, field.DeclaringType))
            {
                classReg = body[idx].Op0Register;
                idx++;
            }
        }

        // Load static_fields: mov sfReg, [classReg + 0xB8]
        if (idx >= body.Count || body[idx].Mnemonic != Mnemonic.Mov || body[idx].Op0Kind != OpKind.Register || body[idx].Op0Register.GetSize() != 8
            || body[idx].Op1Kind != OpKind.Memory || body[idx].MemoryBase != classReg || body[idx].MemoryIndex != Register.None
            || body[idx].MemoryDisplacement64 != 0xB8 || body[idx].MemorySize.GetSize() != 8) return false;
        var staticFieldsReg = body[idx].Op0Register;
        idx++;

        // Match epilogue from the back: [add rsp, subRsp]; [pop rbx]; ret
        var endIdx = body.Count - 1; // points to ret
        if (pushedRbx)
        {
            endIdx--;
            if (endIdx < idx || body[endIdx].Mnemonic != Mnemonic.Pop || body[endIdx].Op0Kind != OpKind.Register || body[endIdx].Op0Register != Register.RBX)
                return false;
        }
        if (subRsp != 0)
        {
            endIdx--;
            if (endIdx < idx || body[endIdx].Mnemonic != Mnemonic.Add || body[endIdx].Op0Kind != OpKind.Register || body[endIdx].Op0Register != Register.RSP
                || !body[endIdx].Op1Kind.IsImmediate() || (long)body[endIdx].GetImmediate(1) != subRsp)
                return false;
        }

        var payload = body.Skip(idx).Take(endIdx - idx).ToArray();
        var size = field.FieldType.IsValueType ? TypeSizes.UnboxedSize(field.FieldType, app.Binary.PointerSizeBytes) : app.Binary.PointerSizeBytes;
        if (field.FieldType.IsValueType && size > 8)
            return MatchValueCopySequence(field, payload, staticFieldsReg, destReg, (int)size);
        var width = NativeScalarValueLayout.Width(field.FieldType)
            ?? NativeScalarValueLayout.RegisterWidth(field.FieldType) / 8
            ?? (NativeReferenceValueCopies.IsReference(field.FieldType) ? app.Binary.PointerSizeBytes : 0);
        if (width == 0) return false;
        if (width == 8 && field.FieldType.IsValueType && NativeScalarValueLayout.RegisterWidth(field.FieldType) == 64
            && payload.Length == 4 && MatchFloatPairLoad(field.Offset, payload, staticFieldsReg))
            return true;
        return payload.Length == 1 && MatchSingleScalarLoadOrStore(field, width, payload[0], staticFieldsReg, setter: false);
    }

    private static bool IsTypeInfoSlotFor(ApplicationAnalysisContext app, ulong va, TypeAnalysisContext expectedType)
    {
        var global = app.LibCpp2IlContext.GetRawTypeGlobalByAddress(va);
        if (global is not { Type: LibCpp2IL.MetadataUsageType.TypeInfo }) return false;
        var resolved = app.ResolveIl2CppType(global.AsType());
        return ReferenceEquals(resolved, expectedType);
    }

    private static bool MatchValueCopySequence(FieldAnalysisContext field, IReadOnlyList<Instruction> payload,
        Register sourceReg, Register destReg, int size)
    {
        try { if (NativeReferenceValueCopies.RequireCompleteLayout(field.FieldType) != size) return false; }
        catch (DecompilerException) { return false; }
        var words = new Dictionary<Register, (long Offset, int Width)>();
        var covered = new bool[size];
        var returned = false;
        foreach (var instruction in payload)
        {
            if (instruction.IsInvalid || instruction.FlowControl != FlowControl.Next || instruction.HasLockPrefix
                || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix || instruction.SegmentPrefix != Register.None
                || instruction.OpCount != 2) return false;
            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == Register.RAX && instruction.Op1Register == destReg)
            { if (words.ContainsKey(Register.RAX)) return false; returned = true; continue; }
            if (instruction.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movdqu or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movq)) return false;
            var width = instruction.MemorySize.GetSize();
            if (width is not (4 or 8 or 16) || instruction.MemoryIndex != Register.None) return false;
            if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase == sourceReg)
            {
                var offset = (long)instruction.MemoryDisplacement64 - field.Offset;
                var register = instruction.Op0Register.GetFullRegister();
                if (offset < 0 || offset + width > size || words.ContainsKey(register)
                    || register == destReg || register == sourceReg) return false;
                if (register == Register.RAX) returned = false;
                words[register] = (offset, width);
            }
            else if (instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register && instruction.MemoryBase == destReg
                && words.TryGetValue(instruction.Op1Register.GetFullRegister(), out var source))
            {
                if (instruction.MemoryDisplacement64 != (ulong)source.Offset || width != source.Width) return false;
                for (var offset = (int)source.Offset; offset < source.Offset + width; offset++)
                { if (covered[offset]) return false; covered[offset] = true; }
                words.Remove(instruction.Op1Register.GetFullRegister());
            }
            else return false;
        }
        return returned && words.Count == 0 && covered.All(value => value);
    }

    private static bool MatchValueGetter(FieldAnalysisContext field, IReadOnlyList<Instruction> body)
    {
        int size;
        try { size = NativeReferenceValueCopies.RequireCompleteLayout(field.FieldType); }
        catch (DecompilerException)
        {
            if (!NativeStackValueArguments.IsManagedWholeValueLayout(field.FieldType)) return false;
            size = checked((int)TypeSizes.UnboxedSize(field.FieldType, field.AppContext.Binary.PointerSizeBytes));
        }
        var ownerSize = field.DeclaringType.IsValueType
            ? TypeSizes.UnboxedSize(field.DeclaringType, field.AppContext.Binary.PointerSizeBytes)
            : field.DeclaringType.Definition?.RawSizes.instance_size ?? 0;
        if (field.IsStatic || field.Offset < 0 || size <= 8 || body.Count == 0
            || body[^1].Mnemonic != Mnemonic.Ret || body[^1].OpCount != 0
            || (long)field.Offset + size > ownerSize) return false;
        var words = new Dictionary<Register, (long Offset, int Width)>(); var covered = new bool[size]; var returned = false;
        foreach (var instruction in body.Take(body.Count - 1))
        {
            if (instruction.IsInvalid || instruction.FlowControl != FlowControl.Next || instruction.HasLockPrefix
                || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix || instruction.SegmentPrefix != Register.None
                || instruction.OpCount != 2) return false;
            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register == Register.RAX && instruction.Op1Register == Register.RCX)
            { if (words.ContainsKey(Register.RAX)) return false; returned = true; continue; }
            if (instruction.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movdqu or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movq)) return false;
            var width = instruction.MemorySize.GetSize();
            if (width is not (4 or 8 or 16) || instruction.MemoryIndex != Register.None) return false;
            if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase == Register.RDX)
            {
                var offset = (long)instruction.MemoryDisplacement64 - field.Offset;
                var register = instruction.Op0Register.GetFullRegister();
                if (offset < 0 || offset + width > size || words.ContainsKey(register)
                    || instruction.Op0Register is Register.RCX or Register.RDX) return false;
                if (register == Register.RAX) returned = false;
                words[register] = (offset, width);
            }
            else if (instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register && instruction.MemoryBase == Register.RCX
                && words.TryGetValue(instruction.Op1Register.GetFullRegister(), out var source))
            {
                if (instruction.MemoryDisplacement64 != (ulong)source.Offset || width != source.Width) return false;
                for (var offset = (int)source.Offset; offset < source.Offset + width; offset++)
                { if (covered[offset]) return false; covered[offset] = true; }
                words.Remove(instruction.Op1Register.GetFullRegister());
            }
            else return false;
        }
        return returned && words.Count == 0 && covered.All(value => value);
    }

    // Proves a >8B reference-free value-type auto-property setter: copies all `size` bytes from
    // `[rdx + offset]` into `[rcx + field.Offset + offset]` and returns.
    private static bool MatchValueSetter(FieldAnalysisContext field, IReadOnlyList<Instruction> body)
    {
        if (NativeReferenceValueCopies.ContainsReferences(field.FieldType)) return false;
        int size;
        try { size = NativeReferenceValueCopies.RequireCompleteLayout(field.FieldType); }
        catch (DecompilerException)
        {
            if (!NativeStackValueArguments.IsManagedWholeValueLayout(field.FieldType)) return false;
            size = checked((int)TypeSizes.UnboxedSize(field.FieldType, field.AppContext.Binary.PointerSizeBytes));
        }
        if (field.DeclaringType.IsValueType || field.IsStatic || field.Offset < 0 || size <= 8 || body.Count == 0
            || body[^1].Mnemonic != Mnemonic.Ret || body[^1].OpCount != 0
            || field.DeclaringType.Definition is not { } owner || (long)field.Offset + size > owner.RawSizes.instance_size) return false;
        var words = new Dictionary<Register, (long Offset, int Width)>();
        var covered = new bool[size];
        foreach (var instruction in body.Take(body.Count - 1))
        {
            if (instruction.IsInvalid || instruction.FlowControl != FlowControl.Next || instruction.HasLockPrefix
                || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix || instruction.SegmentPrefix != Register.None
                || instruction.OpCount != 2) return false;
            if (instruction.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movdqu or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movq))
                return false;
            var width = instruction.MemorySize.GetSize();
            if (width is not (4 or 8 or 16) || instruction.MemoryIndex != Register.None) return false;
            if (instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase == Register.RDX)
            {
                var offset = (long)instruction.MemoryDisplacement64;
                var register = instruction.Op0Register.GetFullRegister();
                if (offset < 0 || offset + width > size || words.ContainsKey(register)
                    || register is Register.RCX or Register.RDX) return false;
                words[register] = (offset, width);
            }
            else if (instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register && instruction.MemoryBase == Register.RCX
                && words.TryGetValue(instruction.Op1Register.GetFullRegister(), out var source))
            {
                if ((long)instruction.MemoryDisplacement64 != field.Offset + source.Offset || width != source.Width) return false;
                for (var offset = (int)source.Offset; offset < source.Offset + width; offset++)
                { if (covered[offset]) return false; covered[offset] = true; }
                words.Remove(instruction.Op1Register.GetFullRegister());
            }
            else return false;
        }
        return words.Count == 0 && covered.All(value => value);
    }
}
