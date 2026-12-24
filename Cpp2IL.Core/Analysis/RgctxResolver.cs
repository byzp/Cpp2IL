using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Follows the runtime generic context chain and maps to actual values.
/// </summary>
public static class RgctxResolver
{
    public static bool Run(MethodAnalysisContext method)
    {
        var is32Bit = method.AppContext.Binary.is32Bit;
        var klassOffset = is32Bit ? 0x10 : 0x20;
        var rgctxOffset = is32Bit ? 0x60 : 0xC0;
        var methodRgctxOffset = is32Bit ? 0x1C : 0x38; // MethodInfo::rgctx_data
        var pointerSize = is32Bit ? 4 : 8;

        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination)
                continue;

            if (instruction.Operands[1] is not MemoryOperand { Index: null, Scale: 0, Base: LocalVariable source } memory)
                continue;

            var resolved = source.Type switch
            {
                // MethodInfo::klass - the instance the method belongs to, which is what carries the RGCTX.
                // Self-instantiate open generic declaring types (e.g. `Signal`4+<>c` -> `Signal`4<T,U,V,W>+<>c<T,U,V,W>`)
                // so downstream metadata-init guard and class-token proofs treat it as a valid in-method type token.
                RuntimeMethodInfoAnalysisContext info when memory.Addend == klassOffset && info.RepresentedMethod.DeclaringType is { } declaring
                    => new RuntimeClassTypeAnalysisContext(
                        declaring.GenericParameters.Count > 0 && declaring is not GenericInstanceTypeAnalysisContext
                            ? declaring.MakeGenericInstanceType(declaring.GenericParameters.ToArray())
                            : declaring,
                        declaring.DeclaringAssembly),
                
                RuntimeMethodInfoAnalysisContext { RepresentedMethod: { } owningMethod } when memory.Addend == methodRgctxOffset && HasMethodRgctx(owningMethod)
                    => new MethodRgctxTableTypeAnalysisContext(owningMethod, owningMethod.CustomAttributeAssembly),

                RuntimeClassTypeAnalysisContext { RepresentedType: var owner } when memory.Addend == rgctxOffset
                    => new RgctxTableTypeAnalysisContext(owner, owner.DeclaringAssembly),

                RgctxTableTypeAnalysisContext table when memory.Addend % pointerSize == 0
                    => GetOrResolveEntry(table.ResolvedEntries, (int)(memory.Addend / pointerSize), () => ResolveTypeEntry(table.OwnerType, (int)(memory.Addend / pointerSize))),

                MethodRgctxTableTypeAnalysisContext table when memory.Addend % pointerSize == 0
                    => GetOrResolveEntry(table.ResolvedEntries, (int)(memory.Addend / pointerSize), () => ResolveMethodEntry(table.OwnerMethod, (int)(memory.Addend / pointerSize))),

                _ => null,
            };

            if (resolved == null)
                continue;

            // Wrappers are not unique objects, so compare what they contain, not references
            if (!DescribesSameThing(destination.Type, resolved))
                destination.Type = resolved;

            // The address read is meaningless in managed, so replace it
            instruction.SetOperand(1, resolved);
            changed = true;
        }

        return changed;
    }

    private static bool DescribesSameThing(TypeAnalysisContext? existing, TypeAnalysisContext candidate) =>
        (existing, candidate) switch
        {
            (RuntimeClassTypeAnalysisContext a, RuntimeClassTypeAnalysisContext b) => ReferenceEquals(a.RepresentedType, b.RepresentedType),
            (RgctxTableTypeAnalysisContext a, RgctxTableTypeAnalysisContext b) => ReferenceEquals(a.OwnerType, b.OwnerType),
            (MethodRgctxTableTypeAnalysisContext a, MethodRgctxTableTypeAnalysisContext b) => ReferenceEquals(a.OwnerMethod, b.OwnerMethod),
            _ => ReferenceEquals(existing, candidate),
        };

    private static TypeAnalysisContext? GetOrResolveEntry(Dictionary<int, TypeAnalysisContext?> cache, int index, System.Func<TypeAnalysisContext?> resolve)
    {
        if (cache.TryGetValue(index, out var cached))
            return cached;

        return cache[index] = resolve();
    }

    internal static TypeAnalysisContext? ResolveTypeEntry(TypeAnalysisContext instance, int index)
    {
        var definition = (instance as GenericInstanceTypeAnalysisContext)?.GenericType ?? instance;

        if (definition.Definition is not { } typeDefinition)
            return null;

        var typeArguments = (instance as GenericInstanceTypeAnalysisContext)?.GenericArguments
            ?? (IReadOnlyList<TypeAnalysisContext>)definition.GenericParameters;

        return ResolveEntry(typeDefinition.RgctXs, index, typeArguments, [], instance.AppContext);
    }

    // Only a generic method (or one on a generic type) gets a per-method rgctx table
    private static bool HasMethodRgctx(MethodAnalysisContext method) => method switch
    {
        ConcreteGenericMethodAnalysisContext concrete => concrete.MethodGenericParameters.Count > 0,
        _ => method.GenericParameters.Count > 0 || method.DeclaringType?.GenericParameters.Count > 0,
    };

    internal static TypeAnalysisContext? ResolveMethodEntry(MethodAnalysisContext owner, int index)
    {
        // an uninflated definition is shared generic code, so its own parameters stand in for the arguments
        if (owner is not ConcreteGenericMethodAnalysisContext concrete)
        {
            return owner.Definition is not { } ownDefinition
                ? null
                : ResolveEntry(ownDefinition.RgctXs, index, owner.DeclaringType?.GenericParameters ?? [], owner.GenericParameters, owner.AppContext);
        }

        if (concrete.IsPartialInstantiation || concrete.BaseMethodContext.Definition is not { } definition)
            return null;

        return ResolveEntry(definition.RgctXs, index, concrete.TypeGenericParameters, concrete.MethodGenericParameters, concrete.AppContext);
    }

    private static TypeAnalysisContext? ResolveEntry(Il2CppRGCTXDefinition[] entries, int index, IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments, ApplicationAnalysisContext appContext)
    {
        if (index < 0 || index >= entries.Length)
            return null;

        var entry = entries[index];

        // malformed/exotic metadata can make any of the lookups or inflations below throw, treat that as unresolvable
        try
        {
            switch (entry.type)
            {
                case Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CLASS or Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_TYPE:
                {
                    var inflated = GenericInstantiation.Instantiate(appContext.ResolveIl2CppType(entry.Type), typeArguments, methodArguments);
                    return entry.type == Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CLASS
                        ? new RuntimeClassTypeAnalysisContext(inflated, inflated.DeclaringAssembly)
                        : new RuntimeTypeMetadataAnalysisContext(inflated, inflated.DeclaringAssembly);
                }

                case Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_METHOD:
                {
                    var spec = entry.MethodSpec;

                    if (spec.MethodDefinition is not { } baseDefinition
                        || appContext.ResolveContextForMethod(baseDefinition) is not { DeclaringType: { } declaringType } baseContext)
                        return null;

                    var specTypeArguments = InflateAll(spec.GenericClassParams, typeArguments, methodArguments, appContext);
                    var specMethodArguments = InflateAll(spec.GenericMethodParams, typeArguments, methodArguments, appContext);

                    var inflatedMethod = specTypeArguments.Length == 0 && specMethodArguments.Length == 0
                        ? baseContext
                        : RuntimeGenericMethodResolution.Resolve(baseContext, specTypeArguments, specMethodArguments)
                            ?? new ConcreteGenericMethodAnalysisContext(baseContext, specTypeArguments, specMethodArguments);

                    return new RuntimeMethodInfoAnalysisContext(inflatedMethod, declaringType.DeclaringAssembly);
                }

                case Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CONSTRAINED:
                {
                    var constrainedType = GenericInstantiation.Instantiate(appContext.ResolveIl2CppType(entry.Type), typeArguments, methodArguments);
                    var encoded = unchecked((uint)entry.MethodIndex);
                    var usageKind = (MetadataUsageType)(encoded >> 29);
                    var rawIndex = (int)(encoded & 0x1FFFFFFFu);
                    MethodAnalysisContext? ifaceOrBaseMethod = null;
                    if (usageKind == MetadataUsageType.MethodDef && rawIndex >= 0 && rawIndex < appContext.LibCpp2IlContext.Metadata.methodDefs.Length)
                    {
                        var md = appContext.LibCpp2IlContext.Metadata.methodDefs[rawIndex];
                        ifaceOrBaseMethod = appContext.ResolveContextForMethod(md);
                    }
                    else if (usageKind == MetadataUsageType.MethodRef)
                    {
                        var spec = appContext.LibCpp2IlContext.Metadata.GetMethodSpec(rawIndex);
                        if (spec.MethodDefinition is { } baseDef && appContext.ResolveContextForMethod(baseDef) is { } bc)
                        {
                            var st = InflateAll(spec.GenericClassParams, typeArguments, methodArguments, appContext);
                            var sm = InflateAll(spec.GenericMethodParams, typeArguments, methodArguments, appContext);
                            ifaceOrBaseMethod = st.Length == 0 && sm.Length == 0
                                ? bc
                                : RuntimeGenericMethodResolution.Resolve(bc, st, sm)
                                    ?? new ConcreteGenericMethodAnalysisContext(bc, st, sm);
                        }
                    }
                    if (ifaceOrBaseMethod == null) return null;
                    var resolvedConstrained = ResolveConstrainedMethod(constrainedType, ifaceOrBaseMethod) ?? ifaceOrBaseMethod;
                    return new RuntimeMethodInfoAnalysisContext(resolvedConstrained, constrainedType.DeclaringAssembly);
                }

                default:
                    return null;
            }
        }
        catch
        {
            return null;
        }
    }

    private static MethodAnalysisContext? ResolveConstrainedMethod(TypeAnalysisContext constrainedType, MethodAnalysisContext ifaceMethod)
    {
        var baseDecl = constrainedType is GenericInstanceTypeAnalysisContext git ? git.GenericType : constrainedType;
        var typeArgs = constrainedType is GenericInstanceTypeAnalysisContext git2 ? git2.GenericArguments : [];
        var methodArgs = ifaceMethod is ConcreteGenericMethodAnalysisContext cgm ? cgm.MethodGenericParameters : [];
        var candidates = baseDecl.Methods.Where(m => !m.IsStatic
            && (m.Name == ifaceMethod.Name || m.Name.EndsWith("." + ifaceMethod.Name, System.StringComparison.Ordinal))
            && m.Parameters.Count == ifaceMethod.Parameters.Count
            && m.GenericParameters.Count == methodArgs.Count).ToList();
        if (candidates.Count == 1)
        {
            var m = candidates[0];
            return typeArgs.Count == 0 && methodArgs.Count == 0
                ? m
                : RuntimeGenericMethodResolution.Resolve(m, typeArgs.ToArray(), methodArgs.ToArray(), allowValueTypeReceiver: constrainedType.IsValueType)
                    ?? new ConcreteGenericMethodAnalysisContext(m, typeArgs.ToArray(), methodArgs.ToArray());
        }
        return null;
    }

    private static TypeAnalysisContext[] InflateAll(Il2CppType[] types, IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments, ApplicationAnalysisContext appContext)
    {
        var result = new TypeAnalysisContext[types.Length];

        for (var i = 0; i < types.Length; i++)
        {
            result[i] = GenericInstantiation.Instantiate(appContext.ResolveIl2CppType(types[i]), typeArguments, methodArguments);
        }

        return result;
    }
}
