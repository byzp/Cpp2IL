using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.Metadata;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// MetadataCache::GetGenericMethodPointers first looks for the exact context,
// then GetSharedInst replaces reference arguments with System.Object. Its
// fully shared/value-type fallbacks need separate layout and ABI recovery.
internal static class RuntimeGenericMethodResolution
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Index> Indices = new();

    internal static MethodAnalysisContext? Resolve(MethodAnalysisContext definition,
        TypeAnalysisContext[] typeArguments, TypeAnalysisContext[] methodArguments, bool allowValueTypeReceiver = false)
    {
        var app = definition.AppContext;
        if (!app.HasFinishedInitializing || definition.Definition == null || definition.DeclaringType == null
            || definition.DeclaringType.GenericParameters.Count != typeArguments.Length
            || definition.GenericParameters.Count != methodArguments.Length
            || typeArguments.Concat(methodArguments).Any(type => !ReferenceEquals(type.AppContext, app) || !Closed(type))) return null;
        var index = Indices.GetValue(app, context => new Index(context));
        return index.Resolve(definition, typeArguments, methodArguments, allowValueTypeReceiver);
    }

    private sealed class Index
    {
        private readonly Dictionary<Il2CppMethodDefinition, List<ConcreteGenericMethodAnalysisContext>> methods = [];
        private readonly HashSet<Il2CppMethodDefinition> incomplete = [];
        private readonly Dictionary<Il2CppMethodDefinition, List<ConcreteGenericMethodAnalysisContext>> shared = [];

        internal Index(ApplicationAnalysisContext app)
        {
            // Include zero pointers and duplicate rows. An exact registration
            // blocks the fallback even when its code is unavailable; conflicting
            // registrations must never become a different specialization.
            foreach (var pair in app.Binary.ConcreteGenericMethods)
            foreach (var registration in pair.Value)
            {
                if (!app.ConcreteGenericMethodsByRef.TryGetValue(registration, out var method)
                    || !ReferenceEquals(method.MethodRef, registration))
                { incomplete.Add(pair.Key); continue; }
                if (!methods.TryGetValue(pair.Key, out var bucket)) methods[pair.Key] = bucket = [];
                bucket.Add(method);
            }
        }

        internal MethodAnalysisContext? Resolve(MethodAnalysisContext definition, TypeAnalysisContext[] types, TypeAnalysisContext[] arguments, bool allowValueTypeReceiver = false)
        {
            var key = definition.Definition!;
            if (incomplete.Contains(key) || !methods.TryGetValue(key, out var bucket)) return null;
            var exact = Matches(bucket, types, arguments);
            if (exact.Count != 0) return Unique(exact);
            var app = definition.AppContext;
            if (app.MetadataVersion is < 29 or > 31.1f || app.Binary is not PE { is32Bit: false }
                || app.InstructionSet is not X86InstructionSet
                || (!allowValueTypeReceiver && definition.DeclaringType!.IsValueType)
                || types.Length + arguments.Length == 0) return null;
            var sharedTypes = types.Select(type => SharedType(type, app)).ToArray();
            var sharedArguments = arguments.Select(type => SharedType(type, app)).ToArray();
            if (SameArguments(types, sharedTypes) && SameArguments(arguments, sharedArguments)) return null;
            var referenceCode = Matches(bucket, sharedTypes, sharedArguments);
            if (Unique(referenceCode) is not { UnderlyingPointer: not 0, NativeEntryRegistration: { } entry }) return null;
            if (!definition.DeclaringType!.IsValueType && entry.AdjustorThunkPtr != 0) return null;
            lock (shared)
            {
                if (!shared.TryGetValue(key, out var results)) shared[key] = results = [];
                if (Matches(results, types, arguments).FirstOrDefault() is { } cached) return cached;
                var result = ConcreteGenericMethodAnalysisContext.WithNativeBody(definition, types.ToArray(), arguments.ToArray(), entry);
                results.Add(result);
                return result;
            }
        }

        private static List<ConcreteGenericMethodAnalysisContext> Matches(IEnumerable<ConcreteGenericMethodAnalysisContext> candidates,
            IReadOnlyList<TypeAnalysisContext> types, IReadOnlyList<TypeAnalysisContext> arguments)
            => candidates.Where(method => SameArguments(method.TypeGenericParameters, types)
                && SameArguments(method.MethodGenericParameters, arguments)).ToList();

        private static ConcreteGenericMethodAnalysisContext? Unique(List<ConcreteGenericMethodAnalysisContext> candidates)
            => candidates.Count == 0 || candidates.Any(method => method.UnderlyingPointer != candidates[0].UnderlyingPointer
                || method.NativeEntryRegistration?.AdjustorThunkPtr != candidates[0].NativeEntryRegistration?.AdjustorThunkPtr)
                ? null : candidates[0];
    }

    private static TypeAnalysisContext SharedType(TypeAnalysisContext type, ApplicationAnalysisContext app)
    {
        if (!type.IsValueType) return app.SystemTypes.SystemObjectType;
        if (type.IsEnumType && type.EnumUnderlyingType is { } underlying)
        {
            var canonicalName = underlying.FullName switch
            {
                "System.SByte" => "System.SByteEnum",
                "System.Byte" => "System.ByteEnum",
                "System.Int16" => "System.Int16Enum",
                "System.UInt16" => "System.UInt16Enum",
                "System.Int32" => "System.Int32Enum",
                "System.UInt32" => "System.UInt32Enum",
                "System.Int64" => "System.Int64Enum",
                "System.UInt64" => "System.UInt64Enum",
                _ => null,
            };
            if (canonicalName != null && app.AssembliesByName.TryGetValue("mscorlib", out var mscorlib)
                && mscorlib.GetTypeByFullName(canonicalName) is { } canonicalEnum)
                return canonicalEnum;
            return type;
        }
        if (type is GenericInstanceTypeAnalysisContext generic)
        {
            var mapped = generic.GenericArguments.Select(arg => SharedType(arg, app)).ToArray();
            if (!SameArguments(generic.GenericArguments, mapped))
                return generic.GenericType.MakeGenericInstanceType(mapped);
        }
        return type;
    }

    private static bool SameArguments(IReadOnlyList<TypeAnalysisContext> a, IReadOnlyList<TypeAnalysisContext> b)
        => a.Count == b.Count && a.Zip(b, SameType).All(equal => equal);

    private static bool SameType(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        if (ReferenceEquals(a, b)) return true;
        return (a, b) switch
        {
            (GenericInstanceTypeAnalysisContext x, GenericInstanceTypeAnalysisContext y) => SameType(x.GenericType, y.GenericType)
                && SameArguments(x.GenericArguments, y.GenericArguments),
            (SzArrayTypeAnalysisContext x, SzArrayTypeAnalysisContext y) => SameType(x.ElementType, y.ElementType),
            (ArrayTypeAnalysisContext x, ArrayTypeAnalysisContext y) => x.Rank == y.Rank && SameType(x.ElementType, y.ElementType),
            _ => false,
        };
    }

    private static bool Closed(TypeAnalysisContext type) => type switch
    {
        GenericInstanceTypeAnalysisContext generic => generic.GenericType.GenericParameters.Count == generic.GenericArguments.Count
            && generic.GenericArguments.All(Closed),
        SzArrayTypeAnalysisContext array => Closed(array.ElementType),
        ArrayTypeAnalysisContext array => array.Rank > 0 && Closed(array.ElementType),
        ReferencedTypeAnalysisContext => false,
        _ => MetadataValueProof.IsClosedClassToken(type),
    };
}
