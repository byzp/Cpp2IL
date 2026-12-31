using System;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Analysis;

// A complete two-query predicate can dispatch a zero-argument internal call
// while RCX still contains its unused MethodInfo. Keep both queries and errors.
internal static class NativeCachedPredicateInputs
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, bool>> Cache = new();
    private static readonly int[] Pattern = (
        "48 83 ec 28 48 8b 05 ?? ?? ?? ?? 48 85 c0 75 18 " +
        "48 8d 0d ?? ?? ?? ?? e8 ?? ?? ?? ?? 48 85 c0 74 46 48 89 05 ?? ?? ?? ?? " +
        "ff d0 83 f8 ?? 75 07 b0 01 48 83 c4 28 c3 " +
        "48 8b 05 ?? ?? ?? ?? 48 85 c0 75 18 48 8d 0d ?? ?? ?? ?? e8 ?? ?? ?? ?? " +
        "48 85 c0 74 2b 48 89 05 ?? ?? ?? ?? ff d0 83 f8 ?? 0f 94 c0 48 83 c4 28 c3 " +
        "48 8d 0d ?? ?? ?? ?? e8 ?? ?? ?? ?? 48 8b c8 33 d2 e8 ?? ?? ?? ?? cc " +
        "48 8d 0d ?? ?? ?? ?? e8 ?? ?? ?? ?? 48 8b c8 33 d2 e8 ?? ?? ?? ?? cc")
        .Split(' ').Select(value => value == "??" ? -1 : Convert.ToInt32(value, 16)).ToArray();

    internal static bool DoesNotReadMethodInfo(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not PE { is32Bit: false } pe) return false;
        return Cache.GetValue(app, _ => new()).GetOrAdd(address, value =>
        {
            if (pe.GetRuntimeFunctionRange(value) is not { } range || range.Start != value || range.End - value != (ulong)Pattern.Length
                || !pe.IsExceptionHandlerFree(value) || !pe.TryReadReadOnlyExecutableBytes(value, Pattern.Length, out var body)) return false;
            return MatchBody(body, value, app.GetOrCreateKeyFunctionAddresses().InternalCalls_Resolve, name =>
            {
                var text = ThrowHelperRecovery.ReadReadOnlyCStringAtVirtualAddress(app, name, 1024);
                if (text == null || KeyFunctionRecovery.ResolveInternalCallName(app, text) is not { } target) return false;
                return target.IsStatic && target.Parameters.Count == 0 && target.GenericParameters.Count == 0
                    && target.DeclaringType is { GenericParameters.Count: 0 } owner
                    && (target.ImplAttributes & MethodImplAttributes.InternalCall) != 0
                    && NativeScalarValueLayout.Width(target.ReturnType) == 4
                    && text == owner.FullName + "::" + target.Name + "()";
            });
        });
    }

    internal static bool MatchBody(byte[] body, ulong address, ulong resolver, Func<ulong, bool> zeroArgumentGetter)
    {
        if (body.Length != Pattern.Length || resolver == 0) return false;
        for (var index = 0; index < Pattern.Length; index++)
            if (Pattern[index] >= 0 && body[index] != Pattern[index]) return false;
        ulong Relative(int displacement, int next) => unchecked(address + (ulong)next + (ulong)(long)BitConverter.ToInt32(body, displacement));
        var cache = Relative(7, 11); var name = Relative(19, 23);
        return cache != 0 && name != 0 && cache != name
            && Relative(36, 40) == cache && Relative(57, 61) == cache && Relative(86, 90) == cache
            && Relative(69, 73) == name && Relative(106, 110) == name && Relative(129, 133) == name
            && Relative(24, 28) == resolver && Relative(74, 78) == resolver
            && Relative(111, 115) == Relative(134, 138) && Relative(121, 125) == Relative(144, 148)
            && zeroArgumentGetter(name);
    }
}
