using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.ProjectDecompiler;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpPatternVariableScopeTests
{
    [TestCase(null)]
    [TestCase(typeof(object))]
    [TestCase(typeof(string))]
    public void CastLocalsAndCapturedReferencesSurviveGotoTargetsAndMutatingCallbacks(Type? argument)
    {
        var generic = argument != null;
        var code = """
            namespace ScopeCases {
                public sealed class ItemGENERIC CONSTRAINT {
                    public int Key;
                    public TOKEN Token;
                    public bool Compare(object input, System.Func<object, bool> observe, int expected) {
                        ItemGENERIC other;
                        object saved;
                        if (input != null) {
                            if (input == null) throw null;
                            other = input as ItemGENERIC;
                            if (other != null) {
                                if (other == this) goto Accept;
                                long capturedKey = (long)(uint)other.Key & 0xFFFFFFFFL;
                                ulong left = (uint)Key;
                                ulong right = (uint)capturedKey;
                                if (left == right) {
                                    saved = other.Token;
                                    if (object.ReferenceEquals(Token, saved)) goto Next;
                                    if (Token != null && saved != null) {
                                        bool observed = observe(other);
                                        ulong first = observed ? 1UL : 0UL;
                                        ulong second = observed ? 1UL : 0UL;
                                        if ((byte)(first & second) != 0L) goto Next;
                                    }
                                }
                            }
                        }
                        goto Reject;
                    Next:
                        long currentKey = (long)other.Key & 0xFFFFFFFFL;
                        ulong actual = (uint)currentKey;
                        ulong wanted = (uint)expected;
                        if (actual == wanted && object.ReferenceEquals(saved, other.Token)) goto Accept;
                        goto Reject;
                    Accept:
                        return true;
                    Reject:
                        return false;
                    }
                }
            }
            """.Replace("GENERIC", generic ? "<T>" : "").Replace("CONSTRAINT", generic ? "where T : class" : "")
                .Replace("TOKEN", generic ? "T" : "object");
        var original = Compile(code, "ScopeOriginal" + Guid.NewGuid().ToString("N"));
        var source = Decompile(original, false);
        var rebuilt = Compile(source, "ScopeRebuilt" + Guid.NewGuid().ToString("N"));
        var legacy = Decompile(original, true);
        Assert.That(Compilation(legacy, "ScopeLegacy").GetDiagnostics().Any(error => error.Id == "CS0103"), Is.True, legacy);
        var shared = Token(1); var distinct = Token(2); var changed = Token(3);
        var marker = new ApplicationException("callback marker");
        var outcomes = new List<(bool? Result, Type? Failure, bool SameMarker, int Calls, int Key, object? Token)>();
        foreach (var image in new[] { original, rebuilt })
        {
            var assembly = System.Reflection.Assembly.Load(image);
            var type = assembly.GetType(generic ? "ScopeCases.Item`1" : "ScopeCases.Item", true)!;
            if (generic) type = type.MakeGenericType(argument!);
            var key = type.GetField("Key")!; var token = type.GetField("Token")!; var compare = type.GetMethod("Compare")!;
            foreach (var scenario in new[] { "null", "foreign", "self", "same token", "different key", "null token", "callback" })
            foreach (var mode in new[] { "true", "false", "change key", "change token", "throw", "null" })
            {
                var receiver = Activator.CreateInstance(type)!; key.SetValue(receiver, 7); token.SetValue(receiver, shared);
                var other = Activator.CreateInstance(type)!; key.SetValue(other, scenario == "different key" ? 8 : 7);
                token.SetValue(other, scenario == "same token" ? shared : scenario == "null token" ? null : distinct);
                object? input = scenario == "null" ? null : scenario == "foreign" ? new object() : scenario == "self" ? receiver : other;
                var calls = 0;
                Func<object, bool>? observe = mode == "null" ? null : value =>
                {
                    Assert.That(value, Is.SameAs(other)); calls++; GC.Collect(2, GCCollectionMode.Forced, true, true);
                    if (mode == "change key") key.SetValue(other, 9);
                    if (mode == "change token") token.SetValue(other, changed);
                    if (mode == "throw") throw marker;
                    return mode != "false";
                };
                bool? result = null; Exception? failure = null;
                try { result = (bool)compare.Invoke(receiver, [input, observe, scenario == "callback" && mode == "change key" ? 9 : 7])!; }
                catch (TargetInvocationException error) { failure = error.InnerException; }
                outcomes.Add((result, failure?.GetType(), ReferenceEquals(failure, marker), calls, (int)key.GetValue(other)!, token.GetValue(other)));
                var expectedToken = scenario == "callback" && mode == "change token" ? changed
                    : scenario == "same token" ? shared : scenario == "null token" ? null : distinct;
                Assert.That(token.GetValue(other), Is.SameAs(expectedToken));
                if (scenario is "null" or "foreign" or "different key" or "null token")
                { Assert.That(result, Is.False); Assert.That(failure, Is.Null); Assert.That(calls, Is.Zero); }
                if (scenario is "self" or "same token")
                { Assert.That(result, Is.True); Assert.That(failure, Is.Null); Assert.That(calls, Is.Zero); }
                if (scenario == "callback")
                {
                    Assert.That(calls, Is.EqualTo(mode == "null" ? 0 : 1));
                    if (mode == "throw") Assert.That(failure, Is.SameAs(marker));
                    else if (mode == "null") Assert.That(failure, Is.TypeOf<NullReferenceException>());
                    else { Assert.That(failure, Is.Null); Assert.That(result, Is.EqualTo(mode is "true" or "change key")); }
                }
            }
        }
        Assert.That(outcomes.Skip(42), Is.EqualTo(outcomes.Take(42)));

        object Token(int length) => argument == typeof(string) ? new string('v', length) : new object();
    }

    private static string Decompile(byte[] image, bool legacyPatterns)
    {
        using var pe = new PEFile("ScopeFixture.dll", new MemoryStream(image));
        var resolver = new UniversalAssemblyResolver("ScopeFixture.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        var settings = CsRecoveryOutputFormat.CreateDecompilerSettings();
        if (legacyPatterns) settings.PatternMatching = true;
        var exporter = (WholeProjectDecompiler)Activator.CreateInstance(typeof(CsRecoveryOutputFormat).GetNestedType("ScopedProjectDecompiler", BindingFlags.NonPublic)!,
            BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, null, [settings, resolver], null)!;
        var decompiler = (CSharpDecompiler)exporter.GetType().GetMethod("CreateDecompiler", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(exporter, [new DecompilerTypeSystem(pe, resolver, settings)])!;
        var handle = pe.Metadata.TypeDefinitions.Single(handle => pe.Metadata.GetString(pe.Metadata.GetTypeDefinition(handle).Namespace) == "ScopeCases");
        return decompiler.DecompileTypes([handle]).ToString();
    }

    private static CSharpCompilation Compilation(string source, string name)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(file => CSharpAssemblyAliases.Reference(Path.Combine(runtime, file)));
        return CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, optimizationLevel: OptimizationLevel.Release, allowUnsafe: true));
    }

    private static byte[] Compile(string source, string name)
    {
        using var output = new MemoryStream(); var result = Compilation(source, name).Emit(output);
        Assert.That(result.Success, Is.True, string.Join('\n', result.Diagnostics) + "\n" + source);
        return output.ToArray();
    }
}
