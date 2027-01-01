using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.ProjectDecompiler;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpPrivateFieldAccessTests
{
    [TestCase("success", false)]
    [TestCase("success", true)]
    [TestCase("null receiver", false)]
    [TestCase("null receiver", true)]
    [TestCase("null value", false)]
    [TestCase("null value", true)]
    [TestCase("receiver failure", false)]
    [TestCase("receiver failure", true)]
    [TestCase("argument failure", false)]
    [TestCase("argument failure", true)]
    [TestCase("mutation", false)]
    [TestCase("mutation", true)]
    [TestCase("hidden helpers", false)]
    [TestCase("hidden helpers", true)]
    public void ExactAccessorsPreserveReferencesSingleEvaluationAndStoreFaultTiming(string mode, bool store)
    {
        var (module, name) = Fixture(); var original = Image(module);
        var source = Decompile(original, false);
        Assert.That(Compilation(Decompile(original, true), name).GetDiagnostics().Any(error => error.Id == "CS0122"), Is.True);
        var rebuilt = Compile(source, name);
        var initial = new object(); var input = mode == "null value" ? null : new object(); var replacement = new object();
        var marker = new ApplicationException("field evaluation");
        var outcomes = new List<(object? Result, object? Field, int Events, Type? Failure, bool SameMarker)>();
        foreach (var image in new[] { original, rebuilt })
        {
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                var assembly = loader.LoadFromStream(new MemoryStream(image)); var holder = assembly.GetType("Holder")!;
                var state = assembly.GetType("State")!; var caller = assembly.GetType("Caller")!;
                var instance = Activator.CreateInstance(mode == "hidden helpers" ? assembly.GetType("Derived")! : holder)!;
                var field = holder.GetField("Value", BindingFlags.Instance | BindingFlags.NonPublic)!;
                field.SetValue(instance, initial);
                state.GetField("Receiver")!.SetValue(null, mode == "null receiver" ? null : instance);
                state.GetField("Input")!.SetValue(null, input); state.GetField("Replacement")!.SetValue(null, replacement);
                state.GetField("Mode")!.SetValue(null, mode); state.GetField("Failure")!.SetValue(null, marker);
                object? result = null; Exception? failure = null;
                try { result = caller.GetMethod((store ? "Write" : "Read") + (mode == "hidden helpers" ? "Derived" : ""))!.Invoke(null, null); }
                catch (TargetInvocationException error) { failure = error.InnerException; }
                var events = (int)state.GetField("Events")!.GetValue(null)!;
                outcomes.Add((result, field.GetValue(instance), events, failure?.GetType(), ReferenceEquals(failure, marker)));
                Assert.That(events, Is.EqualTo(mode == "receiver failure" || !store ? 1 : 12));
                if (mode == "receiver failure" || store && mode == "argument failure") Assert.That(failure, Is.SameAs(marker));
                else if (mode == "null receiver") Assert.That(failure, Is.TypeOf<NullReferenceException>());
                else
                {
                    Assert.That(failure, Is.Null);
                    Assert.That(result, Is.SameAs(store ? input : mode == "mutation" ? replacement : initial));
                }
                Assert.That(field.GetValue(instance), Is.SameAs(failure == null && store ? input : mode == "mutation" ? replacement : initial));
            }
            finally { loader.Unload(); }
        }
        Assert.That(outcomes[1], Is.EqualTo(outcomes[0]));
    }

    [TestCase("read effect")]
    [TestCase("read wrong field")]
    [TestCase("address wrong field")]
    [TestCase("address effect")]
    [TestCase("missing address")]
    public void UnsupportedStorageMethodsCannotReplaceTheOriginalField(string reason)
    {
        var (module, name) = Fixture(); var holder = module.GetAllTypes().Single(type => type.Name == "Holder");
        var copy = holder.Methods.Single(method => method.Name == "Cpp2IL_CopyPrivateStorage_04000001");
        var address = holder.Methods.Single(method => method.Name == "Cpp2IL_AddressPrivateStorage_04000001");
        var other = holder.Fields.Single(field => field.Name == "Other");
        if (reason == "missing address") holder.Methods.Remove(address);
        else
        {
            var selected = reason.StartsWith("read", StringComparison.Ordinal) ? copy : address;
            if (reason.EndsWith("wrong field", StringComparison.Ordinal)) selected.CilMethodBody!.Instructions[1].Operand = other;
            else
            {
                selected.CilMethodBody!.Instructions.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_1));
                selected.CilMethodBody.Instructions.Insert(1, new CilInstruction(CilOpCodes.Stsfld,
                    module.GetAllTypes().Single(type => type.Name == "State").Fields.Single(field => field.Name == "Events")));
            }
        }
        var source = Decompile(Image(module), false);
        var errors = Compilation(source, name).GetDiagnostics();
        Assert.That(errors.Any(error => error.Id == "CS0122"), Is.True, source);
    }

    private static (ModuleDefinition Module, string Name) Fixture()
    {
        var name = "PrivateFields" + Guid.NewGuid().ToString("N");
        var code = """
            [assembly: System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute("ASSEMBLY")]
            namespace System.Runtime.CompilerServices {
                [System.AttributeUsage(System.AttributeTargets.Assembly, AllowMultiple = true)]
                public sealed class IgnoresAccessChecksToAttribute : System.Attribute {
                    public IgnoresAccessChecksToAttribute(string assemblyName) { }
                }
            }
            public class Holder {
                public object Value, Other;
                public object Cpp2IL_CopyPrivateStorage_04000001() { return Value; }
                public ref object Cpp2IL_AddressPrivateStorage_04000001() { return ref Value; }
            }
            public class Derived : Holder {
                public new object Cpp2IL_CopyPrivateStorage_04000001() { throw new System.ApplicationException("hidden read"); }
                public new ref object Cpp2IL_AddressPrivateStorage_04000001() { throw new System.ApplicationException("hidden address"); }
            }
            public static class State {
                public static Holder Receiver;
                public static object Input, Replacement;
                public static string Mode;
                public static System.Exception Failure;
                public static int Events;
                public static Holder GetReceiver() {
                    Events = Events * 10 + 1;
                    if (Mode == "receiver failure") throw Failure;
                    if (Mode == "mutation") Receiver.Value = Replacement;
                    System.GC.Collect(2, System.GCCollectionMode.Forced, true, true);
                    return Receiver;
                }
                public static object GetArgument() {
                    Events = Events * 10 + 2;
                    System.GC.Collect(2, System.GCCollectionMode.Forced, true, true);
                    if (Mode == "argument failure") throw Failure;
                    return Input;
                }
                public static Derived GetDerived() { return (Derived)GetReceiver(); }
            }
            public static class Caller {
                public static object Read() { return State.GetReceiver().Value; }
                public static object Write() { return State.GetReceiver().Value = State.GetArgument(); }
                public static object ReadDerived() { return State.GetDerived().Value; }
                public static object WriteDerived() { return State.GetDerived().Value = State.GetArgument(); }
            }
            """.Replace("ASSEMBLY", name);
        var module = ModuleDefinition.FromBytes(Compile(code, name));
        foreach (var attribute in module.CustomAttributes.Where(attribute =>
                     attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        module.GetAllTypes().Single(type => type.Name == "Holder").Fields.Single(field => field.Name == "Value").IsPrivate = true;
        return (module, name);
    }

    private static string Decompile(byte[] image, bool legacy)
    {
        using var pe = new PEFile("PrivateFields.dll", new MemoryStream(image));
        var resolver = new UniversalAssemblyResolver("PrivateFields.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        var settings = CsRecoveryOutputFormat.CreateDecompilerSettings();
        settings.FileScopedNamespaces = false;
        var exporter = (WholeProjectDecompiler)Activator.CreateInstance(typeof(CsRecoveryOutputFormat).GetNestedType("ScopedProjectDecompiler", BindingFlags.NonPublic)!,
            BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, null, [settings, resolver], null)!;
        var decompiler = (CSharpDecompiler)exporter.GetType().GetMethod("CreateDecompiler", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(exporter, [new DecompilerTypeSystem(pe, resolver, settings)])!;
        if (legacy)
            foreach (var transform in decompiler.AstTransforms.OfType<RecoveredPrivateFieldAccess>().ToArray()) decompiler.AstTransforms.Remove(transform);
        return decompiler.DecompileWholeModuleAsString();
    }

    private static CSharpCompilation Compilation(string source, string name)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        return CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)], new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(file => CSharpAssemblyAliases.Reference(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, optimizationLevel: OptimizationLevel.Release, allowUnsafe: true));
    }

    private static byte[] Compile(string source, string name)
    {
        using var output = new MemoryStream(); var result = Compilation(source, name).Emit(output);
        Assert.That(result.Success, Is.True, string.Join('\n', result.Diagnostics) + "\n" + source); return output.ToArray();
    }

    private static byte[] Image(ModuleDefinition module)
    {
        using var output = new MemoryStream(); module.Write(output); return output.ToArray();
    }
}
