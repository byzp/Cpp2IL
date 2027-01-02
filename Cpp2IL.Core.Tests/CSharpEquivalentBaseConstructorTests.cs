using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Cloning;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Collections;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpEquivalentBaseConstructorTests
{
    private const string Source = """
        public static class Records {
            public static int Trace;
            public static object Published;
            public static System.Exception Failure, DependencyFailure;
        }
        public class Dependency {
            static Dependency() {
                Records.Trace = Records.Trace * 10 + 1;
                if (Records.DependencyFailure != null) throw Records.DependencyFailure;
            }
        }
        public class Base {
            public int Value;
            public object Payload;
            public Base(int value, object payload) {
                System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof(Dependency).TypeHandle);
                Records.Trace = Records.Trace * 10 + 2;
                Value = value; Payload = payload; Records.Published = this;
                if (Records.Failure != null) throw Records.Failure;
                Records.Trace = Records.Trace * 10 + 3;
            }
        }
        public class Derived : Base { public Derived(int number, object item) : base(number, item) {} }
        """;

    [TestCase("success", false)]
    [TestCase("constructor failure", false)]
    [TestCase("dependency failure", false)]
    [TestCase("success", true)]
    [TestCase("constructor failure", true)]
    [TestCase("dependency failure", true)]
    public void CompleteBodyDelegationRetainsInitializationPublicationReferencesAndFailures(string mode, bool hoistedInitialization)
        => VerifyDelegation(mode, hoistedInitialization, missingAncestorCall: false);

    [TestCase("success", false)]
    [TestCase("constructor failure", false)]
    [TestCase("dependency failure", false)]
    [TestCase("success", true)]
    [TestCase("constructor failure", true)]
    [TestCase("dependency failure", true)]
    public void AnInlinedTrivialAncestorRetainsTheCompleteParameterizedBaseEffects(string mode, bool hoistedInitialization)
        => VerifyDelegation(mode, hoistedInitialization, missingAncestorCall: true);

    private static void VerifyDelegation(string mode, bool hoistedInitialization, bool missingAncestorCall)
    {
        var (module, original, target) = Fixture(hoistedInitialization, missingAncestorCall);
        var raw = Image(module);
        var targetBody = Body(target);
        Assert.That(CSharpEquivalentBaseConstructors.Equivalent(original, target), Is.True, Body(original) + "\nBASE\n" + targetBody);
        var report = new List<string>(); CSharpEquivalentBaseConstructors.Restore([module], report);
        Assert.That(report, Has.Count.EqualTo(1)); Assert.That(Body(target), Is.EqualTo(targetBody));
        Assert.That(original.CilMethodBody!.Instructions.Count, Is.EqualTo(5));
        CSharpEquivalentBaseConstructors.Restore([module], report); Assert.That(report, Has.Count.EqualTo(1));
        var restored = Image(module); var rebuilt = Recompile(module);
        var payload = new object(); var marker = new InvalidOperationException("constructor"); var dependencyMarker = new ArgumentException("dependency");
        var results = new List<(int Trace, int Value, object? Payload, bool SameReceiver, Type? Failure, Exception? Inner)>();
        foreach (var image in new[] { raw, restored, rebuilt })
        {
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                var assembly = loader.LoadFromStream(new MemoryStream(image)); var type = assembly.GetType("Derived")!;
                var records = assembly.GetType("Records")!;
                records.GetField("Failure")!.SetValue(null, mode == "constructor failure" ? marker : null);
                records.GetField("DependencyFailure")!.SetValue(null, mode == "dependency failure" ? dependencyMarker : null);
                var instance = RuntimeHelpers.GetUninitializedObject(type);
                Exception? error = null;
                for (var repeat = 0; repeat < 2; repeat++)
                {
                    try { type.GetConstructors().Single().Invoke(instance, BindingFlags.Default, null, [13 + repeat, payload], null); }
                    catch (TargetInvocationException failure) { error = failure.InnerException; }
                    results.Add(((int)records.GetField("Trace")!.GetValue(null)!, (int)type.GetField("Value")!.GetValue(instance)!,
                        type.GetField("Payload")!.GetValue(instance), ReferenceEquals(records.GetField("Published")!.GetValue(null), instance),
                        error?.GetType(), error is TypeInitializationException ? error.InnerException : error));
                }
            }
            finally { loader.Unload(); }
        }
        Assert.That(results.Skip(2).Take(2), Is.EqualTo(results.Take(2)));
        Assert.That(results.Skip(4), Is.EqualTo(results.Take(2)));
        Assert.That(results[0].Trace, Is.EqualTo(mode == "dependency failure" ? 1 : mode == "constructor failure" ? 12 : 123));
        Assert.That(results[0].Value, Is.EqualTo(mode == "dependency failure" ? 0 : 13));
        if (mode != "dependency failure") { Assert.That(results[0].Payload, Is.SameAs(payload)); Assert.That(results[0].SameReceiver, Is.True); }
        if (mode != "success") Assert.That(results[0].Inner, Is.SameAs<Exception>(mode == "constructor failure" ? marker : dependencyMarker));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NullReceiverRetainsInitializationAndWritesBeforeTheFirstFieldFault(bool missingAncestorCall)
    {
        var (module, _, _) = Fixture(missingAncestorCall: missingAncestorCall); var raw = Image(module);
        CSharpEquivalentBaseConstructors.Restore([module], []);
        foreach (var bytes in new[] { raw, Image(module), Recompile(module) })
        {
            var executable = ModuleDefinition.FromBytes(bytes); var records = executable.GetAllTypes().Single(type => type.Name == "Records");
            var constructor = executable.GetAllTypes().Single(type => type.Name == "Derived").Methods.Single(method => method.Name == ".ctor");
            var probe = new MethodDefinition("NullReceiverProbe", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
                AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(executable.CorLibTypeFactory.Void));
            records.Methods.Add(probe); probe.CilMethodBody = new CilMethodBody();
            probe.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull); probe.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 13);
            probe.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull); probe.CilMethodBody.Instructions.Add(CilOpCodes.Call, constructor); probe.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                var assembly = loader.LoadFromStream(new MemoryStream(Image(executable))); var type = assembly.GetType("Records")!;
                var failure = Assert.Throws<TargetInvocationException>(() => type.GetMethod("NullReceiverProbe")!.Invoke(null, null));
                Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
                Assert.That(type.GetField("Trace")!.GetValue(null), Is.EqualTo(12)); Assert.That(type.GetField("Published")!.GetValue(null), Is.Null);
            }
            finally { loader.Unload(); }
        }
    }

    [TestCase("effect")]
    [TestCase("branch")]
    [TestCase("private")]
    [TestCase("class initializer")]
    [TestCase("init locals")]
    [TestCase("used local type")]
    [TestCase("macro local type")]
    [TestCase("synchronized")]
    [TestCase("caller inspection")]
    [TestCase("static field initialization")]
    [TestCase("virtual dispatch")]
    [TestCase("unknown class handle")]
    [TestCase("foreign field scope")]
    public void DifferentEffectsInitializationOrAccessCannotBeDelegated(string reason)
        => VerifyRefusal(reason, missingAncestorCall: false);

    [TestCase("effect")]
    [TestCase("branch")]
    [TestCase("private")]
    [TestCase("class initializer")]
    [TestCase("synchronized")]
    [TestCase("caller inspection")]
    [TestCase("static field initialization")]
    [TestCase("virtual dispatch")]
    [TestCase("foreign field scope")]
    public void AnInlinedAncestorDoesNotRelaxCompleteBodyOrContextProofs(string reason)
        => VerifyRefusal(reason, missingAncestorCall: true);

    private static void VerifyRefusal(string reason, bool missingAncestorCall)
    {
        var (module, derived, target) = Fixture(missingAncestorCall: missingAncestorCall);
        if (reason == "effect") derived.CilMethodBody!.Instructions.First(instruction => instruction.OpCode == CilOpCodes.Ldc_I4_2).OpCode = CilOpCodes.Ldc_I4_3;
        if (reason == "branch")
        {
            var branch = derived.CilMethodBody!.Instructions.First(instruction => instruction.OpCode == CilOpCodes.Brfalse_S);
            branch.Operand = derived.CilMethodBody.Instructions[^1].CreateLabel();
        }
        if (reason == "private") target.IsPrivate = true;
        if (reason == "class initializer")
        {
            var cctor = new MethodDefinition(".cctor", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Private | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
                AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); target.DeclaringType!.Methods.Add(cctor);
            cctor.CilMethodBody = new CilMethodBody(); cctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        if (reason == "init locals") derived.CilMethodBody!.InitializeLocals = !target.CilMethodBody!.InitializeLocals;
        if (reason == "used local type")
        {
            var a = new CilLocalVariable(module.CorLibTypeFactory.Int32); var b = new CilLocalVariable(module.CorLibTypeFactory.Int64);
            derived.CilMethodBody!.LocalVariables.Add(a); target.CilMethodBody!.LocalVariables.Add(b);
            foreach (var (method, local) in new[] { (derived, a), (target, b) })
            {
                method.CilMethodBody!.Instructions.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_0));
                method.CilMethodBody.Instructions.Insert(1, new CilInstruction(CilOpCodes.Stloc, local));
            }
        }
        if (reason == "macro local type")
            foreach (var (method, type) in new[] { (derived, module.CorLibTypeFactory.Int32), (target, module.CorLibTypeFactory.Int64) })
            {
                method.CilMethodBody!.LocalVariables[0].VariableType = type;
                method.CilMethodBody.Instructions.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_0));
                method.CilMethodBody.Instructions.Insert(1, new CilInstruction(CilOpCodes.Stloc_0));
            }
        if (reason == "synchronized") target.IsSynchronized = true;
        if (reason == "unknown class handle")
            foreach (var method in new[] { derived, target })
            {
                var token = method.CilMethodBody!.Instructions.First(instruction => instruction.OpCode == CilOpCodes.Ldtoken);
                token.OpCode = CilOpCodes.Ldnull; token.Operand = null;
            }
        if (reason == "foreign field scope")
        {
            var foreign = ModuleDefinition.FromBytes(Compile(Source)).GetAllTypes().Single(type => type.Name == "Records").Fields.Single(field => field.Name == "Trace");
            derived.CilMethodBody!.Instructions.First(instruction => instruction.Operand is IFieldDescriptor field && field.Name == "Trace").Operand = foreign;
        }
        if (reason is "caller inspection" or "static field initialization" or "virtual dispatch")
        {
            var records = module.GetAllTypes().Single(type => type.Name == "Records");
            var observe = new MethodDefinition(reason == "static field initialization" ? ".cctor" : "Observe",
                AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
                AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            records.Methods.Add(observe); observe.CilMethodBody = new CilMethodBody();
            var inspection = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Reflection", "MethodBase");
            observe.CilMethodBody.Instructions.Add(CilOpCodes.Call, inspection.CreateMemberReference("GetCurrentMethod",
                AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(inspection.ToTypeSignature(false))));
            observe.CilMethodBody.Instructions.Add(CilOpCodes.Pop); observe.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            if (reason != "static field initialization")
                foreach (var method in new[] { derived, target })
                    method.CilMethodBody!.Instructions.Insert(0, new CilInstruction(reason == "virtual dispatch" ? CilOpCodes.Callvirt : CilOpCodes.Call, observe));
            Assert.That(CSharpEquivalentBaseConstructors.Equivalent(derived, target), Is.True);
        }
        var before = Body(derived); CSharpEquivalentBaseConstructors.Restore([module], []);
        Assert.That(Body(derived), Is.EqualTo(before));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void UncomputedBranchAndSwitchTargetsMustIdentifyTheSameInstruction(bool useSwitch)
    {
        var (_, derived, target) = Fixture();
        var opcode = useSwitch ? CilOpCodes.Switch : CilOpCodes.Br;
        foreach (var method in new[] { derived, target })
        {
            var body = new CilMethodBody(); method.CilMethodBody = body;
            body.Instructions.Add(CilOpCodes.Nop); body.Instructions.Add(CilOpCodes.Nop); body.Instructions.Add(CilOpCodes.Ret);
            var label = body.Instructions[ReferenceEquals(method, target) ? 2 : 1].CreateLabel();
            body.Instructions.Insert(0, new CilInstruction(opcode, useSwitch ? new ICilLabel[] { label } : label));
        }
        Assert.That(CSharpEquivalentBaseConstructors.Equivalent(derived, target), Is.False);
        var left = derived.CilMethodBody!; var right = target.CilMethodBody!;
        left.Instructions[0].Operand = useSwitch ? new ICilLabel[] { left.Instructions[^1].CreateLabel() } : left.Instructions[^1].CreateLabel();
        Assert.That(CSharpEquivalentBaseConstructors.Equivalent(derived, target), Is.True);
    }

    private static (ModuleDefinition Module, MethodDefinition Derived, MethodDefinition Base) Fixture(bool hoistedInitialization = false,
        bool missingAncestorCall = false)
    {
        var module = ModuleDefinition.FromBytes(Compile(Source));
        // The compiler-only scaffold attribute is absent from recovered input.
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName
            == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray()) module.CustomAttributes.Remove(attribute);
        var parent = module.GetAllTypes().Single(type => type.Name == "Base");
        var owner = module.GetAllTypes().Single(type => type.Name == "Derived");
        var target = parent.Methods.Single(method => method.Name == ".ctor"); var derived = owner.Methods.Single(method => method.Name == ".ctor");
        // Recovery emits the RuntimeTypeHandle directly, without reflection.
        foreach (var instruction in target.CilMethodBody!.Instructions.Where(instruction => instruction.Operand is IMethodDescriptor method
            && method.DeclaringType?.FullName == "System.Type" && method.Name?.ToString() is "GetTypeFromHandle" or "get_TypeHandle").ToArray())
            target.CilMethodBody.Instructions.Remove(instruction);
        if (missingAncestorCall)
        {
            var instructions = target.CilMethodBody.Instructions;
            var call = instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call
                && instruction.Operand is IMethodDescriptor { DeclaringType.FullName: "System.Object", Name: var name } && name == ".ctor");
            var index = instructions.IndexOf(call);
            Assert.That(instructions[index - 1].OpCode, Is.EqualTo(CilOpCodes.Ldarg_0));
            instructions.RemoveAt(index); instructions.RemoveAt(index - 1);
        }
        if (hoistedInitialization)
        {
            var instructions = target.CilMethodBody.Instructions;
            var token = instructions.First(instruction => instruction.OpCode == CilOpCodes.Ldtoken);
            var index = instructions.IndexOf(token); var initialize = instructions[index + 1]; var continuation = instructions[index + 2];
            instructions.Remove(token); instructions.Remove(initialize);
            instructions.Insert(index, new CilInstruction(CilOpCodes.Br, token.CreateLabel()));
            instructions.Add(token); instructions.Add(initialize); instructions.Add(CilOpCodes.Br, continuation.CreateLabel());
            Assert.That(instructions[^1].OpCode, Is.EqualTo(CilOpCodes.Br));
        }
        target.CilMethodBody.Instructions.CalculateOffsets();
        var cloner = new MemberCloner(module); cloner.Include(target); var copy = cloner.Clone().GetClonedMember(target);
        var copiedBody = copy.CilMethodBody; copy.CilMethodBody = null; derived.CilMethodBody = copiedBody;
        foreach (var instruction in derived.CilMethodBody!.Instructions)
            if (instruction.Operand is Parameter parameter) instruction.Operand = derived.Parameters.GetBySignatureIndex(parameter.MethodSignatureIndex);
        // The original native recovery carries unused receiver-typed locals.
        target.CilMethodBody!.LocalVariables.Add(new CilLocalVariable(parent.ToTypeSignature(false)));
        derived.CilMethodBody.LocalVariables.Add(new CilLocalVariable(owner.ToTypeSignature(false)));
        return (module, derived, target);
    }

    private static string Body(MethodDefinition method) => string.Join("\n", method.CilMethodBody!.Instructions.Select(instruction => instruction.ToString()));
    private static byte[] Image(ModuleDefinition module) { using var output = new MemoryStream(); module.Write(output); return output.ToArray(); }
    private static byte[] Recompile(ModuleDefinition module)
    {
        var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        using var pe = new PEFile(module.Name!, new MemoryStream(Image(module)));
        var source = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsString();
        return Compile(source);
    }
    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("EquivalentCtor" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }
}
