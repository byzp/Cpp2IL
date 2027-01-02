using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using AssemblyReference = AsmResolver.DotNet.AssemblyReference;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ObjectAllocationRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void UninitializedAllocationNeverInvokesAnExistingInstanceConstructor(bool parameterless, bool throws)
    {
        var fixture = new Fixture(app, parameterless, throws);
        var context = fixture.Context([fixture.Allocation(), fixture.Return()]);
        foreach (var assembly in fixture.Compile(context, true))
        {
            var first = fixture.Run(assembly, 123)!; var second = fixture.Run(assembly, 456)!;
            Assert.That(first, Is.Not.Null.And.Not.SameAs(second));
            Assert.That(first.GetType().FullName, Is.EqualTo("Tests.Allocated"));
            Assert.That(fixture.Value(first), Is.Zero);
            Assert.That(fixture.Trace(assembly), Is.Zero);
        }
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void AllocationCompilesAgainstTheOriginalFrameworkDespiteAMisleadingModuleFactory(bool initializesClass, bool throws)
    {
        var fixture = new Fixture(app, false, throws);
        if (initializesClass) fixture.AddClassInitializer();
        var host = new AssemblyReference("System.Private.CoreLib", new Version(99, 0, 0, 0));
        fixture.Module.AssemblyReferences.Add(host);
        typeof(ModuleDefinition).GetProperty(nameof(ModuleDefinition.CorLibTypeFactory))!
            .SetValue(fixture.Module, new CorLibTypeFactory(host));
        var allocation = fixture.Allocation();
        allocation.NativeAllocatorInitializesClass = initializesClass;
        var context = fixture.Context([allocation, fixture.Return()]);
        foreach (var binary in fixture.Compile(context, true, originalFramework: true))
        {
            var first = fixture.Run(binary, 123)!;
            var second = fixture.Run(binary, 456)!;
            Assert.That(first, Is.Not.Null.And.Not.SameAs(second));
            Assert.That(first.GetType().FullName, Is.EqualTo("Tests.Allocated"));
            Assert.That(fixture.Value(first), Is.Zero);
            Assert.That(fixture.Trace(binary), Is.EqualTo(initializesClass ? 1 : 0));
        }
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void RuntimeCallsKeepTheirOriginalFrameworkAndInitializerFailureOrder(bool misleadingCore, bool throws)
    {
        var fixture = new Fixture(app, false, false);
        fixture.AddClassInitializer(throws);
        if (misleadingCore)
        {
            var host = new AssemblyReference("System.Private.CoreLib", new Version(99, 0, 0, 0));
            fixture.Module.AssemblyReferences.Add(host);
            typeof(ModuleDefinition).GetProperty(nameof(ModuleDefinition.CorLibTypeFactory))!
                .SetValue(fixture.Module, new CorLibTypeFactory(host));
        }
        var argument = new LocalVariable("argument", new Register(null, "argument"), app.SystemTypes.SystemInt32Type);
        var context = fixture.Context([
            new Instruction(0, OpCode.RunClassConstructor, fixture.Owner),
            new Instruction(1, OpCode.MemoryBarrier),
            new Instruction(2, OpCode.Call, fixture.Record, argument),
            fixture.Allocation(), fixture.Return()], argument);
        foreach (var binary in fixture.Compile(context, true, originalFramework: true))
        {
            if (throws)
            {
                var failure = Assert.Throws<TargetInvocationException>(() => fixture.Run(binary, 123));
                Assert.That(failure!.InnerException, Is.TypeOf<TypeInitializationException>());
                Assert.That(failure.InnerException!.InnerException, Is.TypeOf<InvalidOperationException>()
                    .With.Message.EqualTo("original static constructor failure"));
                Assert.That(fixture.Trace(binary), Is.EqualTo(1));
            }
            else
            {
                Assert.That(fixture.Value(fixture.Run(binary, 123)!), Is.Zero);
                Assert.That(fixture.Trace(binary), Is.EqualTo(12));
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OriginalFrameworkAllocationKeepsLateArgumentEffectsBeforeExceptionConstruction(bool misleadingCore)
    {
        var core = app.SystemTypes.SystemObjectType.GetExtraData<TypeDefinition>("AsmResolverType")!.DeclaringModule!;
        var exception = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ArgumentOutOfRangeException")!;
        var constructor = exception.Methods.Single(method => method.Name == ".ctor" && (method.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public
            && method.Parameters.Count == 2 && method.Parameters.All(parameter => parameter.ParameterType.FullName == "System.String"));
        var assembly = new AssemblyDefinition("LateException" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("LateException.dll", new AssemblyReference(core.Assembly!)); assembly.Modules.Add(module);
        var factory = module.CorLibTypeFactory;
        var calls = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, factory.Object.Type); module.TopLevelTypes.Add(calls);
        var seen = new FieldDefinition("Seen", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, exception.ToTypeSignature()); calls.Fields.Add(seen);
        var trace = new FieldDefinition("Trace", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, factory.Int32); calls.Fields.Add(trace);
        var record = new MethodDefinition("Record", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(factory.String, [exception.ToTypeSignature(), factory.Boolean])); calls.Methods.Add(record);
        record.CilMethodBody = new CilMethodBody();
        var il = record.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Stsfld, seen); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, trace);
        var success = new CilInstruction(CilOpCodes.Ldstr, "late message");
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Brfalse, success.CreateLabel());
        il.Add(CilOpCodes.Ldstr, "argument failure");
        il.Add(CilOpCodes.Newobj, factory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(factory.Void, [factory.String])));
        il.Add(CilOpCodes.Throw); il.Add(success); il.Add(CilOpCodes.Ret);
        var recordContext = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Record", app.SystemTypes.SystemStringType,
            MethodAttributes.Public | MethodAttributes.Static, [exception, app.SystemTypes.SystemBooleanType]); recordContext.PutExtraData("AsmResolverMethod", record);
        var instance = new LocalVariable("instance", new Register(null, "instance"), exception);
        var name = new LocalVariable("name", new Register(null, "name"), app.SystemTypes.SystemStringType) { ParameterIndex = 0 };
        var fail = new LocalVariable("fail", new Register(null, "fail"), app.SystemTypes.SystemBooleanType) { ParameterIndex = 1 };
        var message = new LocalVariable("message", new Register(null, "message"), app.SystemTypes.SystemStringType);
        var allocation = new Instruction(0, OpCode.Newobj, instance, exception);
        var constructorCall = new Instruction(2, OpCode.CallVoid, constructor, instance, name, message);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", exception, MethodAttributes.Public | MethodAttributes.Static,
            [app.SystemTypes.SystemStringType, app.SystemTypes.SystemBooleanType]) {
            Locals = [instance, name, fail, message], ParameterLocals = [name, fail],
            ControlFlowGraph = new ISILControlFlowGraph([allocation, new Instruction(1, OpCode.Call, recordContext, message, instance, fail),
                constructorCall, new Instruction(3, OpCode.Return, instance)])
        };
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, exception), Is.Null);
        var run = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(exception.ToTypeSignature(), [factory.String, factory.Boolean])); calls.Methods.Add(run);
        if (misleadingCore)
        {
            var host = new AssemblyReference("System.Private.CoreLib", new Version(99, 0, 0, 0)); module.AssemblyReferences.Add(host);
            typeof(ModuleDefinition).GetProperty(nameof(ModuleDefinition.CorLibTypeFactory))!.SetValue(module, new CorLibTypeFactory(host));
        }
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(constructorCall.OpCode, Is.EqualTo(OpCode.CallVoid));
        var original = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var storageAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var storage = new ModuleDefinition("Cpp2IL.NativeReferences.dll", new AssemblyReference(core.Assembly!)); storageAssembly.Modules.Add(storage);
        CSharpExistingObjectConstructors.Restore([module, core, storage], storage, []);
        var storageImage = MetadataInitializationFlagRecoveryTests.Serialize(storageAssembly);
        var bridged = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = RecompileOriginalFramework(bridged, core.Assembly!, storageImage);
        foreach (var parameter in new[] { "value", "", null })
        foreach (var failArgument in new[] { false, true })
        {
            var results = new List<(Type? Failure, string? FailureMessage, string? Message, string? Parameter, int HResult)>();
            foreach (var image in new[] { original, bridged, rebuilt })
            {
                var loader = new AssemblyLoadContext("LateException" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    loader.LoadFromStream(new MemoryStream(storageImage));
                    var type = loader.LoadFromStream(new MemoryStream(image)).GetType("Tests.Calls")!;
                    Exception? failure = null; object? result = null;
                    try { result = type.GetMethod("Run")!.Invoke(null, [parameter, failArgument]); }
                    catch (TargetInvocationException error) { failure = error.InnerException; }
                    var observed = (ArgumentOutOfRangeException)type.GetField("Seen")!.GetValue(null)!;
                    Assert.That(observed, Is.Not.Null);
                    Assert.That(type.GetField("Trace")!.GetValue(null), Is.EqualTo(1));
                    Assert.That(failure?.GetType(), Is.EqualTo(failArgument ? typeof(InvalidOperationException) : null));
                    if (!failArgument) { Assert.That(result, Is.SameAs(observed)); Assert.That(observed.ParamName, Is.EqualTo(parameter)); }
                    GC.Collect(); Assert.That(type.GetField("Seen")!.GetValue(null), Is.SameAs(observed));
                    results.Add((failure?.GetType(), failure?.Message, observed.Message, observed.ParamName, observed.HResult));
                }
                finally { loader.Unload(); }
            }
            Assert.That(results[1], Is.EqualTo(results[0])); Assert.That(results[2], Is.EqualTo(results[0]));
        }
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    public void OnlyAlreadyEvaluatedArgumentsOnALinearPathCanFuse(bool separateBlock, bool throws)
    {
        var fixture = new Fixture(app, false, throws);
        var allocation = fixture.Allocation(); var call = fixture.ConstructorCall(fixture.Parameter);
        var instructions = new List<Instruction> { allocation };
        if (separateBlock) instructions.Add(new Instruction(1, OpCode.Jump, call));
        instructions.Add(call); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, fixture.Owner), Is.SameAs(call));
        foreach (var assembly in fixture.Compile(context, true))
        {
            if (throws)
            {
                var failure = Assert.Throws<TargetInvocationException>(() => fixture.Run(assembly, 51));
                Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("original instance constructor failure"));
            }
            else Assert.That(fixture.Value(fixture.Run(assembly, 51)!), Is.EqualTo(51));
            Assert.That(fixture.Trace(assembly), Is.EqualTo(3));
        }
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void AConstructorBlockEmittedBeforeItsAllocationRunsTheConstructorExactlyOnce(bool throws, bool csharp)
    {
        var fixture = new Fixture(app, false, throws);
        var allocation = fixture.Allocation(); var call = fixture.ConstructorCall(fixture.Parameter);
        // Native hot/cold layout can place the constructor call before the
        // allocation in storage order while control flow executes allocation first.
        var context = fixture.Context([new Instruction(0, OpCode.Jump, allocation), call, fixture.Return(), allocation,
            new Instruction(4, OpCode.Jump, call), fixture.Return()]);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, fixture.Owner), Is.SameAs(call));
        var binaries = fixture.Compile(context, csharp);
        foreach (var binary in binaries)
        {
            if (throws)
            {
                var error = Assert.Throws<TargetInvocationException>(() => fixture.Run(binary, 51));
                Assert.That(error!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("original instance constructor failure"));
            }
            else Assert.That(fixture.Value(fixture.Run(binary, 51)!), Is.EqualTo(51));
            Assert.That(fixture.Trace(binary), Is.EqualTo(3));
        }
        var emitted = fixture.Module.TopLevelTypes.Single(type => type.Name == "Caller").Methods.Single(method => method.Name == "Run");
        Assert.That(emitted.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode == CilOpCodes.Newobj), Is.EqualTo(1));
        Assert.That(emitted.CilMethodBody.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Call
            && instruction.Operand is IMethodDescriptor method && method.Name == ".ctor"), Is.False);
    }

    [TestCase("effect")]
    [TestCase("late-value")]
    [TestCase("conditional")]
    [TestCase("self")]
    [TestCase("base-constructor")]
    public void UnsafeFusionKeepsAllocationAndConstructorAtTheirOriginalPositions(string kind)
    {
        var fixture = new Fixture(app, false, false, kind == "self");
        var argument = new LocalVariable("argument", new Register(null, "argument"), app.SystemTypes.SystemInt32Type);
        var allocation = fixture.Allocation();
        var call = fixture.ConstructorCall(kind == "self" ? fixture.Object : kind is "effect" or "late-value" ? argument : fixture.Parameter);
        var instructions = new List<Instruction> { allocation };
        if (kind == "effect") instructions.Add(new Instruction(1, OpCode.Call, fixture.Record, argument));
        if (kind == "late-value") instructions.Add(new Instruction(1, OpCode.Move, argument, new Immediate(123)));
        if (kind == "conditional")
        {
            instructions.Add(new Instruction(1, OpCode.ConditionalJump, call, fixture.Parameter));
            instructions.Add(fixture.Return());
        }
        if (kind == "base-constructor")
        {
            var derived = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Derived", fixture.Owner, TypeAttributes.Public);
            var definition = new TypeDefinition("Tests", "Derived", IlAttributes.TypeAttributes.Public, fixture.TargetDefinition);
            fixture.Module.TopLevelTypes.Add(definition); derived.PutExtraData("AsmResolverType", definition);
            var unusedConstructor = new MethodDefinition(".ctor", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.SpecialName
                | IlAttributes.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateInstance(fixture.Module.CorLibTypeFactory.Void));
            definition.Methods.Add(unusedConstructor); unusedConstructor.CilMethodBody = new CilMethodBody();
            unusedConstructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); unusedConstructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_0);
            unusedConstructor.CilMethodBody.Instructions.Add(CilOpCodes.Call, fixture.TargetDefinition.Methods.Single(method => method.Name == ".ctor"));
            unusedConstructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            allocation.SetOperand(1, derived); fixture.Object.Type = derived;
        }
        instructions.Add(call); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions, argument);
        var allocatedType = ObjectAllocationRecovery.ResolveType(context, allocation);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, allocatedType), Is.Null);
        ExistingObjectConstructorEmitter.Prepare(fixture.Module);
        foreach (var assembly in fixture.Compile(context, true))
        {
            if (kind == "conditional")
            {
                Assert.That(fixture.Value(fixture.Run(assembly, 0)!), Is.Zero);
                Assert.That(fixture.Trace(assembly), Is.Zero);
            }
            var result = fixture.Run(assembly, 51)!;
            Assert.That(fixture.Value(result), Is.EqualTo(kind switch { "effect" => 41, "late-value" => 123, "self" => 7, _ => 51 }));
            Assert.That(fixture.Trace(assembly), Is.EqualTo(kind == "effect" ? 23 : 3));
            if (kind == "self") Assert.That(result.GetType().GetField("Parent")!.GetValue(result), Is.SameAs(result));
            if (kind == "base-constructor") Assert.That(result.GetType().FullName, Is.EqualTo("Tests.Derived"));
        }
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExistingObjectConstructorPreservesPublishedIdentityPartialWritesAndOriginalFailure(bool bridge)
    {
        var fixture = new Fixture(app, false, true);
        var effects = fixture.Module.TopLevelTypes.Single(type => type.Name == "Effects");
        var published = new FieldDefinition("Published", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static,
            fixture.Module.CorLibTypeFactory.Object);
        effects.Fields.Add(published);
        var constructor = fixture.TargetDefinition.Methods.Single(method => method.Name == ".ctor");
        var il = constructor.CilMethodBody!.Instructions;
        il.Insert(2, new CilInstruction(CilOpCodes.Ldarg_0));
        il.Insert(3, new CilInstruction(CilOpCodes.Stsfld, published));
        var recorded = new LocalVariable("recorded", new Register(null, "recorded"), app.SystemTypes.SystemInt32Type);
        var allocation = fixture.Allocation(); var call = fixture.ConstructorCall(fixture.Parameter);
        var context = fixture.Context([allocation, new Instruction(1, OpCode.Call, fixture.Record, recorded), call, fixture.Return()], recorded);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, fixture.Owner), Is.Null);
        if (bridge) ExistingObjectConstructorEmitter.Prepare(fixture.Module);
        foreach (var assembly in fixture.Compile(context, bridge))
        {
            object? previous = null;
            foreach (var value in new[] { 51, -17 })
            {
                var failure = Assert.Throws<TargetInvocationException>(() => fixture.Run(assembly, value));
                Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("original instance constructor failure"));
                var instance = assembly.GetType("Tests.Effects")!.GetField("Published")!.GetValue(null)!;
                Assert.That(instance, Is.Not.Null.And.Not.SameAs(previous));
                Assert.That(fixture.Value(instance), Is.EqualTo(value));
                previous = instance;
            }
            Assert.That(fixture.Trace(assembly), Is.EqualTo(2323));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExistingObjectConstructorUsesDeclaredOverloadForANullArgument(bool privateConstructor)
    {
        var fixture = new Fixture(app, false, false, self: true);
        if (privateConstructor) fixture.TargetDefinition.Methods.Single(method => method.Name == ".ctor").IsPrivate = true;
        var overload = new MethodDefinition(".ctor", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.SpecialName
            | IlAttributes.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateInstance(fixture.Module.CorLibTypeFactory.Void, [fixture.Module.CorLibTypeFactory.String]));
        fixture.TargetDefinition.Methods.Add(overload);
        overload.CilMethodBody = new CilMethodBody();
        overload.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        overload.CilMethodBody.Instructions.Add(CilOpCodes.Call, fixture.Module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor",
            MethodSignature.CreateInstance(fixture.Module.CorLibTypeFactory.Void)));
        overload.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); overload.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 99);
        overload.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, fixture.TargetDefinition.Fields.Single(field => field.Name == "Value"));
        overload.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var recorded = new LocalVariable("recorded", new Register(null, "recorded"), app.SystemTypes.SystemInt32Type);
        var context = fixture.Context([fixture.Allocation(), new Instruction(1, OpCode.Call, fixture.Record, recorded),
            fixture.ConstructorCall(new Immediate(0)), fixture.Return()], recorded);
        ExistingObjectConstructorEmitter.Prepare(fixture.Module);
        foreach (var assembly in fixture.Compile(context, true))
        {
            var instance = fixture.Run(assembly, 51)!;
            Assert.That(fixture.Value(instance), Is.EqualTo(7));
            Assert.That(fixture.Trace(assembly), Is.EqualTo(23));
            Assert.That(instance.GetType().GetField("Parent")!.GetValue(instance), Is.Null);
            Assert.That(instance.GetType().GetConstructor(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance,
                null, [typeof(object)], null)!.IsPrivate, Is.EqualTo(privateConstructor));
        }
    }

    [Test]
    public void AnOverwrittenReceiverKeepsTheDirectConstructorsNullFailureAfterItsOwnEffects()
    {
        var fixture = new Fixture(app, false, false);
        var recorded = new LocalVariable("recorded", new Register(null, "recorded"), app.SystemTypes.SystemInt32Type);
        var context = fixture.Context([fixture.Allocation(), new Instruction(1, OpCode.Move, fixture.Object, new Immediate(0)),
            new Instruction(2, OpCode.Call, fixture.Record, recorded), fixture.ConstructorCall(fixture.Parameter), fixture.Return()], recorded);
        ExistingObjectConstructorEmitter.Prepare(fixture.Module);
        var assembly = fixture.Compile(context, false).Single();
        var failure = Assert.Throws<TargetInvocationException>(() => fixture.Run(assembly, 51));
        Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
        Assert.That(fixture.Trace(assembly), Is.EqualTo(23), "the direct constructor's own effects occur before its first null field access");
    }

    [TestCase("same-block")]
    [TestCase("prior-block")]
    [TestCase("both-paths")]
    public void PreviouslyProvenClassInitializationKeepsOneTimeEffects(string kind)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation();
        var init = new Instruction(0, OpCode.RunClassConstructor, fixture.Owner);
        var instructions = new List<Instruction>();
        if (kind == "both-paths")
        {
            var other = new Instruction(0, OpCode.RunClassConstructor, fixture.Owner);
            instructions.Add(new Instruction(0, OpCode.ConditionalJump, other, fixture.Parameter));
            instructions.Add(init); instructions.Add(new Instruction(0, OpCode.Jump, allocation)); instructions.Add(other);
        }
        else
        {
            instructions.Add(init);
            if (kind == "prior-block") instructions.Add(new Instruction(0, OpCode.Jump, allocation));
        }
        instructions.Add(allocation); instructions.Add(fixture.Return());
        foreach (var assembly in fixture.Compile(fixture.Context(instructions), true))
        {
            var first = fixture.Run(assembly, 0)!; var second = fixture.Run(assembly, 1)!;
            Assert.That(first, Is.Not.SameAs(second));
            Assert.That(fixture.Value(first), Is.Zero); Assert.That(fixture.Value(second), Is.Zero);
            Assert.That(fixture.Trace(assembly), Is.EqualTo(1));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AnUnprovenClassInitializationPathCannotChangeAllocationOrder(bool onePathInitialized)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation(); var instructions = new List<Instruction>();
        if (onePathInitialized)
        {
            instructions.Add(new Instruction(0, OpCode.ConditionalJump, allocation, fixture.Parameter));
            instructions.Add(new Instruction(0, OpCode.RunClassConstructor, fixture.Owner));
        }
        instructions.Add(allocation); instructions.Add(fixture.Return());
        Assert.That(() => fixture.Compile(fixture.Context(instructions), false),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void ProvenNativeAllocationKeepsInitializationBeforeLaterEffectsAndCachesFailures(bool throws, bool beforeFieldInit)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer(throws);
        if (beforeFieldInit) fixture.TargetDefinition.Attributes |= IlAttributes.TypeAttributes.BeforeFieldInit;
        var allocation = fixture.Allocation(); allocation.NativeAllocatorInitializesClass = true;
        var unused = new LocalVariable("recorded", new Register(null, "recorded"), app.SystemTypes.SystemInt32Type);
        var context = fixture.Context([allocation, new Instruction(1, OpCode.Call, fixture.Record, unused), fixture.Return()], unused);
        foreach (var assembly in fixture.Compile(context, true))
        {
            for (var attempt = 0; attempt < 2; attempt++)
            {
                if (throws)
                {
                    var failure = Assert.Throws<TargetInvocationException>(() => fixture.Run(assembly, 51));
                    Assert.That(failure!.InnerException, Is.TypeOf<TypeInitializationException>());
                    Assert.That(failure.InnerException!.InnerException, Is.TypeOf<InvalidOperationException>());
                    Assert.That(fixture.Trace(assembly), Is.EqualTo(1), "failed initialization prevents subsequent effects");
                }
                else
                {
                    var value = fixture.Run(assembly, 51)!;
                    Assert.That(fixture.Value(value), Is.Zero, "native allocation does not run an instance constructor");
                    Assert.That(fixture.Trace(assembly), Is.EqualTo(attempt == 0 ? 12 : 122), "type initialization precedes the original next call once");
                }
            }
        }
    }

    [Test]
    public void MissingConstructorArgumentsNeverBecomeDefaultValues()
    {
        var fixture = new Fixture(app, false, false);
        var call = fixture.ConstructorCall();
        var context = fixture.Context([fixture.Allocation(), call, fixture.Return()]);
        Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>().With.Message.Contains("missing arguments"));
    }

    [Test]
    public void AVoidConstructorResultCannotBecomeADefaultObject()
    {
        var fixture = new Fixture(app, false, false);
        var result = new LocalVariable("voidResult", new Register(null, "voidResult"), app.SystemTypes.SystemObjectType);
        var call = new Instruction(1, OpCode.Call, fixture.Constructor, result, fixture.Object, fixture.Parameter);
        var context = fixture.Context([fixture.Allocation(), call, new Instruction(2, OpCode.Return, result)], result);
        Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>().With.Message.Contains("observed void constructor result"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InitializationProofChecksTheFirstIterationOfALoop(bool initializedBeforeEntry)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation(); var init = new Instruction(0, OpCode.RunClassConstructor, fixture.Owner);
        var instructions = new List<Instruction>();
        if (initializedBeforeEntry) instructions.Add(init);
        instructions.Add(allocation);
        if (!initializedBeforeEntry) instructions.Add(init);
        instructions.Add(new Instruction(0, OpCode.ConditionalJump, allocation, fixture.Parameter)); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions);
        if (!initializedBeforeEntry)
            Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
        else
            foreach (var assembly in fixture.Compile(context, true))
            {
                Assert.That(fixture.Value(fixture.Run(assembly, 0)!), Is.Zero);
                Assert.That(fixture.Value(fixture.Run(assembly, 0)!), Is.Zero);
                Assert.That(fixture.Trace(assembly), Is.EqualTo(1));
            }
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void ClosedGenericAllocationPreservesItsExactType(bool valueArgument, bool initialize)
    {
        var fixture = new Fixture(app, false, false);
        fixture.Owner.Name = "Allocated`1"; fixture.TargetDefinition.Name = "Allocated`1";
        fixture.Owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, fixture.Owner)); fixture.TargetDefinition.GenericParameters.Add(new GenericParameter("T"));
        // A compiler uses a constructed self type even inside its own generic
        // constructor. An unbound FieldDef receiver cannot be expressed in C#.
        var selfType = new GenericInstanceTypeSignature(fixture.TargetDefinition, false,
            [new GenericParameterSignature(GenericParameterType.Type, 0)]).ToTypeDefOrRef();
        foreach (var method in fixture.TargetDefinition.Methods)
            foreach (var instruction in method.CilMethodBody!.Instructions)
                if (instruction.Operand is FieldDefinition field && field.DeclaringType == fixture.TargetDefinition)
                    instruction.Operand = new MemberReference(selfType, field.Name, new FieldSignature(field.Signature!.FieldType));
        var type = new GenericInstanceTypeAnalysisContext(fixture.Owner, [valueArgument ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemStringType]);
        var allocation = fixture.Allocation(); allocation.SetOperand(1, type); fixture.Object.Type = type;
        var instructions = new List<Instruction>();
        Instruction? initializer = null;
        if (initialize)
        {
            fixture.AddClassInitializer();
            var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
            initializer = new Instruction(1, OpCode.CallVoid, new StringLiteral("il2cpp_runtime_class_init_export"), klass);
            instructions.Add(new Instruction(0, OpCode.Move, klass, type)); instructions.Add(initializer);
            allocation.SetOperand(1, klass);
        }
        instructions.Add(allocation); instructions.Add(fixture.Return());
        for (var index = 0; index < instructions.Count; index++) instructions[index].Index = index;
        var context = fixture.Context(instructions);
        if (initialize)
        {
            KeyFunctionRecovery.Run(context);
            Assert.That(initializer!.OpCode, Is.EqualTo(OpCode.RunClassConstructor));
            ObjectAllocationRecovery.ResolveKnownTypes(context);
            Assert.That(allocation.Operands[1], Is.SameAs(type));
            DeadCodeEliminator.Run(context);
        }
        foreach (var assembly in fixture.Compile(context, true))
        {
            var result = fixture.Run(assembly, 123)!;
            Assert.That(result.GetType().GetGenericArguments(), Is.EqualTo(new[] { valueArgument ? typeof(int) : typeof(string) }));
            Assert.That(fixture.Value(result), Is.Zero); Assert.That(fixture.Trace(assembly), Is.EqualTo(initialize ? 1 : 0));
        }
    }

    [TestCase("string")]
    [TestCase("value")]
    [TestCase("array")]
    [TestCase("abstract")]
    [TestCase("dynamic-type")]
    public void AnUnprovenAllocationTypeIsNeverAConstructorOrNullFallback(string kind)
    {
        var fixture = new Fixture(app, false, false);
        var allocation = fixture.Allocation();
        if (kind == "string") allocation.SetOperand(1, app.SystemTypes.SystemStringType);
        if (kind == "value") allocation.SetOperand(1, app.SystemTypes.SystemInt32Type);
        if (kind == "array") allocation.SetOperand(1, new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        if (kind == "abstract") fixture.Owner.Attributes |= TypeAttributes.Abstract;
        if (kind == "dynamic-type") allocation.SetOperand(1, new LocalVariable("dynamicType", new Register(null, "dynamicType"), new RuntimeClassTypeAnalysisContext(fixture.Owner, fixture.Owner.DeclaringAssembly)));
        var context = fixture.Context([allocation, fixture.Return()]);
        Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>());
    }

    [TestCase(false)]
    [TestCase(true)]
    public void DeepInitializationPathsAreCheckedWithoutRecursiveStackGrowth(bool initialized)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation(); var context = fixture.Context([allocation, fixture.Return()]);
        var cfg = context.ControlFlowGraph!; var destination = cfg.FindBlockByInstruction(allocation)!;
        var previous = cfg.EntryBlock; previous.Successors.Clear(); destination.Predecessors.Clear();
        for (var i = 0; i < 5000; i++)
        {
            var block = new Block { ID = i + 100, BlockType = BlockType.Fall, Instructions = [i == 0 && initialized
                ? new Instruction(i, OpCode.RunClassConstructor, fixture.Owner) : new Instruction(i, OpCode.Nop)] };
            previous.Successors.Add(block); block.Predecessors.Add(previous); cfg.Blocks.Add(block); previous = block;
        }
        previous.Successors.Add(destination); destination.Predecessors.Add(previous);
        if (initialized) Assert.DoesNotThrow(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, fixture.Owner));
        else Assert.That(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, fixture.Owner),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ABaseTypeInitializerAlsoRequiresProof(bool initialized)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var derived = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Derived", fixture.Owner, TypeAttributes.Public);
        var allocation = fixture.Allocation(); allocation.SetOperand(1, derived); fixture.Object.Type = derived;
        var instructions = new List<Instruction>();
        if (initialized) instructions.Add(new Instruction(0, OpCode.RunClassConstructor, fixture.Owner));
        instructions.Add(allocation); instructions.Add(fixture.Return()); var context = fixture.Context(instructions);
        if (initialized) Assert.DoesNotThrow(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, derived));
        else Assert.That(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, derived),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AReferenceConstructorCannotWriteBeforeAnInterveningLocalCopy(bool copyBeforeConstructor)
    {
        var fixture = new Fixture(app, false, false); fixture.UseReferenceConstructor();
        var copy = new LocalVariable("copy", new Register(null, "copy"), app.SystemTypes.SystemInt32Type);
        var allocation = fixture.Allocation(); var call = fixture.ConstructorCall(new AddressOf(fixture.Parameter));
        var instructions = new List<Instruction> { allocation };
        if (copyBeforeConstructor) instructions.Add(new Instruction(0, OpCode.Move, copy, fixture.Parameter));
        instructions.Add(call);
        if (copyBeforeConstructor)
        {
            var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, fixture.Owner);
            field.PutExtraData("AsmResolverField", fixture.TargetDefinition.Fields.Single(f => f.Name == "Value"));
            instructions.Add(new Instruction(0, OpCode.Move, new FieldReference(field, fixture.Object, 0), copy));
        }
        instructions.Add(fixture.Return()); var context = fixture.Context(instructions, copy);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, fixture.Owner), copyBeforeConstructor ? Is.Null : Is.SameAs(call));
        foreach (var assembly in fixture.Compile(context, !copyBeforeConstructor))
        {
            Assert.That(fixture.Value(fixture.Run(assembly, 51)!), Is.EqualTo(copyBeforeConstructor ? 51 : 7));
            Assert.That(fixture.Trace(assembly), Is.EqualTo(3));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ProvenMetadataClassAliasesAreConsumedAsAllocationTokens(bool merged)
    {
        var fixture = new Fixture(app, false, false);
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(fixture.Owner, fixture.Owner.DeclaringAssembly));
        var other = new LocalVariable("other", new Register(null, "other"), klass.Type);
        var alias = new LocalVariable("alias", new Register(null, "alias"), klass.Type);
        var recorded = new LocalVariable("recorded", new Register(null, "recorded"), app.SystemTypes.SystemInt32Type);
        var allocation = fixture.Allocation(); allocation.SetOperand(1, alias);
        var first = new Instruction(0, OpCode.Move, klass, fixture.Owner);
        var second = new Instruction(0, OpCode.Move, other, fixture.Owner);
        var copy = merged ? new Instruction(0, OpCode.Phi, alias, klass, other) : new Instruction(0, OpCode.Move, alias, klass);
        var instructions = new List<Instruction> { new(0, OpCode.Call, fixture.Record, recorded) };
        if (merged) instructions.Add(new Instruction(0, OpCode.ConditionalJump, second, fixture.Parameter));
        instructions.Add(first);
        if (merged) { instructions.Add(new Instruction(0, OpCode.Jump, copy)); instructions.Add(second); }
        instructions.Add(copy); instructions.Add(allocation); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions, klass, other, alias, recorded);
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(allocation.Operands[1], Is.SameAs(fixture.Owner), "a proven type is a token, not an Il2CppClass* carrier");
        DeadCodeEliminator.Run(context);
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.IsCall), Is.EqualTo(1), "initialization-side calls stay in order");
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.Move && instruction.Operands[1] is TypeAnalysisContext), Is.False);
        foreach (var assembly in fixture.Compile(context, true))
        {
            var instance = fixture.Run(assembly, 0)!;
            Assert.That(fixture.Value(instance), Is.Zero);
            Assert.That(fixture.Trace(assembly), Is.EqualTo(2), "the original call remains; the instance constructor does not run");
        }
    }

    [TestCase("declared-type")]
    [TestCase("null")]
    [TestCase("mixed-null")]
    [TestCase("mixed-type")]
    [TestCase("faulting-load")]
    [TestCase("type-pointer")]
    [TestCase("multiple-definitions")]
    public void DeclaredRuntimeClassesAndAmbiguousOriginsCannotBecomeAllocationTokens(string kind)
    {
        var fixture = new Fixture(app, false, false);
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(fixture.Owner, fixture.Owner.DeclaringAssembly));
        var other = new LocalVariable("other", new Register(null, "other"), klass.Type);
        var alias = new LocalVariable("alias", new Register(null, "alias"), klass.Type);
        var allocation = fixture.Allocation(); allocation.SetOperand(1, kind.StartsWith("mixed", StringComparison.Ordinal) ? alias : klass);
        var original = allocation.Operands[1];
        var instructions = new List<Instruction>();
        if (kind == "null") instructions.Add(new Instruction(0, OpCode.Move, klass, new Immediate(0)));
        if (kind == "faulting-load") instructions.Add(new Instruction(0, OpCode.Move, klass, new MemoryOperand(null, addend: 0x12345678) { WidthBits = 64 }));
        if (kind == "type-pointer") instructions.Add(new Instruction(0, OpCode.Move, klass, new RuntimeTypeMetadataAnalysisContext(fixture.Owner, fixture.Owner.DeclaringAssembly)));
        if (kind == "multiple-definitions")
        {
            instructions.Add(new Instruction(0, OpCode.Move, klass, fixture.Owner));
            instructions.Add(new Instruction(0, OpCode.Move, klass, app.SystemTypes.SystemObjectType));
        }
        if (kind.StartsWith("mixed", StringComparison.Ordinal))
        {
            var second = new Instruction(0, OpCode.Move, other, kind == "mixed-null" ? new Immediate(0) : app.SystemTypes.SystemObjectType);
            var phi = new Instruction(0, OpCode.Phi, alias, klass, other);
            instructions.Add(new Instruction(0, OpCode.ConditionalJump, second, fixture.Parameter));
            instructions.Add(new Instruction(0, OpCode.Move, klass, fixture.Owner));
            instructions.Add(new Instruction(0, OpCode.Jump, phi)); instructions.Add(second); instructions.Add(phi);
        }
        instructions.Add(allocation); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions, klass, other, alias);
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(allocation.Operands[1], Is.SameAs(original));
        Assert.That(() => ObjectAllocationRecovery.ResolveType(context, allocation),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("concrete reference type"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AllocationInsideItsOwnClassInitializerPreservesReentryPublicationAndFailure(bool throws)
    {
        var fixture = new Fixture(app, false, false);
        foreach (var assembly in fixture.CompileSelfInitializer(throws))
        {
            var snapshot = assembly.GetType("Tests.Effects")!.GetField("Snapshot")!;
            snapshot.SetValue(null, 123);
            for (var attempt = 0; attempt < 2; attempt++)
            {
                if (throws)
                {
                    var failure = Assert.Throws<TargetInvocationException>(() => fixture.Run(assembly, 0));
                    Assert.That(failure!.InnerException, Is.TypeOf<TypeInitializationException>());
                    Assert.That(failure.InnerException!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("original static constructor failure"));
                }
                else
                    Assert.That(fixture.Value(fixture.Run(assembly, 0)!), Is.Zero);
                Assert.That(fixture.Trace(assembly), Is.EqualTo(22), "the initializer runs once, including its self reentry and publication before failure");
                var instance = assembly.GetType("Tests.Effects")!.GetField("Last")!.GetValue(null)!;
                Assert.That(instance, Is.Not.Null);
                Assert.That(snapshot.GetValue(null), Is.EqualTo(0), "the default field was read inside the initializer before it could fail");
                Assert.That(instance.GetType().FullName, Is.EqualTo("Tests.Allocated"));
                Assert.That(assembly.GetType("Tests.Allocated")!.TypeInitializer, Is.Not.Null, "the original static constructor remains a real .cctor");
            }
        }
    }

    [Test]
    public void ConsumingAnAllocationTypeNeverErasesTheOriginalMetadataInitializationCall()
    {
        var fixture = new Fixture(app, false, false);
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(fixture.Owner, fixture.Owner.DeclaringAssembly));
        var result = new LocalVariable("initResult", new Register(null, "initResult"));
        var call = new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"), result, new Immediate(0x12345678));
        var allocation = fixture.Allocation(); allocation.SetOperand(1, klass);
        var context = fixture.Context([call, new Instruction(1, OpCode.Move, klass, fixture.Owner), allocation, fixture.Return()], klass, result);
        var operands = call.Operands.ToArray();
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        Assert.That(allocation.Operands[1], Is.SameAs(fixture.Owner));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands, Is.EqualTo(operands), "the cache/publication/failure behavior is still the original unresolved call");
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void DelegateAllocationWithNullGuardFusesIntoManagedNewobjAndExecutesIdentically(bool instanceTarget, bool includeNullGuard)
    {
        var corlib = app.AssembliesByName["mscorlib"];
        var multicast = corlib.GetTypeByFullName("System.MulticastDelegate")!;
        var delegateType = new InjectedTypeAnalysisContext(corlib, "Tests", "IntOp", multicast, TypeAttributes.Public | TypeAttributes.Sealed);
        var holderType = new InjectedTypeAnalysisContext(corlib, "Tests", "Holder", app.SystemTypes.SystemObjectType, TypeAttributes.Public);

        var assembly = new AssemblyDefinition("DelegateAlloc" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("DelegateAlloc.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var multicastRef = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "MulticastDelegate");
        var delDef = new TypeDefinition("Tests", "IntOp", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.Sealed, multicastRef);
        module.TopLevelTypes.Add(delDef);
        delegateType.PutExtraData("AsmResolverType", delDef);

        var delCtor = new InjectedMethodAnalysisContext(delegateType, ".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemIntPtrType]);
        delegateType.Methods.Add(delCtor);
        var delCtorDef = new MethodDefinition(".ctor",
            IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.HideBySig | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Object, module.CorLibTypeFactory.IntPtr]))
        {
            ImplAttributes = IlAttributes.MethodImplAttributes.Runtime | IlAttributes.MethodImplAttributes.Managed,
        };
        delDef.Methods.Add(delCtorDef);
        delCtor.PutExtraData("AsmResolverMethod", delCtorDef);

        var invokeDef = new MethodDefinition("Invoke",
            IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.HideBySig | IlAttributes.MethodAttributes.NewSlot | IlAttributes.MethodAttributes.Virtual,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32]))
        {
            ImplAttributes = IlAttributes.MethodImplAttributes.Runtime | IlAttributes.MethodImplAttributes.Managed,
        };
        delDef.Methods.Add(invokeDef);

        var holderDef = new TypeDefinition("Tests", "Holder", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(holderDef);
        holderType.PutExtraData("AsmResolverType", holderDef);
        var biasField = new FieldDefinition("Bias", IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        holderDef.Fields.Add(biasField);
        var holderCtorDef = new MethodDefinition(".ctor", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32]));
        holderDef.Methods.Add(holderCtorDef);
        holderCtorDef.CilMethodBody = new CilMethodBody();
        holderCtorDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        holderCtorDef.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        holderCtorDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        holderCtorDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        holderCtorDef.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, biasField);
        holderCtorDef.CilMethodBody.Instructions.Add(CilOpCodes.Ret);

        var targetMethod = new InjectedMethodAnalysisContext(holderType, "Compute", app.SystemTypes.SystemInt32Type,
            instanceTarget ? MethodAttributes.Public : MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt32Type]);
        holderType.Methods.Add(targetMethod);
        var targetDef = new MethodDefinition("Compute",
            instanceTarget ? IlAttributes.MethodAttributes.Public : IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            instanceTarget
                ? MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32])
                : MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32]));
        holderDef.Methods.Add(targetDef);
        targetMethod.PutExtraData("AsmResolverMethod", targetDef);
        targetDef.CilMethodBody = new CilMethodBody();
        if (instanceTarget)
        {
            targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, biasField);
            targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        }
        else
        {
            targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 100);
            targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        }
        targetDef.CilMethodBody.Instructions.Add(CilOpCodes.Ret);

        var paramLocal = new LocalVariable("holder", new Register(null, "holder"), holderType) { ParameterIndex = 0 };
        var delLocal = new LocalVariable("del", new Register(null, "del"), delegateType);
        var zfLocal = new LocalVariable("zf", new Register(null, "zf"), app.SystemTypes.SystemBooleanType);
        var methodInfo = new RuntimeMethodInfoAnalysisContext(targetMethod, corlib);
        var alloc = new Instruction(0, OpCode.Newobj, delLocal, delegateType);
        var ctorCall = new Instruction(3, OpCode.CallVoid, delCtor, delLocal, instanceTarget ? (IOperand)paramLocal : new Immediate(0), methodInfo);
        var ret = new Instruction(4, OpCode.Return, delLocal);
        var instructions = new List<Instruction> { alloc };
        if (includeNullGuard)
        {
            var throwIns = new Instruction(5, OpCode.Throw, app.AssembliesByName["mscorlib"].GetTypeByFullName("System.NullReferenceException")!);
            instructions.Add(new Instruction(1, OpCode.IntegerTestFlag, zfLocal, delLocal, delLocal, new Immediate(64), new Immediate(0)));
            instructions.Add(new Instruction(2, OpCode.ConditionalJump, throwIns, zfLocal));
            instructions.Add(ctorCall);
            instructions.Add(ret);
            instructions.Add(throwIns);
        }
        else
        {
            instructions.Add(ctorCall);
            instructions.Add(ret);
        }

        var factory = new InjectedMethodAnalysisContext(holderType, "Make", delegateType, MethodAttributes.Public | MethodAttributes.Static, [holderType])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
            Locals = includeNullGuard ? [paramLocal, delLocal, zfLocal] : [paramLocal, delLocal],
        };
        var factoryDef = new MethodDefinition("Make", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(delDef.ToTypeSignature(), [holderDef.ToTypeSignature()]));
        holderDef.Methods.Add(factoryDef);
        IlGenerator.GenerateIl(factory, factoryDef);
        Assert.That(factory.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);

        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var loaded = Assembly.Load(bytes);
        var hType = loaded.GetType("Tests.Holder")!;
        var instance = Activator.CreateInstance(hType, 25)!;
        var del = (Delegate)hType.GetMethod("Make")!.Invoke(null, [instance])!;
        Assert.That(del.DynamicInvoke(17), Is.EqualTo(instanceTarget ? 42 : 117));
    }

    [Test]
    public void UnfusedDelegateAllocationStillRejects()
    {
        var corlib = app.AssembliesByName["mscorlib"];
        var multicast = corlib.GetTypeByFullName("System.MulticastDelegate")!;
        var delegateType = new InjectedTypeAnalysisContext(corlib, "Tests", "UnfusedDel", multicast, TypeAttributes.Public | TypeAttributes.Sealed);
        var delLocal = new LocalVariable("del", new Register(null, "del"), delegateType);
        var fixture = new Fixture(app, false, false);
        var assembly = new AssemblyDefinition("UnfusedDel" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("UnfusedDel.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var delDef = new TypeDefinition("Tests", "UnfusedDel", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "MulticastDelegate"));
        module.TopLevelTypes.Add(delDef);
        delegateType.PutExtraData("AsmResolverType", delDef);
        var owner = new TypeDefinition("Tests", "Owner", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var methodDef = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(delDef.ToTypeSignature()));
        owner.Methods.Add(methodDef);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", delegateType, MethodAttributes.Public | MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Newobj, delLocal, delegateType), new Instruction(1, OpCode.Return, delLocal)]),
            Locals = [delLocal],
        };
        Assert.That(() => IlGenerator.GenerateIl(context, methodDef), Throws.TypeOf<DecompilerException>().With.Message.Contains("delegate allocation"));
    }

    private static byte[] RecompileOriginalFramework(byte[] image, AssemblyDefinition core, byte[]? storage = null)
    {
        using var coreStream = new MemoryStream(); core.WriteManifest(coreStream);
        var referenceCore = ModuleDefinition.FromBytes(coreStream.ToArray());
        // Use the same compiler metadata restoration as the source exporter;
        // the small native fixture also strips AssemblyVersion and class-init APIs.
        typeof(CSharpMetadataRestorer).GetMethod("RestoreCompilerAttributes", BindingFlags.NonPublic | BindingFlags.Static)!
            .Invoke(null, [referenceCore, new List<string>()]);
        var recovered = ModuleDefinition.FromBytes(image);
        foreach (var target in recovered.GetAllTypes().SelectMany(type => type.Methods)
                     .Where(method => method.CilMethodBody != null).SelectMany(method => method.CilMethodBody!.Instructions)
                     .Where(instruction => instruction.OpCode == CilOpCodes.Call).Select(instruction => instruction.Operand)
                     .OfType<IMethodDescriptor>().Where(target => target.DeclaringType?.FullName is
                         "System.Threading.Thread" or "System.Runtime.CompilerServices.RuntimeHelpers"))
        {
            // A host CLR can unify core identities and mask a missing original API.
            // Resolve the complete call contract against the actual reference graph.
            var declarations = referenceCore.GetAllTypes().Where(type => type.FullName == target.DeclaringType!.FullName)
                .SelectMany(type => type.Methods).Where(method => method.Name == target.Name).ToArray();
            Assert.That(SignatureComparer.Default.Equals(target.DeclaringType!.Scope?.GetAssembly(), referenceCore.Assembly),
                Is.True, "Runtime call refers to a core assembly outside the original framework: " + target.FullName);
            Assert.That(declarations.Any(method => SignatureComparer.Default.Equals(method, target)), Is.True,
                "Runtime call has no matching original framework declaration: " + target.FullName);
        }
        using var restoredCoreStream = new MemoryStream(); referenceCore.Assembly!.WriteManifest(restoredCoreStream);
        var coreBytes = restoredCoreStream.ToArray();
        var directory = Path.Combine(Path.GetTempPath(), "cpp2il-original-allocation-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, "mscorlib.dll"), coreBytes);
            var references = new List<MetadataReference> { MetadataReference.CreateFromImage(coreBytes) };
            if (storage != null)
            {
                File.WriteAllBytes(Path.Combine(directory, "Cpp2IL.NativeReferences.dll"), storage);
                references.Add(MetadataReference.CreateFromImage(storage));
            }
            var resolver = new UniversalAssemblyResolver(Path.Combine(directory, "Allocation.dll"), false, ".NETFramework,Version=v4.7.2");
            resolver.AddSearchDirectory(directory);
            using var pe = new PEFile("Allocation.dll", new MemoryStream(image));
            var source = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsString();
            var compilation = CSharpCompilation.Create("OriginalAllocationSource" + Guid.NewGuid().ToString("N"),
                [CSharpSyntaxTree.ParseText(source)], references, new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var output = new MemoryStream(); var emit = compilation.Emit(output);
            Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
            return output.ToArray();
        }
        finally { Directory.Delete(directory, true); }
    }

    private sealed class Fixture
    {
        private readonly ApplicationAnalysisContext app;
        private readonly AssemblyDefinition assembly;
        public readonly ModuleDefinition Module;
        public readonly TypeDefinition TargetDefinition;
        public readonly TypeAnalysisContext Owner;
        public readonly MethodAnalysisContext Constructor;
        public readonly MethodAnalysisContext Record;
        public readonly LocalVariable Object;
        public readonly LocalVariable Parameter;
        private readonly FieldDefinition trace;
        private readonly bool parameterless;

        public Fixture(ApplicationAnalysisContext app, bool parameterless, bool throws, bool self = false)
        {
            this.app = app; this.parameterless = parameterless;
            Owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Allocated", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Object = new LocalVariable("instance", new Register(null, "instance"), Owner);
            Parameter = new LocalVariable("value", new Register(null, "value"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 0 };
            assembly = new AssemblyDefinition("Allocation" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            Module = new ModuleDefinition("Allocation.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(Module);
            TargetDefinition = new TypeDefinition("Tests", "Allocated", IlAttributes.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type);
            Module.TopLevelTypes.Add(TargetDefinition); Owner.PutExtraData("AsmResolverType", TargetDefinition);
            var effects = new TypeDefinition("Tests", "Effects", IlAttributes.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type); Module.TopLevelTypes.Add(effects);
            trace = new FieldDefinition("Trace", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, Module.CorLibTypeFactory.Int32); effects.Fields.Add(trace);
            var value = new FieldDefinition("Value", IlAttributes.FieldAttributes.Public, Module.CorLibTypeFactory.Int32); TargetDefinition.Fields.Add(value);
            var parent = new FieldDefinition("Parent", IlAttributes.FieldAttributes.Public, Module.CorLibTypeFactory.Object); TargetDefinition.Fields.Add(parent);
            Constructor = new InjectedMethodAnalysisContext(Owner, ".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public,
                parameterless ? [] : [self ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemInt32Type]);
            Owner.Methods.Add(Constructor);
            var ctor = new MethodDefinition(".ctor", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void, parameterless ? [] : [self ? Module.CorLibTypeFactory.Object : Module.CorLibTypeFactory.Int32]));
            TargetDefinition.Methods.Add(ctor); Constructor.PutExtraData("AsmResolverMethod", ctor); ctor.CilMethodBody = new CilMethodBody();
            var il = ctor.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, Module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void)));
            TraceEvent(il, 3);
            il.Add(CilOpCodes.Ldarg_0);
            if (parameterless || self) il.Add(CilOpCodes.Ldc_I4, 7); else il.Add(CilOpCodes.Ldarg_1);
            il.Add(CilOpCodes.Stfld, value);
            if (self) { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, parent); }
            if (throws)
            {
                var failure = Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void, [Module.CorLibTypeFactory.String]));
                il.Add(CilOpCodes.Ldstr, "original instance constructor failure"); il.Add(CilOpCodes.Newobj, failure); il.Add(CilOpCodes.Throw);
            }
            else il.Add(CilOpCodes.Ret);
            Record = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Record", app.SystemTypes.SystemInt32Type,
                MethodAttributes.Public | MethodAttributes.Static, []);
            var record = new MethodDefinition("Record", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(Module.CorLibTypeFactory.Int32));
            effects.Methods.Add(record); Record.PutExtraData("AsmResolverMethod", record); record.CilMethodBody = new CilMethodBody();
            TraceEvent(record.CilMethodBody.Instructions, 2); record.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 41); record.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }

        public void AddClassInitializer(bool throws = false)
        {
            Owner.Methods.Add(new InjectedMethodAnalysisContext(Owner, ".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Private | MethodAttributes.Static, []));
            var initializer = new MethodDefinition(".cctor", IlAttributes.MethodAttributes.Private | IlAttributes.MethodAttributes.Static
                | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateStatic(Module.CorLibTypeFactory.Void));
            TargetDefinition.Methods.Add(initializer); initializer.CilMethodBody = new CilMethodBody();
            TraceEvent(initializer.CilMethodBody.Instructions, 1);
            if (throws)
            {
                var failure = Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void, [Module.CorLibTypeFactory.String]));
                initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ldstr, "original static constructor failure");
                initializer.CilMethodBody.Instructions.Add(CilOpCodes.Newobj, failure); initializer.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
            }
            else initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }

        public void UseReferenceConstructor()
        {
            Constructor.Parameters[0].ParameterType = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
            var ctor = TargetDefinition.Methods.Single(m => m.Name == ".ctor");
            ctor.Signature!.ParameterTypes[0] = Module.CorLibTypeFactory.Int32.MakeByReferenceType();
            var il = ctor.CilMethodBody!.Instructions; il.Clear();
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, Module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void)));
            TraceEvent(il, 3); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldc_I4, 123); il.Add(CilOpCodes.Stind_I4);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4, 7); il.Add(CilOpCodes.Stfld, TargetDefinition.Fields.Single(f => f.Name == "Value")); il.Add(CilOpCodes.Ret);
        }

        public Assembly[] CompileSelfInitializer(bool throws)
        {
            var effects = Module.TopLevelTypes.Single(type => type.FullName == "Tests.Effects");
            var last = new FieldDefinition("Last", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, Module.CorLibTypeFactory.Object);
            effects.Fields.Add(last);
            var snapshot = new FieldDefinition("Snapshot", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, Module.CorLibTypeFactory.Int32);
            effects.Fields.Add(snapshot);
            var effectsContext = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Effects", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            effectsContext.PutExtraData("AsmResolverType", effects);
            var lastContext = new InjectedFieldAnalysisContext("Last", app.SystemTypes.SystemObjectType, FieldAttributes.Public | FieldAttributes.Static, effectsContext);
            effectsContext.Fields.Add(lastContext); lastContext.PutExtraData("AsmResolverField", last);
            var snapshotContext = new InjectedFieldAnalysisContext("Snapshot", app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static, effectsContext);
            effectsContext.Fields.Add(snapshotContext); snapshotContext.PutExtraData("AsmResolverField", snapshot);
            var valueContext = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, Owner);
            valueContext.PutExtraData("AsmResolverField", TargetDefinition.Fields.Single(field => field.Name == "Value"));
            var storage = new FieldReference(lastContext, new LocalVariable("effects", new Register(null, "effects"), effectsContext), 0);
            var recorded = new LocalVariable("recorded", new Register(null, "recorded"), app.SystemTypes.SystemInt32Type);
            var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(Owner, Owner.DeclaringAssembly));
            var allocation = Allocation(); allocation.SetOperand(1, klass);
            var instructions = new List<Instruction> { new(0, OpCode.Call, Record, recorded), new(1, OpCode.Move, klass, Owner), allocation,
                new(3, OpCode.Move, storage, Object), new(4, OpCode.RunClassConstructor, Owner), new(5, OpCode.Call, Record, recorded),
                new(6, OpCode.Move, new FieldReference(snapshotContext, new LocalVariable("effects", new Register(null, "effects"), effectsContext), 0), new FieldReference(valueContext, Object, 0)) };
            if (throws)
            {
                var failure = new InjectedMethodAnalysisContext(effectsContext, "Fail", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, []);
                var definition = new MethodDefinition("Fail", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(Module.CorLibTypeFactory.Void));
                effects.Methods.Add(definition); failure.PutExtraData("AsmResolverMethod", definition); definition.CilMethodBody = new CilMethodBody();
                var exception = Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void, [Module.CorLibTypeFactory.String]));
                definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldstr, "original static constructor failure");
                definition.CilMethodBody.Instructions.Add(CilOpCodes.Newobj, exception); definition.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
                instructions.Add(new Instruction(6, OpCode.CallVoid, failure));
            }
            instructions.Add(new Instruction(7, OpCode.Return));
            var context = new InjectedMethodAnalysisContext(Owner, ".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Private | MethodAttributes.Static, [])
                { Locals = [Object, klass, recorded], ParameterLocals = [], ControlFlowGraph = new ISILControlFlowGraph(instructions) };
            Owner.Methods.Add(context);
            var initializer = new MethodDefinition(".cctor", IlAttributes.MethodAttributes.Private | IlAttributes.MethodAttributes.Static
                | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateStatic(Module.CorLibTypeFactory.Void));
            TargetDefinition.Methods.Add(initializer); context.PutExtraData("AsmResolverMethod", initializer);
            LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
            IlGenerator.GenerateIl(context, initializer);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            return Compile(new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
                [app.SystemTypes.SystemInt32Type]) { Locals = [Parameter], ParameterLocals = [Parameter], ControlFlowGraph = new ISILControlFlowGraph([
                    new Instruction(0, OpCode.RunClassConstructor, Owner), new Instruction(1, OpCode.Return, storage)]) }, true);
        }

        private void TraceEvent(CilInstructionCollection il, int digit)
        {
            il.Add(CilOpCodes.Ldsfld, trace); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul);
            il.Add(CilOpCodes.Ldc_I4, digit); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, trace);
        }

        public Instruction Allocation() => new(0, OpCode.Newobj, Object, Owner);
        public Instruction Return() => new(0, OpCode.Return, Object);
        public Instruction ConstructorCall(params IOperand[] arguments) => new(0, OpCode.CallVoid, new List<IOperand> { Constructor, Object }.Concat(arguments).ToList());
        public MethodAnalysisContext Context(List<Instruction> instructions, params LocalVariable[] extra)
        {
            for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
            return new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
                [app.SystemTypes.SystemInt32Type]) { Locals = new[] { Object, Parameter }.Concat(extra).ToList(), ParameterLocals = [Parameter],
                ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        }
        public int Value(object instance) => (int)instance.GetType().GetField("Value")!.GetValue(instance)!;
        public int Trace(Assembly loaded) => (int)loaded.GetType("Tests.Effects")!.GetField("Trace")!.GetValue(null)!;
        public object? Run(Assembly loaded, int value) => loaded.GetType("Tests.Caller")!.GetMethod("Run")!.Invoke(null, [value]);

        public Assembly[] Compile(MethodAnalysisContext context, bool csharp, bool originalFramework = false)
        {
            var caller = new TypeDefinition("Tests", "Caller", IlAttributes.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type); Module.TopLevelTypes.Add(caller);
            var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                MethodSignature.CreateStatic(Module.CorLibTypeFactory.Object, [Module.CorLibTypeFactory.Int32])); caller.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
            var direct = Assembly.Load(bytes);
            if (!csharp) return [direct];
            if (originalFramework)
                return [direct, Assembly.Load(RecompileOriginalFramework(bytes,
                    app.SystemTypes.SystemObjectType.GetExtraData<TypeDefinition>("AsmResolverType")!.DeclaringModule!.Assembly!))];
            var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            var resolver = new UniversalAssemblyResolver("Allocation.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
            using var pe = new PEFile("Allocation.dll", new MemoryStream(bytes));
            var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
            var compilation = CSharpCompilation.Create("AllocationSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
                new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Runtime.Serialization.Formatters.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var output = new MemoryStream(); var emit = compilation.Emit(output);
            Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
            return [direct, Assembly.Load(output.ToArray())];
        }
    }
}
