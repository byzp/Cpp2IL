using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class LateCallResultTypeTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Setup()
    { app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); }

    [TestCase(false)]
    [TestCase(true)]
    public void LateBooleanCallKeepsSingleEvaluationAndExceptionsInIlAndUnchangedSource(bool broadObject)
    {
        var fixture = Fixture(broadObject);
        Assert.That(LocalVariables.ResolveLateCallResultTypes(fixture.Method), Is.True);
        Assert.That(LocalVariables.ResolveLateCallResultTypes(fixture.Method), Is.False);
        var image = Emit(fixture);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var run = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var value in new[] { false, true, true, false })
            {
                var calls = 0;
                Func<bool> callback = () => { calls++; GC.Collect(2, GCCollectionMode.Forced, true, true); return value; };
                Assert.That(run.Invoke(null, [callback]), Is.EqualTo(value ? 1 : 0));
                Assert.That(calls, Is.EqualTo(1));
            }
            var marker = new ApplicationException("producer marker"); var observed = 0;
            Func<bool> fail = () => { observed++; throw marker; };
            var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [fail]));
            Assert.That(error!.InnerException, Is.SameAs(marker)); Assert.That(observed, Is.EqualTo(1));
            Assert.That(() => run.Invoke(null, [null]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExactLateResultsPreserveIntegerBitsAndReferenceIdentity(bool reference)
    {
        var returnedType = reference ? app.SystemTypes.SystemStringType : app.SystemTypes.SystemInt32Type;
        var function = new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Func`1")!, [returnedType]);
        var target = new ConcreteGenericMethodAnalysisContext(function.GenericType.Methods.Single(method => method.Name == "Invoke"), function.GenericArguments, []);
        var callback = new LocalVariable("callback", new Register(null, "callback"), function) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemObjectType);
        var call = new Instruction(0, OpCode.Call, target, result, callback) { IsVirtualCall = true };
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", returnedType,
            MethodAttributes.Public | MethodAttributes.Static, [function])
        { Locals = [callback, result], ParameterLocals = [callback], ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]) };
        Assert.That(LocalVariables.ResolveLateCallResultTypes(method), Is.True);
        var image = Emit(new State(method, call, result));
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var run = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            if (reference)
                foreach (var value in new[] { null, new string('v', 4), new string('v', 37) })
                {
                    var calls = 0; Func<string?> produce = () => { calls++; GC.Collect(2, GCCollectionMode.Forced, true, true); return value; };
                    Assert.That(run.Invoke(null, [produce]), Is.SameAs(value)); Assert.That(calls, Is.EqualTo(1));
                }
            else
                foreach (var value in new[] { int.MinValue, int.MaxValue, -1, 0, 0x12345678 })
                {
                    var calls = 0; Func<int> produce = () => { calls++; return value; };
                    Assert.That(run.Invoke(null, [produce]), Is.EqualTo(value)); Assert.That(calls, Is.EqualTo(1));
                }
        }
    }

    [TestCase("second writer")]
    [TestCase("parameter")]
    [TestCase("receiver")]
    [TestCase("method metadata")]
    [TestCase("storage")]
    [TestCase("integer view")]
    [TestCase("address taken")]
    [TestCase("indirect")]
    [TestCase("hidden buffer")]
    public void UnprovedOrAlreadyTypedResultsRemainUnchanged(string mutation)
    {
        var fixture = Fixture(true); var graph = fixture.Method.ControlFlowGraph!;
        var block = graph.Blocks.Single(block => block.Instructions.Contains(fixture.Call));
        switch (mutation)
        {
            case "second writer": block.Instructions.Insert(0, new Instruction(10, OpCode.Move, fixture.Result, new Immediate(0))); break;
            case "parameter": fixture.Result.ParameterIndex = 0; break;
            case "receiver": fixture.Result.IsThis = true; break;
            case "method metadata": fixture.Result.IsMethodInfo = true; break;
            case "storage": var register = fixture.Result.Register; register.IsStorage = true; fixture.Result.Register = register; break;
            case "integer view": fixture.Result.Type = app.SystemTypes.SystemInt64Type; break;
            case "address taken": block.Instructions.Insert(0, new Instruction(10, OpCode.Move, new LocalVariable("address", new Register(null, "address")), new AddressOf(fixture.Result))); break;
            case "indirect": fixture.Call.OpCode = OpCode.IndirectCall; break;
            case "hidden buffer": fixture.Call.HasNativeReturnBuffer = true; break;
        }
        var before = string.Join('\n', graph.Instructions); var type = fixture.Result.Type; var locals = fixture.Method.Locals.ToArray();
        Assert.That(LocalVariables.ResolveLateCallResultTypes(fixture.Method), Is.False);
        Assert.That(fixture.Result.Type, Is.SameAs(type)); Assert.That(string.Join('\n', graph.Instructions), Is.EqualTo(before));
        Assert.That(fixture.Method.Locals, Is.EqualTo(locals));
    }

    private State Fixture(bool broadObject)
    {
        var core = app.AssembliesByName["mscorlib"];
        var function = new GenericInstanceTypeAnalysisContext(core.GetTypeByFullName("System.Func`1")!, [app.SystemTypes.SystemBooleanType]);
        var target = new ConcreteGenericMethodAnalysisContext(function.GenericType.Methods.Single(method => method.Name == "Invoke"), function.GenericArguments, []);
        var callback = new LocalVariable("callback", new Register(null, "callback"), function) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), broadObject ? app.SystemTypes.SystemObjectType : null);
        var flag = new LocalVariable("zero", new Register(null, "ZF"), app.SystemTypes.SystemBooleanType);
        var call = new Instruction(0, OpCode.Call, target, result, callback) { IsVirtualCall = true };
        var empty = new Instruction(4, OpCode.Return, new Immediate(0));
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [function])
        { Locals = [callback, result, flag], ParameterLocals = [callback], ControlFlowGraph = new ISILControlFlowGraph([call,
            new Instruction(1, OpCode.IntegerTestFlag, flag, result, result, new Immediate(8), new Immediate(0)),
            new Instruction(2, OpCode.ConditionalJump, empty, flag), new Instruction(3, OpCode.Return, new Immediate(1)), empty]) };
        return new(method, call, result);
    }

    private static byte[] Emit(State fixture)
    {
        var assembly = new AssemblyDefinition("LateResults" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("LateResults.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(fixture.Method.ReturnType.ToTypeSignature(), fixture.Method.ParameterLocals.Select(local => local.Type!.ToTypeSignature()).ToArray())); owner.Methods.Add(run);
        IlGenerator.GenerateIlDirect(fixture.Method, run);
        Assert.That(fixture.Method.AnalysisWarnings, Is.Empty); Assert.That(fixture.Method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
    }

    private sealed record State(InjectedMethodAnalysisContext Method, Instruction Call, LocalVariable Result);
}
