using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Utils;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86RecursiveRegisterInputTests
{
    [TestCase("e8fbffffffc3", true)]
    [TestCase("e8fbffffff498bc0c3", false)]
    [TestCase("85c97409e8f7ffffff498bc0c3c3", false)]
    [TestCase("e8fbffffff41b001498bc0c3", false)]
    [TestCase("e8fbffffff45b800000000498bc0c3", true)]
    [TestCase("e8fbffffffffd0c3", false)]
    [TestCase("e8fbffffffcc", false)]
    [TestCase("e8fbffffff488b01c3", true)]
    public void EveryPathInARecursiveGraphMustStopReadingTheIncomingRegister(string hex, bool expected)
    {
        var proof = Inputs(Decode(hex, 0x1000));
        Assert.That(proof.DoesNotRead(0x1000, N.Register.R8), Is.EqualTo(expected));
        Assert.That(proof.DoesNotRead(0x1000, N.Register.R8), Is.EqualTo(expected), "cached non-use agrees");
        Assert.That(proof.DoesNotRead(0x1000, N.Register.XMM0), Is.False, "an unwritten floating return cannot disappear");
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void MutuallyRecursiveCalleesMustAllIgnoreTheInput(bool observed, bool expected)
    {
        var a = Decode("e8fb0f0000c3", 0x1000);
        var b = Decode("e8fbefffff" + (observed ? "498bc0" : "") + "c3", 0x2000);
        var proof = Inputs(a.Concat(b));
        Assert.That(proof.DoesNotRead(0x1000, N.Register.R8), Is.EqualTo(expected));
        Assert.That(proof.DoesNotRead(0x2000, N.Register.R8), Is.EqualTo(expected));
    }

    [Test]
    public void FailedRecursiveDependenciesCannotPublishProvisionalClobberSummaries()
    {
        var a = Decode("e8fb0f0000498bc0c3", 0x1000);
        var b = Decode("e8fbefffff4531c0c3", 0x2000);
        var proof = Inputs(a.Concat(b));
        Assert.That(proof.DoesNotRead(0x1000, N.Register.R8), Is.False);
        Assert.That(proof.DoesNotRead(0x2000, N.Register.R8), Is.False,
            "the callee's later zero cannot erase a read in its recursive dependency");
        Assert.That(proof.DoesNotRead(0x1000, N.Register.R8), Is.False);
    }

    [Test]
    public void RecursiveNonUseDoesNotMeanThatTheCalleeOverwritesTheRegister()
    {
        var recursive = Decode("85c97405e8f7ffffffc3", 0x2000);
        var caller = Decode("e8fb0f0000498bc0c3", 0x1000);
        var proof = Inputs(recursive.Concat(caller));
        Assert.That(proof.DoesNotRead(0x2000, N.Register.R8), Is.True);
        Assert.That(proof.DoesNotRead(0x1000, N.Register.R8), Is.False,
            "the returning recursive callee can preserve the old input");
    }

    [TestCase(false, false)]
    [TestCase(true, true)]
    public void RecursiveImportEffectsRequireTheRealArgumentContract(bool knownImport, bool expected)
    {
        var body = Decode("e8fbffffffff1500000000c3", 0x1000);
        var map = body.ToDictionary(instruction => instruction.IP);
        var proof = new X86RegisterInputs(address => map.GetValueOrDefault(address), importedCallDoesNotRead:
            (instruction, register) => knownImport && instruction.FlowControl == N.FlowControl.IndirectCall && register == N.Register.R8);
        Assert.That(proof.DoesNotRead(0x1000, N.Register.R8), Is.EqualTo(expected));
    }

    [Test]
    public void AClosedGraphStillRequiresCompleteInstructionsWithinItsBudget()
    {
        var body = Decode("e8fbffffffc3", 0x1000).ToDictionary(instruction => instruction.IP);
        var small = new X86RegisterInputs(address => body.GetValueOrDefault(address), maximumInstructions: 1);
        Assert.That(small.DoesNotRead(0x1000, N.Register.R8), Is.False);
        var missing = Inputs(body.Values.Where(instruction => instruction.Mnemonic != N.Mnemonic.Ret));
        Assert.That(missing.DoesNotRead(0x1000, N.Register.R8), Is.False);
        Assert.That(Inputs(body.Values).DoesNotRead(0x1000, N.Register.R8), Is.True);
    }

    [Test]
    public void RecursiveCallsKeepTheirReturnAndReferenceEffectsInNativeIlAndUnchangedCSharp()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var byref = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [byref, app.SystemTypes.SystemInt64Type]);
        var calleeBytes = Convert.FromHexString("4885D27E174883EC2848FFCAE8EFFFFFFF4883C42848FF0148FFC0C3488B01C3");
        var callerBytes = Convert.FromHexString("4883EC28E8370000004883C428C3");
        var callee = Decode(Convert.ToHexString(calleeBytes), 64); var proof = Inputs(callee);
        Assert.That(proof.DoesNotRead(64, N.Register.R8), Is.True);
        var assembly = new AssemblyDefinition("RecursiveInputs" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("RecursiveInputs.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Calls", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        MethodDefinition Definition(string name, bool extra)
        {
            var parameters = new List<TypeSignature> { module.CorLibTypeFactory.Int64.MakeByReferenceType(), module.CorLibTypeFactory.Int64 };
            if (extra) parameters.Add(module.CorLibTypeFactory.Int64);
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, parameters)); type.Methods.Add(method); return method;
        }
        var targetDefinition = Definition("Target", false); target.PutExtraData("AsmResolverMethod", targetDefinition);
        Lift(target, callee, context =>
        {
            var recursive = context.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
            CallArgumentTrimmer.Run(context, proof);
            Assert.That(recursive.NativeArgumentRegisters, Does.Not.Contain("r8"));
            recursive.SetOperand(0, target); CallArgumentTrimmer.Run(context);
        });
        IlGenerator.GenerateIl(target, targetDefinition);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [byref, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
        Lift(caller, Decode(Convert.ToHexString(callerBytes), 0), context =>
        {
            var call = context.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
            CallArgumentTrimmer.Run(context, proof);
            Assert.That(call.NativeArgumentRegisters, Does.Not.Contain("r8"));
            Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(call), "the recursive call remains an observable operation");
            call.SetOperand(0, target); CallArgumentTrimmer.Run(context);
        });
        IlGenerator.GenerateIl(caller, Definition("Run", true));
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        using var cpu = new X86PointerMemoryTests.NativeProgram(callerBytes.Concat(Enumerable.Repeat((byte)0x90, 64 - callerBytes.Length)).Concat(calleeBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        foreach (var image in new[] { binary, rebuilt })
        {
            var run = (Operation)System.Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Operation));
            foreach (var depth in new[] { -1L, 0, 1, 4, 20 })
            foreach (var initial in new[] { long.MinValue, -1L, 0, long.MaxValue })
            foreach (var unused in new[] { long.MinValue, 0L, long.MaxValue })
            {
                var expected = initial; var actual = initial;
                Assert.That(run(ref actual, depth, unused), Is.EqualTo(native(ref expected, depth, unused)));
                Assert.That(actual, Is.EqualTo(expected));
                Assert.That(actual, Is.EqualTo(unchecked(initial + Math.Max(0, depth))));
            }
        }
    }

    private static void Lift(MethodAnalysisContext method, IReadOnlyList<N.Instruction> body, Action<MethodAnalysisContext>? bind = null)
    {
        method.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(method, body));
        method.ParameterOperands = new X64CallingConventionResolver().ResolveForManagedAtEntry(method).ToList();
        StackAnalyzer.Analyze(method); method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); FlagConditionRecovery.Run(method); DeadCodeEliminator.Run(method);
        MetadataResolver.ResolveAll(method); bind?.Invoke(method); LocalVariables.ResolveTypesAndFields(method); DeadCodeEliminator.Run(method); SsaSimplifier.Run(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method);
    }
    private static X86RegisterInputs Inputs(IEnumerable<N.Instruction> body)
    {
        var map = body.ToDictionary(instruction => instruction.IP);
        return new X86RegisterInputs(address => map.TryGetValue(address, out var instruction) ? instruction : null);
    }
    private static N.Instruction[] Decode(string hex, ulong address)
    {
        var bytes = Convert.FromHexString(hex); var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<N.Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode()); return result.ToArray();
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation(ref long value, long depth, long unused);
}
