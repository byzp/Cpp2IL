using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using System.Threading;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86ObservedStackBarrierTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        RequireNative();
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("overlapping read")]
    [TestCase("register zero")]
    [TestCase("aliased read")]
    [TestCase("aliased copy")]
    [TestCase("partial write")]
    [TestCase("captured read")]
    [TestCase("whole word")]
    [TestCase("bypass")]
    [TestCase("byte read")]
    [TestCase("byte write")]
    [TestCase("both paths")]
    public void ZeroOrRetainsObservedStackBytesAddressesAndCapturedValues(string kind)
    {
        var body = kind switch
        {
            "register zero" => "53 48 83 ec 20 48 89 14 24 33 db f0 48 09 1c 24 8b 44 24 02 48 83 c4 20 5b c3",
            "aliased read" => "48 83 ec 28 48 89 14 24 4c 8d 0c 24 f0 83 0c 24 00 41 8b 41 02 48 83 c4 28 c3",
            "aliased copy" => "48 83 ec 28 48 89 14 24 4c 8d 0c 24 f0 83 0c 24 00 41 8b 41 02 89 01 48 83 c4 28 c3",
            "partial write" => "48 83 ec 28 48 89 14 24 f0 83 0c 24 00 44 89 44 24 02 48 8b 04 24 48 83 c4 28 c3",
            "captured read" => "48 83 ec 28 48 89 14 24 8b 44 24 02 f0 83 0c 24 00 44 89 44 24 02 48 83 c4 28 c3",
            "whole word" => "48 83 ec 28 48 89 14 24 f0 83 0c 24 00 48 8b 04 24 48 83 c4 28 c3",
            "bypass" => "48 83 ec 28 48 89 14 24 4d 85 c0 75 05 f0 83 0c 24 00 4c 8d 0c 24 41 8b 41 02 48 83 c4 28 c3",
            "byte read" => "48 83 ec 28 48 89 14 24 f0 83 0c 24 00 0f b6 44 24 03 48 83 c4 28 c3",
            "byte write" => "48 83 ec 28 48 89 14 24 f0 83 0c 24 00 44 88 44 24 03 48 8b 04 24 48 83 c4 28 c3",
            "both paths" => "48 83 ec 28 4d 85 c0 74 06 48 89 14 24 eb 04 4c 89 04 24 f0 83 0c 24 00 4c 8d 0c 24 49 8b 01 48 83 c4 28 c3",
            _ => "48 83 ec 28 48 89 14 24 f0 83 0c 24 00 8b 44 24 02 48 83 c4 28 c3",
        };
        var runs = Compile(body);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(body));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        long[] patterns = [0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue,
            0x123456789abcdefL, 0x7fa0000180000000L, unchecked((long)0xffa0000100000001UL)];
        foreach (var input in patterns)
        foreach (var replacement in patterns)
        foreach (var run in runs)
        {
            var expected = kind switch
            {
                "whole word" => input,
                "partial write" => unchecked((long)(((ulong)input & ~(0xffffffffUL << 16)) | ((ulong)(uint)replacement << 16))),
                "byte read" => (long)(byte)((ulong)input >> 24),
                "byte write" => unchecked((long)(((ulong)input & ~(0xffUL << 24)) | ((ulong)(byte)replacement << 24))),
                "both paths" => replacement == 0 ? 0 : input,
                _ => (long)(uint)((ulong)input >> 16),
            };
            var original = Enumerable.Range(0, 32).Select(index => (byte)(index * 37 + 11)).ToArray();
            var output = (byte[])original.Clone();
            var untouched = (byte[])original.Clone();
            fixed (byte* first = original, second = output)
            {
                Assert.That(native(first + 8, input, replacement), Is.EqualTo(expected));
                Assert.That(run(second + 8, input, replacement), Is.EqualTo(expected));
            }
            if (kind == "aliased copy") BitConverter.GetBytes((uint)expected).CopyTo(untouched, 8);
            Assert.That(original, Is.EqualTo(untouched));
            Assert.That(output, Is.EqualTo(original), "the fence cannot change stack data or the copied word's neighbors");
        }
    }

    [TestCase("48 83 ec 28 f0 83 0c 24 00 8b 04 24 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 f0 83 0c 24 00 8b 44 24 fe 48 83 c4 28 c3")]
    [TestCase("48 83 ec 28 4d 85 c0 74 04 48 89 14 24 f0 83 0c 24 00 4c 8d 0c 24 49 8b 01 48 83 c4 28 c3")]
    public void AZeroOrFenceCannotInitializeAnUnwrittenOrOutOfFrameRead(string program)
        => Assert.That(() => Compile(program), Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized"));

    [Test]
    public void AStackAddressDoesNotWeakenPublicationOrderingInNativeIlOrUnchangedSource()
    {
        const string body = "48 83 ec 28 4c 8d 4c 24 10 48 89 11 f0 83 0c 24 00 48 89 51 08 48 89 d0 48 83 c4 28 c3";
        var runs = Compile(body);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(body));
        var native = Marshal.GetDelegateForFunctionPointer<Operation>(cpu.Address);
        var state = Marshal.AllocHGlobal(24);
        try
        {
            foreach (var run in runs.Prepend(native))
            {
                var words = (long*)state;
                for (var index = 0; index < 3; index++) words[index] = 0;
                using var cancellation = new CancellationTokenSource();
                var reader = Task.Run(() =>
                {
                    for (var round = 1; round <= 1000; round++)
                    {
                        if (!SpinWait.SpinUntil(() => Volatile.Read(ref words[1]) == round || cancellation.IsCancellationRequested, TimeSpan.FromSeconds(20)))
                            throw new TimeoutException("Publication did not reach the reader");
                        if (cancellation.IsCancellationRequested) return;
                        if (Volatile.Read(ref words[0]) != round) throw new InvalidOperationException("Payload was published after its ready word");
                        Volatile.Write(ref words[2], round);
                    }
                });
                try
                {
                    for (var round = 1; round <= 1000; round++)
                    {
                        Assert.That(run((byte*)state, round, 0), Is.EqualTo(round));
                        Assert.That(SpinWait.SpinUntil(() => Volatile.Read(ref words[2]) == round || reader.IsCompleted,
                            TimeSpan.FromSeconds(20)) && Volatile.Read(ref words[2]) == round, Is.True);
                    }
                }
                finally
                {
                    cancellation.Cancel();
                    reader.GetAwaiter().GetResult();
                }
            }
        }
        finally { Marshal.FreeHGlobal(state); }
    }

    private Operation[] Compile(string program)
    {
        var bytes = Hex(program);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var before = native.ToArray();
        Assert.That(X86StackBarrierRecovery.Find(native), Has.Count.EqualTo(1));
        Assert.That(native, Is.EqualTo(before));
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var parameters = new[] { pointer, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type };
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, parameters);
        context.RawBytes = new BinarySlice(bytes);
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context);
        DeadCodeEliminator.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var assembly = new AssemblyDefinition("ObservedStack" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ObservedStack.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, parameters.Select(parameter => parameter.ToTypeSignature()).ToArray())); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.ControlFlowGraph.Instructions.Count(instruction => instruction.OpCode == OpCode.MemoryBarrier), Is.EqualTo(1));
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.AtomicOr), Is.False);
        Assert.That(method.CilMethodBody!.Instructions.Count(instruction => instruction.Operand is IMethodDescriptor { Name: var name }
            && name == "MemoryBarrier"), Is.EqualTo(1));
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var source = NativeScalarStackStorageTests.Recompile(image);
        return new[] { image, source }.Select(binary => (Operation)Reflection.Assembly.Load(binary).GetType("Tests.Calls")!
            .GetMethod("Run")!.CreateDelegate(typeof(Operation))).ToArray();
    }

    private static byte[] Hex(string text) => Convert.FromHexString(text.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Operation(byte* output, long value, long replacement);
}
