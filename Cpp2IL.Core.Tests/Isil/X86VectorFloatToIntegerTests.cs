using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using N = Iced.Intel;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Isil;

public class X86VectorFloatToIntegerTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(32, 32)]
    [TestCase(32, 64)]
    [TestCase(64, 32)]
    [TestCase(64, 64)]
    public void TruncationReadsOnlyTheOriginalLowLaneOfACompleteVector(int precision, int width)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var bytes = Convert.FromHexString("0F1001" + (precision == 32 ? "F3" : "F2") + (width == 64 ? "48" : "") + "0F2CC0C3");
        var image = Compile(bytes);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<Read>(cpu.Address);
        var memory = Marshal.AllocHGlobal(16);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = R.Assembly.Load(binary);
                var vector = loaded.GetType("Tests.Vector")!;
                var fields = vector.GetFields().OrderBy(field => field.MetadataToken).ToArray();
                var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var random = new Random(2781);
                var values = new ulong[] { 0, 1, ulong.MaxValue, 0x8000000000000000, 0x7FF0000000000000,
                    0xFFF0000000000000, 0x7FF0000000000001, 0x7FF800007FA00001, 0x3FF000003F800000,
                    0x41E000004F000000, 0xC1E00000CF000000, 0x43E000005F000000, 0xC3E00000DF000000 }
                    .Concat(Enumerable.Range(0, 128).Select(_ => unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue))));
                foreach (var bits in values)
                {
                    Marshal.WriteInt64(memory, unchecked((long)bits));
                    Marshal.WriteInt64(memory, 8, unchecked((long)0x7654321089ABCDEF));
                    var value = Activator.CreateInstance(vector)!;
                    for (var index = 0; index < fields.Length; index++)
                        fields[index].SetValue(value, BitConverter.Int32BitsToSingle(Marshal.ReadInt32(memory, index * 4)));
                    var expected = native(memory);
                    Assert.That(run.Invoke(null, [value]), Is.EqualTo(expected), $"{precision}/{width}: {bits:X16}");
                    Assert.That(Marshal.ReadInt64(memory, 8), Is.EqualTo(unchecked((long)0x7654321089ABCDEF)));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    private byte[] Compile(byte[] bytes)
    {
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector4")!;
        var assembly = new AssemblyDefinition("VectorTruncation" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("VectorTruncation.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Vector", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(model);
        value.PutExtraData("AsmResolverType", model);
        foreach (var field in value.Fields.Where(field => !field.IsStatic))
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            model.Fields.Add(member);
            field.PutExtraData("AsmResolverField", member);
        }
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [new ByRefTypeAnalysisContext(value)]);
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes));
        var native = new List<N.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = [new Register(null, "rcx")];
        StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(calls);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [model.ToTypeSignature().MakeByReferenceType()]));
        calls.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Read(IntPtr value);
}
