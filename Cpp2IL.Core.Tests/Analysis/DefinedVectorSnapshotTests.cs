using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class DefinedVectorSnapshotTests
{
    [TestCase(8, false)]
    [TestCase(12, false)]
    [TestCase(8, true)]
    [TestCase(12, true)]
    public void WideValueSnapshotsPreserveFloatingFlagsBeforeOverlappingStores(int offset, bool overwrite)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires native Linux x64.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var memory = Marshal.AllocHGlobal(64);
        try
        {
            var values = new uint[] { 0, 0x80000000, 1, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC12345, 0x7F812345 };
            for (var condition = 0; condition < 16; condition++)
            {
                var program = Convert.FromHexString("0F1009" + (overwrite ? "C741" + offset.ToString("X2") + "78563412" : "")
                    + "0FC6C9" + (offset == 8 ? "AA" : "FF") + "0F2E0A0F" + (0x90 + condition).ToString("X2") + "C00FB6C0C3");
                var image = Compile(app, program);
                using var cpu = new X86PointerMemoryTests.NativeProgram(program);
                var native = Marshal.GetDelegateForFunctionPointer<NativeCompare>(cpu.Address);
                foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var loaded = Assembly.Load(binary); var valueType = loaded.GetType("Tests.Value")!;
                    Assert.That(Marshal.SizeOf(valueType), Is.EqualTo(24));
                    var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    object MakeValue(byte[] bytes, int start)
                    {
                        var result = Activator.CreateInstance(valueType)!;
                        for (var part = 0; part < 2; part++)
                        {
                            var field = valueType.GetFields().OrderBy(field => field.Name).ElementAt(part);
                            var vector = Activator.CreateInstance(field.FieldType)!;
                            for (var lane = 0; lane < 3; lane++) field.FieldType.GetField(new[] { "x", "y", "z" }[lane])!.SetValue(vector,
                                BitConverter.Int32BitsToSingle(BitConverter.ToInt32(bytes, start + part * 12 + lane * 4)));
                            field.SetValue(result, vector);
                        }
                        return result;
                    }
                    foreach (var left in values) foreach (var right in values)
                    {
                        var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 37 + condition)).ToArray();
                        BitConverter.GetBytes(left).CopyTo(before, offset); BitConverter.GetBytes(right).CopyTo(before, 24);
                        Marshal.Copy(before, 0, memory, before.Length); var expected = native(memory, memory + 24);
                        var expectedBytes = new byte[64]; Marshal.Copy(memory, expectedBytes, 0, expectedBytes.Length);
                        Marshal.Copy(before, 0, memory, before.Length);
                        object[] arguments = [MakeValue(before, 0), MakeValue(before, 24)];
                        Assert.That(run.Invoke(null, arguments), Is.EqualTo(expected));
                        var actualBytes = before.ToArray();
                        for (var side = 0; side < 2; side++) for (var part = 0; part < 2; part++)
                        {
                            var field = valueType.GetFields().OrderBy(field => field.Name).ElementAt(part); var vector = field.GetValue(arguments[side])!;
                            for (var lane = 0; lane < 3; lane++) BitConverter.GetBytes(BitConverter.SingleToInt32Bits((float)field.FieldType.GetField(new[] { "x", "y", "z" }[lane])!.GetValue(vector)!))
                                .CopyTo(actualBytes, side * 24 + part * 12 + lane * 4);
                        }
                        Assert.That(actualBytes, Is.EqualTo(expectedBytes));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    private static byte[] Compile(ApplicationAnalysisContext app, byte[] program)
    {
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Bounds")!;
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("VectorSnapshots" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("VectorSnapshots.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        foreach (var storageType in new[] { vector, value })
        {
            var definition = new TypeDefinition("Tests", storageType == value ? "Value" : "Vector", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(definition); storageType.PutExtraData("AsmResolverType", definition);
            foreach (var field in storageType.Fields.Where(field => !field.IsStatic))
            {
                var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
                definition.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
            }
        }
        var pointer = new ByRefTypeAnalysisContext(value);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [pointer, pointer]);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program)); var body = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)program.Length) body.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, body));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context); StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [pointer.ToTypeSignature(), pointer.ToTypeSignature()])); calls.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeCompare(IntPtr left, IntPtr right);
}
