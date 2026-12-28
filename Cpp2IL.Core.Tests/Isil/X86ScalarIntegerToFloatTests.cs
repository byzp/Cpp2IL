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
using Cpp2IL.Core.Utils.AsmResolver;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86ScalarIntegerToFloatTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void AScalarReturnConvertsTheSignedLowDwordInsteadOfItsBitPattern(bool unsigned)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var input = unsigned ? app.SystemTypes.SystemUInt64Type : app.SystemTypes.SystemInt64Type;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [input]);
        var bytes = Hex("66 0f 6e c1 0f 5b c0 c3");
        var assembly = Assembly(); var module = assembly.ManifestModule!;
        var type = new TypeDefinition("Tests", "Convert", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Single, [unsigned ? module.CorLibTypeFactory.UInt64 : module.CorLibTypeFactory.Int64]));
        type.Methods.Add(method); Lift(context, bytes); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var signedNative = Marshal.GetDelegateForFunctionPointer<Signed>(cpu.Address);
        var unsignedNative = Marshal.GetDelegateForFunctionPointer<Unsigned>(cpu.Address);
        foreach (var image in new[] { binary, recompiled })
        {
            var run = Reflection.Assembly.Load(image).GetType("Tests.Convert")!.GetMethod("Run")!;
            foreach (var value in new[] { 0L, 1, -1, int.MinValue, int.MaxValue, long.MinValue, long.MaxValue, 0x1234567887654321 })
            {
                var expected = unsigned ? unsignedNative(unchecked((ulong)value)) : signedNative(value);
                object argument = unsigned ? (object)unchecked((ulong)value) : value;
                var actual = (float)run.Invoke(null, [argument])!;
                Assert.That(BitConverter.SingleToInt32Bits(actual), Is.EqualTo(BitConverter.SingleToInt32Bits(expected)));
                Assert.That(actual, Is.EqualTo((float)unchecked((int)value)));
            }
        }
    }

    [Test]
    public void TheOriginalFloat3BroadcastShapeConvertsEachReturnedField()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        var assembly = Assembly(); var module = assembly.ManifestModule!;
        var vectorDefinition = new TypeDefinition("Tests", "Vector3", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(vectorDefinition); vector.PutExtraData("AsmResolverType", vectorDefinition);
        foreach (var field in fields)
        {
            var definition = new FieldDefinition(field.Name, FieldAttributes.Public, module.CorLibTypeFactory.Single);
            vectorDefinition.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var calls = new TypeDefinition("Tests", "Convert", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(vectorDefinition.ToTypeSignature(), [module.CorLibTypeFactory.Int32])); calls.Methods.Add(method);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", vector,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt32Type]);
        var bytes = Hex("66 0f 6e c2 0f 5b c0 f3 0f 11 01 f3 0f 11 41 04 f3 0f 11 41 08 48 89 c8 c3");
        Lift(context, bytes); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var native = Marshal.GetDelegateForFunctionPointer<Broadcast>(cpu.Address);
        var storage = Marshal.AllocHGlobal(12);
        try
        {
            foreach (var image in new[] { binary, recompiled })
            foreach (var value in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
            {
                Assert.That(native(storage, value), Is.EqualTo(storage));
                var result = Reflection.Assembly.Load(image).GetType("Tests.Convert")!.GetMethod("Run")!.Invoke(null, [value])!;
                foreach (var field in fields)
                    Assert.That(BitConverter.SingleToInt32Bits((float)result.GetType().GetField(field.Name)!.GetValue(result)!),
                        Is.EqualTo(Marshal.ReadInt32(storage, field.Offset)), field.Name);
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("66 0f 6e c1 0f 5b c0 0f 11 02 c3")]
    [TestCase("66 0f 6e c1 0f 5b c0 f2 0f 11 02 c3")]
    [TestCase("66 0f 6e c1 0f 5b c0 0f 28 c8 f3 0f 11 0a c3", true)]
    [TestCase("0f 5b c0 f3 0f 11 02 c3")]
    [TestCase("0f 5b 01 f3 0f 11 02 c3")]
    [TestCase("66 0f 6e c1 0f 5b c0 ff d0 c3")]
    [TestCase("66 0f 6e c1 0f 5b c0 74 03 0f 11 02 c3")] // branch reaching packed movups [rdx], xmm0
    [TestCase("eb 04 66 0f 6e c1 0f 5b c0 f3 0f 11 02 c3")]
    public void PackedConversionRequiresProvenScalarConsumers(string program, bool scalarOnly = false)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Unproven", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt32Type]);
        var body = Decode(Hex(program)); var isil = new X86InstructionSet().ConvertMethodInstructions(context, body);
        Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.EqualTo(!scalarOnly));
        if (scalarOnly) Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.Int32ToFloatSingle), Is.True);
    }

    [Test]
    public void CfgAwareCvtdq2psSqrtAndPsrldqMovdLiftCleanly()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var singleCtx = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Calc", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt32Type]);
        // test edx, edx; je +9 (skip); movd xmm0, ecx; cvtdq2ps xmm0, xmm0; sqrtss xmm0, xmm0; ret
        var body = Decode(Hex("85 d2 74 0b 66 0f 6e c1 0f 5b c0 f3 0f 51 c0 c3"));
        var isil = new X86InstructionSet().ConvertMethodInstructions(singleCtx, body);
        Assert.That(isil.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        Assert.That(isil.Any(i => i.OpCode == OpCode.Int32ToFloatSingle), Is.True);
        Assert.That(isil.Any(i => i.OpCode == OpCode.FloatSqrt), Is.True);

        // psrldq xmm0, 8; movd eax, xmm0; xorps xmm0, xmm0; ret
        var intCtx = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Shift", app.SystemTypes.SystemInt32Type,
            Reflection.MethodAttributes.Static, []);
        var shiftBody = Decode(Hex("66 0f 73 d8 08 66 0f 7e c0 0f 57 c0 c3"));
        var shiftIsil = new X86InstructionSet().ConvertMethodInstructions(intCtx, shiftBody);
        Assert.That(shiftIsil.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        Assert.That(shiftIsil.Any(i => i is { OpCode: OpCode.IntegerExtract, Operands: [_, _, Immediate { Value: 32 }, Immediate { Value: 64 }, Immediate { Value: 0 }] }), Is.True);
    }

    private static AssemblyDefinition Assembly()
    {
        var assembly = new AssemblyDefinition("IntegerSingle" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        assembly.Modules.Add(new ModuleDefinition("IntegerSingle.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))));
        return assembly;
    }
    private static void Lift(MethodAnalysisContext context, byte[] bytes)
    {
        var instructionSet = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, Decode(bytes)));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context); StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
    }
    private static Native.Instruction[] Decode(byte[] bytes)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); var result = new List<Native.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) result.Add(decoder.Decode()); return result.ToArray();
    }
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux()) Assert.Ignore("Requires x64 Linux native execution");
    }
    private delegate float Signed(long value);
    private delegate float Unsigned(ulong value);
    private delegate IntPtr Broadcast(IntPtr storage, int value);
}
