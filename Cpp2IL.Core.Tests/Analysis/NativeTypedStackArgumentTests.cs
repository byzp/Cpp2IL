using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeTypedStackArgumentTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup() { app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); }

    [TestCase("Boolean")]
    [TestCase("Byte")]
    [TestCase("SByte")]
    [TestCase("Int16")]
    [TestCase("UInt16")]
    [TestCase("Int32")]
    [TestCase("UInt32")]
    [TestCase("Int64")]
    [TestCase("UInt64")]
    [TestCase("Single")]
    [TestCase("Double")]
    [TestCase("Color32")]
    [TestCase("Pair")]
    [TestCase("AttributeTargets")]
    public void TypedCallConsumesItsDeclaredBytesAfterAnOverlappingNativeWrite(string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux())) Assert.Ignore("Requires an x64 native host.");
        var code = Program("48 89 4c 24 20 89 54 24 24");
        var runs = Compile(code, kind);
        var helper = Hex(kind switch {
            "Boolean" => "31 c0 80 7c 24 28 00 0f 95 c0 c3", "Byte" => "0f b6 44 24 28 c3", "SByte" => "48 0f be 44 24 28 c3",
            "Int16" => "48 0f bf 44 24 28 c3", "UInt16" => "0f b7 44 24 28 c3", "Int32" or "Single" or "AttributeTargets" => "48 63 44 24 28 c3",
            "UInt32" or "Color32" => "8b 44 24 28 c3", _ => "48 8b 44 24 28 c3" });
        using var cpu = new X86PointerMemoryTests.NativeProgram(code.Concat(Enumerable.Repeat((byte)0x90, 256 - code.Length)).Concat(helper).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Observe>(cpu.Address);
        long[] values = [0, 1, -1, 127, 128, 255, 256, 32768, 65535, int.MinValue, int.MaxValue, uint.MaxValue,
            long.MinValue, long.MaxValue, 0x7f812345, 0x7fc12345, 0x123456789abcdefL];
        foreach (var first in values) foreach (var second in values)
        {
            var payload = unchecked((uint)first | ((ulong)(uint)second << 32));
            var expected = kind switch {
                "Boolean" => (byte)payload == 0 ? 0L : 1L, "Byte" => (byte)payload, "SByte" => unchecked((sbyte)payload),
                "Int16" => unchecked((short)payload), "UInt16" => (ushort)payload, "Int32" or "Single" or "AttributeTargets" => unchecked((int)payload),
                "UInt32" or "Color32" => (long)(uint)payload, _ => unchecked((long)payload) };
            Assert.That(native(first, second, 0, 0), Is.EqualTo(expected));
            foreach (var run in runs) Assert.That(run.Invoke(null, [first, second, 0L, 0L]), Is.EqualTo(expected));
        }
    }

    [Test]
    public void AnExactByteArgumentDoesNotReadItsUnwrittenStackPadding()
    {
        var runs = Compile(Program("c6 44 24 20 03"), "Byte");
        foreach (var run in runs) Assert.That(run.Invoke(null, [0L, 0L, 0L, 0L]), Is.EqualTo(3L));
    }

    [Test]
    public void ADwordArgumentCannotReadThreeUnwrittenBytes()
        => Assert.That(() => Compile(Program("c6 44 24 20 03 89 54 24 24"), "Int32"),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized byte"));

    private MethodInfo[] Compile(byte[] bytes, string kind)
    {
        AssemblyDefinition assembly; ModuleDefinition module; TypeAnalysisContext scalar;
        if (kind is "Color32" or "Pair")
        {
            var fixture = NativeScalarRegisterValueTests.BuildModel(app, kind == "Pair" ? "pair" : "color");
            assembly = fixture.Assembly; module = fixture.Module; scalar = fixture.Value;
        }
        else
        {
            scalar = app.AssembliesByName["mscorlib"].GetTypeByFullName("System." + kind)!;
            assembly = new AssemblyDefinition("TypedStack" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            module = new ModuleDefinition("TypedStack.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        }
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 4).ToArray());
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type,
                app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, scalar]);
        app.MethodsByAddress[256] = [target];
        try
        {
            context.RawBytes = new BinarySlice(bytes);
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
            var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
            StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context); KeyFunctionRecovery.Run(context);
            LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context);
            IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
            var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
            var importer = new ReferenceImporter(module);
            var helper = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4)
                    .Concat([importer.ImportTypeSignature(scalar.ToTypeSignature())]).ToArray())); owner.Methods.Add(helper);
            helper.CilMethodBody = new CilMethodBody(); var il = helper.CilMethodBody.Instructions;
            if (kind == "Color32")
            {
                var fields = scalar.GetExtraData<TypeDefinition>("AsmResolverType")!.Fields
                    .Where(field => !field.IsStatic && field.Signature!.FieldType.FullName == "System.Byte").ToArray();
                Assert.That(fields, Has.Length.EqualTo(4));
                for (var index = 0; index < fields.Length; index++)
                {
                    il.Add(CilOpCodes.Ldarga, helper.Parameters[4]); il.Add(CilOpCodes.Ldfld, fields[index]); il.Add(CilOpCodes.Conv_U8);
                    if (index != 0) { il.Add(CilOpCodes.Ldc_I4, index * 8); il.Add(CilOpCodes.Shl); il.Add(CilOpCodes.Or); }
                }
            }
            else if (kind == "Pair") { il.Add(CilOpCodes.Ldarga, helper.Parameters[4]); il.Add(CilOpCodes.Ldind_I8); }
            else il.Add(CilOpCodes.Ldarg, helper.Parameters[4]);
            // Match the native observer's CMP/SETNE Boolean truth test.
            if (kind == "Boolean") { il.Add(CilOpCodes.Ldc_I4_0); il.Add(CilOpCodes.Cgt_Un); }
            if (kind is "Single" or "Double")
            {
                var bits = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "BitConverter").CreateMemberReference(
                    kind == "Single" ? "SingleToInt32Bits" : "DoubleToInt64Bits", MethodSignature.CreateStatic(
                        kind == "Single" ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Int64, [helper.Parameters[4].ParameterType]));
                il.Add(CilOpCodes.Call, bits);
            }
            il.Add(kind is "Boolean" or "Byte" or "UInt16" or "UInt32" or "Color32" ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8); il.Add(CilOpCodes.Ret);
            target.PutExtraData("AsmResolverMethod", helper);
            var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4).ToArray())); owner.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var source = NativeScalarStackStorageTests.Recompile(image);
            return new[] { image, source }.Select(binary => Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!).ToArray();
        }
        finally { app.MethodsByAddress.Remove(256); }
    }
    private static byte[] Program(string operations)
    {
        var bytes = Hex("48 83 ec 38 " + operations);
        return bytes.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - bytes.Length - 5)).Concat(Hex("48 83 c4 38 c3")).ToArray();
    }
    private static byte[] Hex(string value) => Convert.FromHexString(value.Replace(" ", ""));
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Observe(long first, long second, long third, long fourth);
}
