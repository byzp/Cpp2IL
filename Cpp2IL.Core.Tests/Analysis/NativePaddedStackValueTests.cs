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

public class NativePaddedStackValueTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup() { app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); }

    [TestCase(false)]
    [TestCase(true)]
    public void CompletePaddedValueCopiesPreserveFieldsAndEveryNativeByte(bool nullable)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires an x64 native host.");
        var program = Hex("48 83 ec 38 48 89 4c 24 20 89 54 24 24 44 88 44 24 20 48 8b 44 24 20 48 83 c4 38 c3");
        var runs = Compile(program, nullable);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<Observe>(cpu.Address);
        long[] padding = [0, 1, -1, 0x12345678, 0xa1b2c3d4, uint.MaxValue, long.MinValue, long.MaxValue];
        uint[] fields = [0, 1, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, uint.MaxValue];
        var flags = nullable ? new long[] { 0, 1 } : [0, 1, 127, 128, 255];
        foreach (var bytes in padding) foreach (var value in fields) foreach (var flag in flags)
        {
            var expected = unchecked((long)(((ulong)bytes & 0xffffff00UL) | ((ulong)value << 32) | (byte)flag));
            Assert.That(native(bytes, value, flag, 0), Is.EqualTo(expected));
            foreach (var run in runs) Assert.That(run.Invoke(null, [bytes, (long)value, flag, 0L]), Is.EqualTo(expected));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void UnwrittenPaddingCannotBecomeClrInitializedBytes(bool nullable)
        => Assert.That(() => Compile(Hex("48 83 ec 38 89 54 24 24 44 88 44 24 20 48 8b 44 24 20 48 83 c4 38 c3"), nullable),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized byte"));

    [Test]
    public void RawStackBitsCannotCreateAnUntrackedManagedReference()
        => Assert.That(() => Compile(Hex("48 83 ec 38 48 89 4c 24 20 89 54 24 24 44 88 44 24 20 48 8b 44 24 20 48 83 c4 38 c3"), false, true),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("unproven layout"));

    private MethodInfo[] Compile(byte[] bytes, bool nullable, bool reference = false)
    {
        var assembly = new AssemblyDefinition("PaddedStack" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PaddedStack.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        TypeAnalysisContext type;
        if (nullable) type = new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Nullable`1")!, [app.SystemTypes.SystemSingleType]);
        else
        {
            var value = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Value", app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType"),
                TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            if (reference) value.Fields.Add(new InjectedFieldAnalysisContext("Ref", app.SystemTypes.SystemObjectType, FieldAttributes.Public, value, 0));
            else
            {
                value.Fields.Add(new InjectedFieldAnalysisContext("Tag", app.SystemTypes.SystemByteType, FieldAttributes.Public, value, 0));
                value.Fields.Add(new InjectedFieldAnalysisContext("Payload", app.SystemTypes.SystemSingleType, FieldAttributes.Public, value, 4));
            }
            var model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
            foreach (var field in value.Fields)
            {
                var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature()); model.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
            }
            type = value;
        }
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", type, MethodAttributes.Public | MethodAttributes.Static,
            Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 4).ToArray()) { RawBytes = new BinarySlice(bytes) };
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native)); context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var signature = new ReferenceImporter(module).ImportTypeSignature(type.ToTypeSignature());
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(signature,
            Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4).ToArray())); owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bits = new MethodDefinition("Bits", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
            Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4).ToArray())); owner.Methods.Add(bits); bits.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        var local = new CilLocalVariable(signature); bits.CilMethodBody.LocalVariables.Add(local); var il = bits.CilMethodBody.Instructions;
        for (var index = 0; index < 4; index++) il.Add(CilOpCodes.Ldarg, bits.Parameters[index]);
        il.Add(CilOpCodes.Call, method); il.Add(CilOpCodes.Stloc, local); il.Add(CilOpCodes.Ldloca, local); il.Add(CilOpCodes.Ldind_I8); il.Add(CilOpCodes.Ret);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var source = NativeScalarStackStorageTests.Recompile(image);
        return new[] { image, source }.Select(binary => Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Bits")!).ToArray();
    }
    private static byte[] Hex(string value) => Convert.FromHexString(value.Replace(" ", ""));
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Observe(long first, long second, long third, long fourth);
}
