using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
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

public class NativeScalarStaticInitializationTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup() { app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, false, true)]
    [TestCase(true, true, true)]
    public void AValueCopyPreservesBitsWithoutChangingExplicitClassInitialization(bool initialize, bool throws, bool register = false)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires an x64 native host.");
        var bytes = Convert.FromHexString(register ? "89C889D248C1E2204809D0C3" : "4883EC3848894C242089542424488B4424204883C438C3");
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector2Int")!;
        Assert.That(value.Definition!.HasCctor, Is.True);
        var assembly = new AssemblyDefinition("ScalarInit" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ScalarInit.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        // Use strict initialization timing to expose any implicit initializer
        // introduced by the copy. Layout still matches the actual native type.
        var model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
        foreach (var field in value.Fields.Where(field => !field.IsStatic))
        { var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature()); model.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition); }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32); owner.Fields.Add(count);
        var ctor = new MethodDefinition(".cctor", A.MethodAttributes.Private | A.MethodAttributes.Static | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); model.Methods.Add(ctor); ctor.CilMethodBody = new CilMethodBody();
        var ci = ctor.CilMethodBody.Instructions; ci.Add(CilOpCodes.Ldsfld, count); ci.Add(CilOpCodes.Ldc_I4_1); ci.Add(CilOpCodes.Add); ci.Add(CilOpCodes.Stsfld, count);
        if (throws)
        {
            var exception = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException").CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
            ci.Add(CilOpCodes.Newobj, exception); ci.Add(CilOpCodes.Throw);
        }
        else ci.Add(CilOpCodes.Ret);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", value, MethodAttributes.Public | MethodAttributes.Static,
            Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 4).ToArray()) { RawBytes = new BinarySlice(bytes) };
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native)); context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(model.ToTypeSignature(), Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4).ToArray())); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method); Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bits = new MethodDefinition("Bits", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4).ToArray())); owner.Methods.Add(bits);
        bits.CilMethodBody = new CilMethodBody { InitializeLocals = true }; var local = new CilLocalVariable(model.ToTypeSignature()); bits.CilMethodBody.LocalVariables.Add(local); var bi = bits.CilMethodBody.Instructions;
        for (var index = 0; index < 4; index++) bi.Add(CilOpCodes.Ldarg, bits.Parameters[index]);
        bi.Add(CilOpCodes.Call, method); bi.Add(CilOpCodes.Stloc, local); bi.Add(CilOpCodes.Ldloca, local); bi.Add(CilOpCodes.Ldind_I8); bi.Add(CilOpCodes.Ret);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var source = NativeScalarStackStorageTests.Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var execute = Marshal.GetDelegateForFunctionPointer<Observe>(cpu.Address);
        foreach (var binary in new[] { image, source })
        {
            var loaded = Assembly.Load(binary); var runtimeValue = loaded.GetType("Tests.Value")!; var calls = loaded.GetType("Tests.Calls")!;
            if (initialize)
            {
                if (throws) Assert.That(() => RuntimeHelpers.RunClassConstructor(runtimeValue.TypeHandle), Throws.TypeOf<TypeInitializationException>());
                else RuntimeHelpers.RunClassConstructor(runtimeValue.TypeHandle);
            }
            var expectedCount = initialize ? 1 : 0;
            Assert.That(calls.GetField("Count")!.GetValue(null), Is.EqualTo(expectedCount));
            long[] values = [0, 1, -1, int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdefL];
            foreach (var first in values) foreach (var second in values)
            {
                var expected = unchecked((long)((uint)first | ((ulong)(uint)second << 32)));
                Assert.That(execute(first, second, 0, 0), Is.EqualTo(expected));
                Assert.That(calls.GetMethod("Bits")!.Invoke(null, [first, second, 0L, 0L]), Is.EqualTo(expected));
                Assert.That(calls.GetField("Count")!.GetValue(null), Is.EqualTo(expectedCount));
            }
        }
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Observe(long first, long second, long third, long fourth);
}
