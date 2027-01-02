using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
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
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeInheritedGenericFieldSliceTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext vector = null!;
    private TypeAnalysisContext root = null!, generic = null!, derived = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = app.SystemTypes.SystemObjectType.DeclaringAssembly;
        root = new InjectedTypeAnalysisContext(assembly, "Tests", "Root", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        root.Fields.Add(new InjectedFieldAnalysisContext("Flag", app.SystemTypes.SystemBooleanType, R.FieldAttributes.Public, root, 16));
        generic = new InjectedTypeAnalysisContext(assembly, "Tests", "Generic`1", root, R.TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            R.GenericParameterAttributes.None, generic);
        generic.GenericParameters.Add(parameter);
        generic.Fields.Add(new InjectedFieldAnalysisContext("Value", parameter, R.FieldAttributes.Public, generic, 0));
        derived = new InjectedTypeAnalysisContext(assembly, "Tests", "Derived", generic.MakeGenericInstanceType([vector]), R.TypeAttributes.Public);
    }

    [TestCase(8, 11)]
    [TestCase(16, 10)]
    [TestCase(32, 4)]
    [TestCase(32, 8)]
    [TestCase(64, 0)]
    [TestCase(64, 4)]
    public void AScalarSliceInAnInheritedClosedValuePreservesEveryOtherByte(int width, int offset)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var receiver = new LocalVariable("receiver", new Register(null, "receiver"), derived);
        var field = MetadataResolver.FindFieldReference(receiver, 24 + offset, true);
        Assert.That(field, Is.Not.Null);
        Assert.That(field!.Field, Is.TypeOf<ConcreteGenericFieldAnalysisContext>());
        Assert.That(field.Field.FieldType, Is.SameAs(vector));
        Assert.That(field.Field.Offset, Is.EqualTo(24));
        var (assembly, nativeBytes) = Compile(width, offset);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<Access>(cpu.Address);
        var memory = Marshal.AllocHGlobal(48);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = R.Assembly.Load(binary);
                var type = loaded.GetType("Tests.Derived")!;
                var valueType = loaded.GetType("Tests.Vector")!;
                var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var names = vector.Fields.Where(member => !member.IsStatic).Select(member => member.Name).ToArray();
                foreach (var bits in new long[] { 0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue,
                    0x7fc12345, 0x7f812345, 0x123456789abcdef })
                {
                    var seed = Enumerable.Range(0, 48).Select(index => (byte)(index * 37 + 11)).ToArray();
                    seed[16] = 1;
                    Marshal.Copy(seed, 0, memory, seed.Length);
                    var instance = RuntimeHelpers.GetUninitializedObject(type);
                    var value = Activator.CreateInstance(valueType)!;
                    for (var lane = 0; lane < 3; lane++)
                        valueType.GetField(names[lane])!.SetValue(value, BitConverter.Int32BitsToSingle(BitConverter.ToInt32(seed, 24 + lane * 4)));
                    type.GetField("Value")!.SetValue(instance, value);
                    type.GetField("Flag")!.SetValue(instance, true);
                    var expected = native(memory, bits);
                    Assert.That(run.Invoke(null, [instance, bits]), Is.EqualTo(expected));
                    var changed = new byte[48]; Marshal.Copy(memory, changed, 0, changed.Length);
                    var actual = type.GetField("Value")!.GetValue(instance)!;
                    for (var lane = 0; lane < 3; lane++)
                        Assert.That(BitConverter.SingleToInt32Bits((float)valueType.GetField(names[lane])!.GetValue(actual)!),
                            Is.EqualTo(BitConverter.ToInt32(changed, 24 + lane * 4)));
                    Assert.That(type.GetField("Flag")!.GetValue(instance), Is.True);
                    for (var index = 0; index < seed.Length; index++)
                        if (index < 24 + offset || index >= 24 + offset + width / 8)
                            Assert.That(changed[index], Is.EqualTo(seed[index]));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [Test]
    public void AScalarSliceCannotCrossTheInheritedValuesBoundary()
        => Assert.That(() => Compile(64, 8), Throws.TypeOf<DecompilerException>().With.Message.Contains("exceeds its storage"));

    [Test]
    public void AnOpenGenericBaseCannotProveAnInteriorField()
    {
        var open = new InjectedTypeAnalysisContext(root.DeclaringAssembly, "Tests", "Open", generic.MakeGenericInstanceType(generic.GenericParameters), R.TypeAttributes.Public);
        Assert.That(MetadataResolver.FindFieldReference(new LocalVariable("receiver", new Register(null, "receiver"), open), 32, true), Is.Null);
    }

    private (AssemblyDefinition Assembly, byte[] Native) Compile(int width, int offset)
    {
        var assembly = new AssemblyDefinition("InheritedSlices" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("InheritedSlices.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Vector", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        var rootType = new TypeDefinition("Tests", "Root", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var genericType = new TypeDefinition("Tests", "Generic`1", A.TypeAttributes.Public, rootType);
        genericType.GenericParameters.Add(new GenericParameter("T"));
        var derivedType = new TypeDefinition("Tests", "Derived", A.TypeAttributes.Public,
            new GenericInstanceTypeSignature(genericType, false, [value.ToTypeSignature()]).ToTypeDefOrRef());
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        foreach (var definition in new[] { value, rootType, genericType, derivedType, owner }) module.TopLevelTypes.Add(definition);
        vector.PutExtraData("AsmResolverType", value); root.PutExtraData("AsmResolverType", rootType);
        generic.PutExtraData("AsmResolverType", genericType); derived.PutExtraData("AsmResolverType", derivedType);
        foreach (var member in vector.Fields.Where(member => !member.IsStatic))
        {
            var emitted = new FieldDefinition(member.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(emitted); member.PutExtraData("AsmResolverField", emitted);
        }
        var flag = new FieldDefinition("Flag", A.FieldAttributes.Public, module.CorLibTypeFactory.Boolean);
        rootType.Fields.Add(flag); root.Fields[0].PutExtraData("AsmResolverField", flag);
        var storage = new FieldDefinition("Value", A.FieldAttributes.Public, new GenericParameterSignature(GenericParameterType.Type, 0));
        genericType.Fields.Add(storage); generic.Fields[0].PutExtraData("AsmResolverField", storage);
        var displacement = (24 + offset).ToString("x2");
        var code = Convert.FromHexString((width == 16 ? "66" : width == 64 ? "48" : "") + (width == 8 ? "88" : "89") + "51" + displacement
            + (width == 8 ? "0fb6" : width == 16 ? "0fb7" : width == 64 ? "488b" : "8b") + "41" + displacement + "c3");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [derived, app.SystemTypes.SystemInt64Type]);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(code));
        var instructions = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, instructions));
        context.ParameterOperands = [new Register(null, "rcx"), new Register(null, "rdx")];
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); Simplifier.Simplify(context);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [derivedType.ToTypeSignature(), module.CorLibTypeFactory.Int64]));
        owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return (assembly, code);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Access(IntPtr receiver, long bits);
}
