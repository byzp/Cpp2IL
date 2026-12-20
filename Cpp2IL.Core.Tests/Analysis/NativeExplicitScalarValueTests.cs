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
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeExplicitScalarValueTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext value = null!;
    private TypeDefinition originalModel = null!;
    private FieldDefinition[] originalFields = null!;
    private uint Packing => value.Definition is { PackingSizeIsDefault: false } native ? native.PackingSize : 0;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Color32")!;
        Assert.That(value.Attributes & Reflection.TypeAttributes.LayoutMask, Is.EqualTo(Reflection.TypeAttributes.ExplicitLayout));
        Assert.That(TypeSizes.UnboxedSize(value, 8), Is.EqualTo(4));
        originalModel = value.GetExtraData<TypeDefinition>("AsmResolverType")!;
        originalFields = value.Fields.Where(field => !field.IsStatic).Select(field => field.GetExtraData<FieldDefinition>("AsmResolverField")!).ToArray();
    }

    [Test]
    public void TheOriginalEmittedLayoutUsesTheEffectiveMetadataPacking()
    {
        value.PutExtraData("AsmResolverType", originalModel);
        var fields = value.Fields.Where(field => !field.IsStatic).ToArray();
        for (var index = 0; index < fields.Length; index++) fields[index].PutExtraData("AsmResolverField", originalFields[index]);
        Assert.That(NativeScalarValueLayout.RequireCopy(value, 4), Is.EqualTo(4));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OverlappingScalarFieldsKeepTheirBitsAndNeighboringStorage(bool store)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var assembly = new AssemblyDefinition("ExplicitScalar" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ExplicitScalar.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var model = Model(module);
        var receiver = new InjectedTypeAnalysisContext(value.DeclaringAssembly, "Tests", "Holder", app.SystemTypes.SystemObjectType,
            Reflection.TypeAttributes.Public);
        var storage = new InjectedFieldAnalysisContext("Value", value, Reflection.FieldAttributes.Public, receiver, 16);
        receiver.Fields.Add(storage);
        var holder = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(holder); receiver.PutExtraData("AsmResolverType", holder);
        var member = new FieldDefinition("Value", A.FieldAttributes.Public, model.ToTypeSignature());
        holder.Fields.Add(member); storage.PutExtraData("AsmResolverField", member);
        holder.Fields.Add(new FieldDefinition("Sentinel", A.FieldAttributes.Public, module.CorLibTypeFactory.UInt32));
        var context = new InjectedMethodAnalysisContext(receiver, "Run", app.SystemTypes.SystemUInt32Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [receiver, value]);
        var program = Convert.FromHexString((store ? "895110" : "") + "8b4110c3");
        Lift(context, program);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt32, [holder.ToTypeSignature(), model.ToTypeSignature()]));
        holder.Methods.Add(method);
        Assert.That(NativeScalarValueLayout.RequireCopy(value, 4), Is.EqualTo(4));
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var native = new X86PointerMemoryTests.NativeProgram(program);
        var invoke = Marshal.GetDelegateForFunctionPointer<Compute>(native.Address);
        var pointer = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var loaded = Reflection.Assembly.Load(image); var type = loaded.GetType("Tests.Holder")!;
                var scalar = loaded.GetType("Tests.Scalar")!; var run = type.GetMethod("Run")!;
                foreach (var bits in new uint[] { 0, 1, uint.MaxValue, 0x80000000, 0x7fffffff, 0x01020304, 0x7fc12345, 0xff812345 })
                {
                    var argument = Activator.CreateInstance(scalar)!;
                    scalar.GetField("rgba")!.SetValue(argument, unchecked((int)bits));
                    var initial = Activator.CreateInstance(scalar)!;
                    scalar.GetField("rgba")!.SetValue(initial, unchecked((int)(bits ^ 0x55aa55aa)));
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                    type.GetField("Value")!.SetValue(instance, initial); type.GetField("Sentinel")!.SetValue(instance, 0xa5a55a5au);
                    Marshal.WriteInt32(pointer, 16, unchecked((int)(bits ^ 0x55aa55aa))); Marshal.WriteInt32(pointer, 20, unchecked((int)0xa5a55a5a));
                    var expected = invoke(pointer, bits);
                    Assert.That(run.Invoke(null, [instance, argument]), Is.EqualTo(expected));
                    var actual = type.GetField("Value")!.GetValue(instance)!;
                    Assert.That(unchecked((uint)(int)scalar.GetField("rgba")!.GetValue(actual)!), Is.EqualTo(unchecked((uint)Marshal.ReadInt32(pointer, 16))));
                    for (var index = 0; index < 4; index++)
                    {
                        Assert.That(scalar.GetField(new[] { "r", "g", "b", "a" }[index])!.GetValue(actual), Is.EqualTo(Marshal.ReadByte(pointer, 16 + index)));
                        Assert.That(scalar.GetField(new[] { "r", "g", "b", "a" }[index])!.GetValue(argument), Is.EqualTo((byte)(bits >> (index * 8))));
                    }
                    Assert.That(type.GetField("Sentinel")!.GetValue(instance), Is.EqualTo(0xa5a55a5au));
                    Assert.That(unchecked((uint)Marshal.ReadInt32(pointer, 20)), Is.EqualTo(0xa5a55a5au));
                }
                var failure = Assert.Throws<Reflection.TargetInvocationException>(() => run.Invoke(null, [null, Activator.CreateInstance(scalar)]));
                Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(pointer); }
    }

    [TestCase("offset")]
    [TestCase("packing")]
    [TestCase("size")]
    [TestCase("layout")]
    [TestCase("reference")]
    [TestCase("missing bytes")]
    [TestCase("wide access")]
    public void UnprovenExplicitStorageCannotBecomeAScalarCopy(string mismatch)
    {
        var module = new ModuleDefinition("ExplicitScalar.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var model = Model(module);
        var fields = value.Fields.Where(field => !field.IsStatic).ToArray();
        var previousType = fields[0].OverrideFieldType;
        var offsets = fields.Select(field => field.OverrideOffset).ToArray();
        try
        {
            if (mismatch == "offset") model.Fields[0].FieldOffset = 1;
            if (mismatch == "packing") model.ClassLayout = new ClassLayout((ushort)(Packing == 1 ? 2 : 1), 0);
            if (mismatch == "size") model.ClassLayout = new ClassLayout((ushort)Packing, 8);
            if (mismatch == "layout") model.Attributes = (model.Attributes & ~A.TypeAttributes.LayoutMask) | A.TypeAttributes.SequentialLayout;
            if (mismatch == "reference") fields[0].FieldType = app.SystemTypes.SystemStringType;
            if (mismatch == "missing bytes")
            {
                for (var index = 0; index < fields.Length; index++)
                {
                    fields[index].Offset = index == 0 ? 4 : 5;
                    model.Fields[index].FieldOffset = fields[index].Offset;
                }
            }
            Assert.That(() => NativeScalarValueLayout.RequireCopy(value, mismatch == "wide access" ? 8 : 4), Throws.TypeOf<DecompilerException>());
        }
        finally
        {
            fields[0].OverrideFieldType = previousType;
            for (var index = 0; index < fields.Length; index++) fields[index].OverrideOffset = offsets[index];
        }
    }

    private TypeDefinition Model(ModuleDefinition module)
    {
        var model = new TypeDefinition("Tests", "Scalar", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.ExplicitLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"))
            { ClassLayout = new ClassLayout((ushort)Packing, 0) };
        module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
        foreach (var field in value.Fields.Where(field => !field.IsStatic))
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature()) { FieldOffset = field.Offset };
            model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        return model;
    }

    private static void Lift(MethodAnalysisContext context, byte[] bytes)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        var native = new List<Native.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, native));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate uint Compute(IntPtr receiver, uint bits);
}
