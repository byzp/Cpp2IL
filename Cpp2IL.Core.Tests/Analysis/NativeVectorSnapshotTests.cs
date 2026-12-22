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

public class NativeVectorSnapshotTests
{
    [TestCase("snapshot")]
    [TestCase("skipped load")]
    [TestCase("wide consumer")]
    [TestCase("unknown call")]
    public void AShuffledSnapshotKeepsItsOriginalFieldsAcrossAMutatingCallAndCollection(string scenario)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = app.AssembliesByName["UnityEngine.UI"].GetTypeByFullName("UnityEngine.EventSystems.PointerEventData")!;
        var storage = owner.Fields.Single(field => field.Name == "<pointerPressRaycast>k__BackingField");
        var value = storage.FieldType;
        var position = value.Fields.Single(field => field.Name == "screenPosition");
        var offset = storage.Offset + position.Offset;
        Assert.That(position.FieldType.FullName, Is.EqualTo("UnityEngine.Vector2"));
        var assembly = new AssemblyDefinition("VectorSnapshot" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("VectorSnapshot.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var referenceFields = new List<FieldAnalysisContext>(); var models = new Dictionary<TypeAnalysisContext, TypeDefinition>();
        try
        {
            var valueModel = Model(value);
            var ownerModel = new TypeDefinition("Tests", "Owner", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(ownerModel); owner.PutExtraData("AsmResolverType", ownerModel);
            var field = new FieldDefinition(storage.Name, (A.FieldAttributes)storage.Attributes, valueModel.ToTypeSignature());
            ownerModel.Fields.Add(field); storage.PutExtraData("AsmResolverField", field);
            field.CustomAttributes.Add(new CustomAttribute(module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "CompilerGeneratedAttribute")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))));
            var originalGetter = owner.Properties.Single(property => property.Name == "pointerPressRaycast").Getter!;
            var getter = new MethodDefinition("get_pointerPressRaycast", A.MethodAttributes.Public | A.MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(valueModel.ToTypeSignature())); ownerModel.Methods.Add(getter);
            originalGetter.PutExtraData("AsmResolverMethod", getter);
            originalGetter.Analyze(allowLargeMethods: true); IlGenerator.GenerateIl(originalGetter, getter);
            Assert.That(originalGetter.AnalysisWarnings, Is.Empty);
            Assert.That(originalGetter.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var setter = new MethodDefinition("set_pointerPressRaycast", A.MethodAttributes.Public | A.MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [valueModel.ToTypeSignature()])); ownerModel.Methods.Add(setter);
            setter.ParameterDefinitions.Add(new ParameterDefinition(1, "value", 0));
            setter.CilMethodBody = new CilMethodBody(); setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1); setter.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, field);
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            var property = new PropertyDefinition("pointerPressRaycast", A.PropertyAttributes.None, PropertySignature.CreateInstance(valueModel.ToTypeSignature()));
            ownerModel.Properties.Add(property); property.GetMethod = getter; property.SetMethod = setter;
            var positionField = position.GetExtraData<FieldDefinition>("AsmResolverField")!;
            var components = position.FieldType.Fields.Where(member => !member.IsStatic).OrderBy(member => member.Offset).ToArray();
            var mutator = new InjectedMethodAnalysisContext(owner, "Mutate", app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.Static, [owner]);
            var mutation = new MethodDefinition("Mutate", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [ownerModel.ToTypeSignature()]));
            ownerModel.Methods.Add(mutation); mutator.PutExtraData("AsmResolverMethod", mutation);
            mutation.CilMethodBody = new CilMethodBody { InitializeLocals = true };
            var changed = new CilLocalVariable(valueModel.ToTypeSignature()); mutation.CilMethodBody.LocalVariables.Add(changed);
            var mi = mutation.CilMethodBody.Instructions;
            mi.Add(CilOpCodes.Ldarg_0); mi.Add(CilOpCodes.Call, getter); mi.Add(CilOpCodes.Stloc, changed);
            mi.Add(CilOpCodes.Ldloca, changed); mi.Add(CilOpCodes.Ldflda, positionField);
            mi.Add(CilOpCodes.Ldflda, components[0].GetExtraData<FieldDefinition>("AsmResolverField")!);
            mi.Add(CilOpCodes.Ldc_I8, unchecked((long)0x4080000040000000UL)); mi.Add(CilOpCodes.Stind_I8);
            mi.Add(CilOpCodes.Ldarg_0); mi.Add(CilOpCodes.Ldloc, changed); mi.Add(CilOpCodes.Call, setter);
            mi.Add(CilOpCodes.Call, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "GC")
                .CreateMemberReference("Collect", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)));
            mi.Add(CilOpCodes.Ret);
            var helper = Convert.FromHexString("48b80000004000008040488981").Concat(BitConverter.GetBytes(offset)).Append((byte)0xc3).ToArray();
            mutator.RawBytes = new BinarySlice(helper); app.MethodsByAddress[256] = [mutator];
            var prefix = Convert.FromHexString("53574883ec584889cf4889d30f297424200f297c2430"
                    + (scenario == "skipped load" ? "eb07" : "") + "0f10b9")
                .Concat(BitConverter.GetBytes(offset - 4)).Concat(Convert.FromHexString("0f28f70fc6f7550fc6ffaa"
                    + (scenario == "wide consumer" ? "0f113b" : ""))).ToArray();
            var program = prefix.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - prefix.Length - 5))
                .Concat(Convert.FromHexString("0f28c60f14c766480f7ec04889030f287424200f287c24304883c4585f5bc3")).ToArray();
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.Static, [owner, new ByRefTypeAnalysisContext(app.SystemTypes.SystemDoubleType)]);
            if (scenario == "unknown call") app.MethodsByAddress.Remove(256);
            if (scenario != "snapshot")
            {
                try
                {
                    Lift(context, program);
                    var unsupported = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                        MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [ownerModel.ToTypeSignature(), module.CorLibTypeFactory.Double.MakeByReferenceType()]));
                    ownerModel.Methods.Add(unsupported); IlGenerator.GenerateIl(context, unsupported);
                    Assert.That(context.AnalysisWarnings.Count + (context.GetExtraData<string[]>("IlGenerationIssues")?.Length ?? 0), Is.GreaterThan(0));
                }
                catch (DecompilerException error) { Assert.That(error.Message, Does.Contain("native").IgnoreCase); }
                return;
            }
            Lift(context, program);
            var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
            var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [ownerModel.ToTypeSignature(), module.CorLibTypeFactory.Double.MakeByReferenceType()]));
            calls.Methods.Add(run); IlGenerator.GenerateIl(context, run);
            Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var images = new[] { binary, NativeScalarStackStorageTests.Recompile(binary) };
            using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0xcc, 256 - program.Length)).Concat(helper).ToArray());
            var execute = Marshal.GetDelegateForFunctionPointer<Execute>(cpu.Address);
            var native = Marshal.AllocHGlobal((int)owner.Definition!.RawSizes.instance_size + 16);
            var output = Marshal.AllocHGlobal(8);
            try
            {
                uint[] values = [0, 1, 0x80000000, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, uint.MaxValue];
                foreach (var image in images)
                {
                    var loaded = Assembly.Load(image); var runtimeOwner = loaded.GetType("Tests.Owner")!;
                    var runtimeValue = loaded.GetType(valueModel.FullName)!; var runtimePosition = loaded.GetType(models[position.FieldType].FullName)!;
                    foreach (var first in values) foreach (var second in values)
                    {
                        for (var index = 0; index < (int)owner.Definition.RawSizes.instance_size + 16; index++) Marshal.WriteByte(native, index, 0x5a);
                        Marshal.WriteInt32(native, offset, unchecked((int)first)); Marshal.WriteInt32(native, offset + 4, unchecked((int)second));
                        execute(native, output);
                        var expected = unchecked((long)(first | (ulong)second << 32));
                        Assert.That(Marshal.ReadInt64(output), Is.EqualTo(expected));
                        Assert.That(Marshal.ReadInt64(native, offset), Is.EqualTo(unchecked((long)0x4080000040000000UL)));
                        for (var index = 0; index < (int)owner.Definition.RawSizes.instance_size + 16; index++)
                            if (index < offset || index >= offset + 8) Assert.That(Marshal.ReadByte(native, index), Is.EqualTo(0x5a));
                        var receiver = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(runtimeOwner);
                        var state = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(runtimeValue);
                        var point = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(runtimePosition);
                        for (var index = 0; index < 2; index++) runtimePosition.GetField(components[index].Name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!
                            .SetValue(point, BitConverter.Int32BitsToSingle(unchecked((int)(index == 0 ? first : second))));
                        runtimeValue.GetField(position.Name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.SetValue(state, point);
                        var root = new object(); var reference = value.Fields.First(member => !member.IsStatic && !member.FieldType.IsValueType);
                        runtimeValue.GetField(reference.Name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.SetValue(state, root);
                        runtimeOwner.GetField(storage.Name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.SetValue(receiver, state);
                        var collections = GC.CollectionCount(GC.MaxGeneration); object?[] arguments = [receiver, 0d];
                        loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, arguments);
                        Assert.That(BitConverter.DoubleToInt64Bits((double)arguments[1]!), Is.EqualTo(expected));
                        Assert.That(GC.CollectionCount(GC.MaxGeneration), Is.GreaterThan(collections));
                        var mutated = runtimeOwner.GetField(storage.Name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.GetValue(receiver)!;
                        Assert.That(runtimeValue.GetField(reference.Name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.GetValue(mutated), Is.SameAs(root));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(native); Marshal.FreeHGlobal(output); }
        }
        finally { app.MethodsByAddress.Remove(256); foreach (var field in referenceFields) field.OverrideFieldType = null; }

        TypeDefinition Model(TypeAnalysisContext type)
        {
            if (models.TryGetValue(type, out var model)) return model;
            model = new TypeDefinition("Tests", "Value" + models.Count, A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            models[type] = model; module.TopLevelTypes.Add(model); type.PutExtraData("AsmResolverType", model);
            foreach (var field in type.Fields.Where(member => !member.IsStatic))
            {
                TypeSignature signature;
                if (!field.FieldType.IsValueType)
                { referenceFields.Add(field); field.OverrideFieldType = app.SystemTypes.SystemObjectType; signature = module.CorLibTypeFactory.Object; }
                else if (NativeScalarValueLayout.Width(field.FieldType) != null) signature = field.FieldType.ToTypeSignature();
                else signature = Model(field.FieldType).ToTypeSignature();
                var definition = new FieldDefinition(field.Name, (A.FieldAttributes)field.Attributes, signature);
                model.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
            }
            return model;
        }
    }

    private static void Lift(MethodAnalysisContext context, byte[] program)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program)); var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode()); context.RawBytes = new BinarySlice(program);
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context);
        DeadCodeEliminator.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void Execute(IntPtr owner, IntPtr output);
}
