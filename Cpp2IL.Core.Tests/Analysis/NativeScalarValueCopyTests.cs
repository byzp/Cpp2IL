using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeScalarValueCopyTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void ClosedGenericValueParameterKeepsBothFieldsAndFloatBitsInUnchangedCSharp(bool enumKey)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var generic = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.KeyValuePair`2")!;
        var key = enumKey ? app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DayOfWeek")! : app.SystemTypes.SystemInt32Type;
        var value = new GenericInstanceTypeAnalysisContext(generic, [key, app.SystemTypes.SystemSingleType]);
        var assembly = new AssemblyDefinition("ScalarValue" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ScalarValue.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Packed`2", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model);
        model.GenericParameters.Add(new GenericParameter("TKey")); model.GenericParameters.Add(new GenericParameter("TValue"));
        generic.PutExtraData("AsmResolverType", model);
        var fields = generic.Fields.Where(f => !f.IsStatic).ToArray();
        foreach (var field in fields)
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            model.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [pointer, value]);
        var program = Convert.FromHexString("4883ec284889542408f30f1044240c4883c428c3");
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Single, [pointer.ToTypeSignature(), value.ToTypeSignature()])); owner.Methods.Add(method);
        Assert.That(NativeScalarValueLayout.RequireCopy(value, 8), Is.EqualTo(8));
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program, floating: true);
        var original = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var binary in new[] { image, rebuilt })
        {
            var run = Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            var actualType = run.GetParameters()[1].ParameterType;
            Assert.That(typeof(System.Runtime.CompilerServices.Unsafe).GetMethod("SizeOf")!.MakeGenericMethod(actualType).Invoke(null, null), Is.EqualTo(8));
            foreach (var keyBits in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
            foreach (var bits in new[] { 0, 1, int.MinValue, 0x3f800000, unchecked((int)0xbf800000), 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, unchecked((int)0xffc12345) })
            {
                var argument = Activator.CreateInstance(actualType)!;
                var keyField = actualType.GetField(fields[0].Name)!;
                keyField.SetValue(argument, enumKey ? Enum.ToObject(keyField.FieldType, keyBits) : keyBits);
                actualType.GetField(fields[1].Name)!.SetValue(argument, BitConverter.Int32BitsToSingle(bits));
                var packed = unchecked((long)((ulong)(uint)bits << 32 | (uint)keyBits));
                Assert.That(BitConverter.SingleToInt32Bits(original(null, packed, 0)), Is.EqualTo(bits));
                Assert.That(BitConverter.SingleToInt32Bits((float)run.Invoke(null, [Reflection.Pointer.Box(null, typeof(byte*)), argument])!), Is.EqualTo(bits));
            }
        }
    }

    [TestCase("references")]
    [TestCase("padding")]
    [TestCase("wide")]
    [TestCase("field order")]
    public void UnprovenValueBytesCannotBecomeAScalarRegisterCopy(string mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var generic = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.KeyValuePair`2")!;
        var first = mismatch == "references" ? app.SystemTypes.SystemStringType : mismatch == "padding" ? app.SystemTypes.SystemByteType
            : mismatch == "wide" ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemInt32Type;
        var second = mismatch == "wide" ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var value = new GenericInstanceTypeAnalysisContext(generic, [first, second]);
        var module = new ModuleDefinition("ScalarValue.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var model = new TypeDefinition("Tests", "Packed`2", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model);
        model.GenericParameters.Add(new GenericParameter("TKey")); model.GenericParameters.Add(new GenericParameter("TValue"));
        generic.PutExtraData("AsmResolverType", model);
        foreach (var field in generic.Fields.Where(field => !field.IsStatic))
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            model.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        if (mismatch == "field order")
        {
            var member = model.Fields[0]; model.Fields.Remove(member); model.Fields.Add(member);
        }
        Assert.That(() => NativeScalarValueLayout.RequireCopy(value, 8), Throws.TypeOf<DecompilerException>());
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float NativeCall(byte* receiver, long packed, float unused);
}
