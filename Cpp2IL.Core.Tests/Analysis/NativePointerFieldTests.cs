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
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativePointerFieldTests
{
    [TestCase("pointer", "read64")]
    [TestCase("pointer", "read32")]
    [TestCase("pointer", "write64")]
    [TestCase("pointer", "write32")]
    [TestCase("pointer", "signed8")]
    [TestCase("pointer", "signed16")]
    [TestCase("pointer", "signed32")]
    [TestCase("pointer", "single")]
    [TestCase("pointer", "double")]
    [TestCase("IntPtr", "read64")]
    [TestCase("IntPtr", "read32")]
    [TestCase("IntPtr", "write64")]
    [TestCase("IntPtr", "write32")]
    [TestCase("IntPtr", "signed8")]
    [TestCase("IntPtr", "signed16")]
    [TestCase("IntPtr", "signed32")]
    [TestCase("IntPtr", "single")]
    [TestCase("IntPtr", "double")]
    [TestCase("UIntPtr", "read64")]
    [TestCase("UIntPtr", "read32")]
    [TestCase("UIntPtr", "write64")]
    [TestCase("UIntPtr", "write32")]
    [TestCase("UIntPtr", "signed8")]
    [TestCase("UIntPtr", "signed16")]
    [TestCase("UIntPtr", "signed32")]
    [TestCase("UIntPtr", "single")]
    [TestCase("UIntPtr", "double")]
    public void PointerFieldsKeepNativeBitsAndPartialWritesInRecompiledSource(string kind, string operation)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var pointer = kind == "pointer" ? new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType)
            : app.AssembliesByName["mscorlib"].GetTypeByFullName("System." + kind)!;
        var value = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Value",
            app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType"),
            R.TypeAttributes.Public | R.TypeAttributes.Sealed | R.TypeAttributes.SequentialLayout);
        value.Fields.Add(new InjectedFieldAnalysisContext("Bits", pointer, R.FieldAttributes.Public, value, 0));
        value.Fields.Add(new InjectedFieldAnalysisContext("Guard", app.SystemTypes.SystemUInt64Type, R.FieldAttributes.Public, value, 8));
        var assembly = Assembly(); var module = assembly.ManifestModule!;
        var model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
        foreach (var field in value.Fields)
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        var bytes = Convert.FromHexString(operation switch
        {
            "read64" => "488b01c3", "read32" => "8b01c3", "write64" => "488911488b01c3", "write32" => "8911488b01c3",
            "signed8" => "480fbe01c3", "signed16" => "480fbf01c3", "signed32" => "486301c3",
            "single" => "f30f1001c3", _ => "f20f1001c3",
        });
        var result = operation == "single" ? app.SystemTypes.SystemSingleType : operation == "double"
            ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemInt64Type;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", result,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [new ByRefTypeAnalysisContext(value), app.SystemTypes.SystemUInt64Type]);
        var image = Compile(assembly, context, bytes);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes, floating: operation is "single" or "double");
        var integer = operation is "single" or "double" ? null : Marshal.GetDelegateForFunctionPointer<IntegerRead>(cpu.Address);
        var single = operation == "single" ? Marshal.GetDelegateForFunctionPointer<SingleRead>(cpu.Address) : null;
        var wide = operation == "double" ? Marshal.GetDelegateForFunctionPointer<DoubleRead>(cpu.Address) : null;
        var memory = Marshal.AllocHGlobal(24);
        try
        {
            ulong[] patterns = [0, 1, ulong.MaxValue, 0x80000000, 0x8000000000000000, 0x7fc123457f812345,
                0x7ff812347ff01234, 0x123456789abcdef0];
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = R.Assembly.Load(binary); var type = loaded.GetType("Tests.Value")!;
                var field = type.GetField("Bits")!; var guard = type.GetField("Guard")!;
                var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var initial in patterns) foreach (var input in patterns)
                {
                    Marshal.WriteInt64(memory, unchecked((long)initial));
                    Marshal.WriteInt64(memory, 8, 0x13579bdf2468ace0); Marshal.WriteInt64(memory, 16, -1);
                    var expected = single != null ? BitConverter.SingleToInt32Bits(single(memory, input))
                        : wide != null ? BitConverter.DoubleToInt64Bits(wide(memory, input)) : integer!(memory, input);
                    var state = Activator.CreateInstance(type)!;
                    field.SetValue(state, kind == "pointer" ? R.Pointer.Box((void*)(nuint)initial, field.FieldType)
                        : kind == "IntPtr" ? new IntPtr(unchecked((long)initial)) : new UIntPtr(initial));
                    guard.SetValue(state, 0x13579bdf2468ace0UL);
                    object[] arguments = [state, input]; var actual = run.Invoke(null, arguments)!;
                    var bits = actual is float first ? BitConverter.SingleToInt32Bits(first)
                        : actual is double second ? BitConverter.DoubleToInt64Bits(second) : (long)actual;
                    Assert.That(bits, Is.EqualTo(expected), $"{kind} {operation} {initial:X16} {input:X16}");
                    var updated = field.GetValue(arguments[0])!;
                    var pointerBits = kind == "pointer" ? (ulong)(nuint)R.Pointer.Unbox(updated)
                        : updated is IntPtr signed ? unchecked((ulong)signed.ToInt64()) : ((UIntPtr)updated).ToUInt64();
                    Assert.That(pointerBits, Is.EqualTo(unchecked((ulong)Marshal.ReadInt64(memory))));
                    Assert.That(guard.GetValue(arguments[0]), Is.EqualTo(0x13579bdf2468ace0UL));
                    Assert.That(Marshal.ReadInt64(memory, 8), Is.EqualTo(0x13579bdf2468ace0));
                    Assert.That(Marshal.ReadInt64(memory, 16), Is.EqualTo(-1));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("IntPtr", false)]
    [TestCase("UIntPtr", false)]
    [TestCase("IntPtr", true)]
    [TestCase("UIntPtr", true)]
    public void OpaqueNativeAddressesDereferenceMemoryAndRejectUnprovenManagedReferences(string name, bool reference)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var pointer = app.AssembliesByName["mscorlib"].GetTypeByFullName("System." + name)!;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            reference ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [pointer]);
        var bytes = Convert.FromHexString(reference ? "488b01c3" : "8b01c3");
        if (reference)
        {
            Assert.That(() => Compile(Assembly(), context, bytes), Throws.TypeOf<DecompilerException>().With.Message.Contains("opaque native address"));
            return;
        }
        var image = Compile(Assembly(), context, bytes);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var native = Marshal.GetDelegateForFunctionPointer<AddressRead>(cpu.Address);
        var memory = Marshal.AllocHGlobal(8);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var run = R.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
                {
                    Marshal.WriteInt32(memory, bits);
                    object argument = name == "IntPtr" ? memory : new UIntPtr((nuint)memory);
                    Assert.That(run.Invoke(null, [argument]), Is.EqualTo(native(memory)));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    private static byte[] Compile(AssemblyDefinition assembly, MethodAnalysisContext context, byte[] bytes)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var set = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(set.ConvertMethodInstructions(context, native));
        context.ParameterOperands = set.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
        var module = assembly.ManifestModule!;
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), context.Parameters.Select(p => p.ParameterType.ToTypeSignature()).ToArray()));
        owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
    }

    private static AssemblyDefinition Assembly()
    {
        var assembly = new AssemblyDefinition("NativePointers" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        assembly.Modules.Add(new ModuleDefinition("NativePointers.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))));
        return assembly;
    }
    private static void RequireNative()
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires Linux x64.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long IntegerRead(IntPtr value, ulong input);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float SingleRead(IntPtr value, ulong input);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double DoubleRead(IntPtr value, ulong input);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long AddressRead(IntPtr value);
}
