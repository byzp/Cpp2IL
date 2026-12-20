using System;
using System.Collections.Generic;
using System.Linq;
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
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeNestedValueArgumentTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext bounds = null!;
    private TypeAnalysisContext vector = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        bounds = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Bounds")!;
        vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NestedCopiesRetainAllSixFieldBitsAndKeepCalleeWritesPrivate(bool mutate)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var assembly = new AssemblyDefinition("NestedValue" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("NestedValue.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var (root, _) = Models(module);
        NativeStackValueArguments.RequireLayout(bounds, true);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [bounds]);
        var definition = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [root.ToTypeSignature()]));
        owner.Methods.Add(definition); target.PutExtraData("AsmResolverMethod", definition);
        // A controlled callee reads each complete native word, then optionally
        // mutates its by-value argument. It observes every copied field bit.
        definition.CilMethodBody = new CilMethodBody(); var body = definition.CilMethodBody.Instructions;
        body.Add(CilOpCodes.Ldarga, definition.Parameters[0]); body.Add(CilOpCodes.Ldind_I8);
        foreach (var offset in new[] { 8, 16 })
        {
            body.Add(CilOpCodes.Ldarga, definition.Parameters[0]); body.Add(CilOpCodes.Ldc_I4, offset); body.Add(CilOpCodes.Add);
            body.Add(CilOpCodes.Ldind_I8); body.Add(CilOpCodes.Xor);
        }
        if (mutate)
        {
            body.Add(CilOpCodes.Ldarga, definition.Parameters[0]); body.Add(CilOpCodes.Ldc_I4, 0x3f800001); body.Add(CilOpCodes.Stind_I4);
        }
        body.Add(CilOpCodes.Ret);
        var targetBytes = Convert.FromHexString("488b014833410848334110" + (mutate ? "c7010100803f" : "") + "c3");
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [pointer]);
        var head = Convert.FromHexString("534883ec404889cb488b034889442420488b43084889442428488b43104889442430488d4c242031d2");
        var program = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5))
            .Concat(Convert.FromHexString("4883c4405bc3")).ToArray();
        app.MethodsByAddress[128] = [target];
        try { Lift(context, program); }
        finally { app.MethodsByAddress.Remove(128); }
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [pointer.ToTypeSignature()])); owner.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall).Operands[2], Is.TypeOf<LocalVariable>());
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Length)).Concat(targetBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
        var values = new List<int[]> { new int[6] };
        int[] patterns = [0, 1, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, 0x7f812345];
        for (var lane = 0; lane < 6; lane++) foreach (var bits in patterns)
        {
            int[] words = [0x12345678, -1, 0x3f800000, int.MinValue, 0x7fc12345, 1]; words[lane] = bits; values.Add(words);
        }
        var random = new Random(7419);
        for (var index = 0; index < 128; index++) values.Add(Enumerable.Range(0, 6).Select(_ => unchecked((int)random.NextInt64())).ToArray());
        var storage = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var method = Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var words in values)
                {
                    for (var index = 0; index < words.Length; index++) Marshal.WriteInt32(storage, index * 4, words[index]);
                    var expected = ((uint)words[0] | (ulong)(uint)words[1] << 32)
                        ^ ((uint)words[2] | (ulong)(uint)words[3] << 32) ^ ((uint)words[4] | (ulong)(uint)words[5] << 32);
                    Assert.That(native(storage), Is.EqualTo(expected));
                    Assert.That(method.Invoke(null, [Reflection.Pointer.Box((void*)storage, typeof(byte*))]), Is.EqualTo(expected));
                    for (var index = 0; index < words.Length; index++)
                        Assert.That(Marshal.ReadInt32(storage, index * 4), Is.EqualTo(words[index]), "callee changes belong to its copy");
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("layout")]
    [TestCase("size")]
    [TestCase("packing")]
    [TestCase("field order")]
    [TestCase("missing field")]
    [TestCase("native offset")]
    [TestCase("reference")]
    [TestCase("cycle")]
    public void EveryNestedLayoutMustMatchTheEmittedStorage(string mismatch)
    {
        var module = new ModuleDefinition("NestedValue.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var (_, child) = Models(module);
        var fields = vector.Fields.Where(field => !field.IsStatic).ToArray();
        var offset = fields[1].OverrideOffset; var type = fields[0].OverrideFieldType;
        try
        {
            if (mismatch == "layout") child.Attributes &= ~A.TypeAttributes.LayoutMask;
            if (mismatch == "size") child.ClassLayout = new ClassLayout(0, 16);
            if (mismatch == "packing") child.ClassLayout = new ClassLayout(1, 0);
            if (mismatch == "field order") { var first = child.Fields[0]; child.Fields.Remove(first); child.Fields.Add(first); }
            if (mismatch == "missing field") child.Fields.RemoveAt(2);
            if (mismatch == "native offset") fields[1].Offset = 5;
            if (mismatch == "reference") fields[0].FieldType = app.SystemTypes.SystemStringType;
            if (mismatch == "cycle") fields[0].FieldType = bounds;
            Assert.That(() => NativeStackValueArguments.RequireLayout(bounds, true), Throws.TypeOf<DecompilerException>());
        }
        finally { fields[1].OverrideOffset = offset; fields[0].OverrideFieldType = type; }
    }

    [TestCase(null)]
    [TestCase("alignment")]
    [TestCase("partial source")]
    [TestCase("missing keyword")]
    public void WideCopiesKeepAllNestedFieldsAndRequireTheirActualNativeAlignment(string? invalid)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var style = app.AssembliesByName["UnityEngine.UIElementsModule"].GetTypeByFullName("UnityEngine.UIElements.StyleColor")!;
        var color = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Color")!;
        var nativeFields = style.Fields.Where(field => !field.IsStatic).ToArray();
        Assert.That(nativeFields.Select(field => field.Offset), Is.EqualTo(new[] { 0, 4, 20 }));
        var keyword = nativeFields[0].FieldType;
        var assembly = new AssemblyDefinition("WideNested" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("WideNested.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var enumType = new TypeDefinition("Tests", "Keyword", A.TypeAttributes.Public | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Enum")); module.TopLevelTypes.Add(enumType);
        keyword.PutExtraData("AsmResolverType", enumType);
        foreach (var field in keyword.Fields)
        {
            var member = new FieldDefinition(field.Name, (A.FieldAttributes)field.Attributes, field.FieldType.ToTypeSignature());
            if ((field.Attributes & Reflection.FieldAttributes.Literal) != 0) member.Constant = AsmResolverConstants.GetOrCreateConstant(field.ConstantValue);
            enumType.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var colorType = new TypeDefinition("Tests", "Color", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(colorType);
        color.PutExtraData("AsmResolverType", colorType);
        foreach (var field in color.Fields.Where(field => !field.IsStatic))
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            colorType.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var root = new TypeDefinition("Tests", "Style", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(root);
        style.PutExtraData("AsmResolverType", root);
        foreach (var field in nativeFields)
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            root.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [style]);
        var observe = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [root.ToTypeSignature()])); owner.Methods.Add(observe);
        target.PutExtraData("AsmResolverMethod", observe); observe.CilMethodBody = new CilMethodBody(); var il = observe.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarga, observe.Parameters[0]); il.Add(CilOpCodes.Ldind_I8);
        foreach (var offset in new[] { 8, 16 })
        {
            il.Add(CilOpCodes.Ldarga, observe.Parameters[0]); il.Add(CilOpCodes.Ldc_I4, offset); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Ldind_I8); il.Add(CilOpCodes.Xor);
        }
        il.Add(CilOpCodes.Ret);
        var start = invalid == "alignment" ? 0x40 : 0x3c;
        var head = Convert.FromHexString("534883ec704889cb" + (invalid == "partial source" ? "f30f104304" : "0f104304")
            + (invalid == "missing keyword" ? "" : "8b03894424" + start.ToString("X2"))
            + "0f294424" + (start + 4).ToString("X2") + "8b4314894424" + (start + 20).ToString("X2")
            + "488d4c24" + start.ToString("X2") + "31d2");
        var program = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5))
            .Concat(Convert.FromHexString("4883c4705bc3")).ToArray();
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [style]);
        app.MethodsByAddress[128] = [target];
        try
        {
            if (invalid != null) { Assert.That(() => Lift(context, program), Throws.TypeOf<DecompilerException>()); return; }
            Lift(context, program);
        }
        finally { app.MethodsByAddress.Remove(128); }
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [root.ToTypeSignature()])); owner.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Length))
            .Concat(Convert.FromHexString("488b014833410848334110c3")).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address); var storage = Marshal.AllocHGlobal(24);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var loaded = Reflection.Assembly.Load(image); var rootType = loaded.GetType("Tests.Style")!; var scalar = loaded.GetType("Tests.Color")!;
                int[] patterns = [0, 1, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, 0x7f812345];
                for (var lane = 0; lane < 6; lane++) foreach (var bits in patterns)
                {
                    int[] words = [0, 0x12345678, -1, int.MinValue, 0x7fc12345, 1]; words[lane] = bits;
                    for (var index = 0; index < words.Length; index++) Marshal.WriteInt32(storage, index * 4, words[index]);
                    var value = Activator.CreateInstance(rootType)!; var valueColor = Activator.CreateInstance(scalar)!;
                    var colorFields = color.Fields.Where(field => !field.IsStatic).ToArray();
                    for (var index = 0; index < 4; index++) scalar.GetField(colorFields[index].Name)!.SetValue(valueColor, BitConverter.Int32BitsToSingle(words[index + 1]));
                    var keyField = rootType.GetField(nativeFields[0].Name)!;
                    keyField.SetValue(value, Enum.ToObject(keyField.FieldType, words[0]));
                    rootType.GetField(nativeFields[1].Name)!.SetValue(value, valueColor); rootType.GetField(nativeFields[2].Name)!.SetValue(value, words[5]);
                    Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [value]), Is.EqualTo(native(storage)));
                    for (var index = 0; index < 4; index++)
                        Assert.That(BitConverter.SingleToInt32Bits((float)scalar.GetField(colorFields[index].Name)!.GetValue(valueColor)!), Is.EqualTo(words[index + 1]));
                    for (var index = 0; index < words.Length; index++) Assert.That(Marshal.ReadInt32(storage, index * 4), Is.EqualTo(words[index]));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    private (TypeDefinition Root, TypeDefinition Child) Models(ModuleDefinition module)
    {
        var child = new TypeDefinition("Tests", "Vector", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(child);
        vector.PutExtraData("AsmResolverType", child);
        foreach (var field in vector.Fields.Where(field => !field.IsStatic))
        {
            var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            child.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var root = new TypeDefinition("Tests", "Bounds", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(root);
        bounds.PutExtraData("AsmResolverType", root);
        foreach (var field in bounds.Fields.Where(field => !field.IsStatic))
        {
            var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            root.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        return (root, child);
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
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        CallResultRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        FloatLiteralRecovery.Run(context); CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Compute(IntPtr bytes);
}
