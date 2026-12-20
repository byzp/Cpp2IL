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
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeConstantSliceTests
{
    [Test]
    public void ConstantRegisterSlicesKeepNativeSignednessAndUnwrittenBits()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        const string initial = "48b8f0debc9a78563412";
        (string, string)[] fixtures = [
            ("Dword", "b800000080c3"), ("Word", initial + "66b8ff80c3"), ("Byte", initial + "b080c3"),
            ("HighByte", initial + "b480c3"), ("SignedByte", initial + "480fbec0c3"),
            ("SignedWord", initial + "480fbfc0c3"), ("SignedDword", initial + "4863c0c3"),
            ("UnsignedHighByte", initial + "0fb6c4c3"), ("UnsignedWord", initial + "0fb7c0c3"),
            ("DefinedLowByte", "b0800fb6c0c3"), ("DefinedHighByte", "b4800fb6c4c3"), ("DefinedWord", "66b8ff800fb7c0c3"),
        ];
        // Avoid the pointer test helper's special names for memory extensions.
        fixtures = fixtures.Select((pair, index) => ("Slice" + index, pair.Item2)).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            app.SystemTypes.SystemInt64Type, foldConstants: true);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
            foreach (var type in types)
            {
                var recovered = (Compute)type.GetMethod(name)!.CreateDelegate(typeof(Compute));
                foreach (var old in new long[] { 0, -1, long.MinValue, long.MaxValue, 0x0123456789abcdef })
                    Assert.That(recovered(old, ~old, old), Is.EqualTo(native(old, ~old, old)), name);
            }
        }
    }

    [Test]
    public unsafe void HighByteStoresKeepTheOriginalByteAndNeighboringMemory()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        const string program = "48b8f0debc9a785634128821c3";
        var types = X86PointerMemoryTests.Compile(app, [("Store", program)], app.SystemTypes.SystemInt64Type, foldConstants: true);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<StoreByte>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (StoreByte)type.GetMethod("Store")!.CreateDelegate(typeof(StoreByte));
            byte[] expected = [11, 37, 83]; byte[] actual = [11, 37, 83];
            fixed (byte* e = expected) fixed (byte* a = actual)
                Assert.That(recovered(a + 1, 0, 0), Is.EqualTo(native(e + 1, 0, 0)));
            Assert.That(actual, Is.EqualTo(expected)); Assert.That(actual, Is.EqualTo(new byte[] { 11, 0xde, 83 }));
        }
    }

    [Test]
    public void AFullNativeZeroWriteClearsTheManagedReferenceAndKeepsNullFaults()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Holder",
            app.SystemTypes.SystemObjectType, Reflection.TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemObjectType, Reflection.FieldAttributes.Public, owner, 16);
        owner.Fields.Add(field);
        var assembly = new AssemblyDefinition("ConstantNull" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ConstantNull.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        owner.PutExtraData("AsmResolverType", type);
        var member = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Object); type.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        var context = new InjectedMethodAnalysisContext(owner, "Clear", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [owner]);
        var code = Convert.FromHexString("31c048894110c3");
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(code));
        var instructions = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, instructions));
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context);
        for (var iteration = 0; iteration < 8 && ConstantFolder.Run(context); iteration++) SsaSimplifier.Run(context);
        SsaForm.Remove(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
        var method = new MethodDefinition("Clear", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [type.ToTypeSignature()])); type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var native = new X86PointerMemoryTests.NativeProgram(code);
        var clear = Marshal.GetDelegateForFunctionPointer<Clear>(native.Address); var storage = Marshal.AllocHGlobal(24);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var loaded = Reflection.Assembly.Load(image).GetType("Tests.Holder")!;
                var value = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loaded);
                loaded.GetField("Value")!.SetValue(value, new object()); Marshal.WriteInt64(storage, 16, 0x123456789abcdef);
                clear(storage); loaded.GetMethod("Clear")!.Invoke(null, [value]);
                Assert.That(Marshal.ReadInt64(storage, 16), Is.EqualTo(0)); Assert.That(loaded.GetField("Value")!.GetValue(value), Is.Null);
                GC.Collect(); GC.WaitForPendingFinalizers(); Assert.That(loaded.GetField("Value")!.GetValue(value), Is.Null);
                var error = Assert.Throws<Reflection.TargetInvocationException>(() => loaded.GetMethod("Clear")!.Invoke(null, [null]));
                Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MergedPartialWritesPreserveTheStoredBooleanAndOriginalNullFault(bool observeHighBits)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Holder",
            app.SystemTypes.SystemObjectType, Reflection.TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemBooleanType, Reflection.FieldAttributes.Public, owner, 16);
        owner.Fields.Add(field);
        var wideField = new InjectedFieldAnalysisContext("FullValue", app.SystemTypes.SystemInt64Type, Reflection.FieldAttributes.Public, owner, 24);
        owner.Fields.Add(wideField);
        var assembly = new AssemblyDefinition("MergedBoolean" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("MergedBoolean.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        owner.PutExtraData("AsmResolverType", type);
        var member = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Boolean); type.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        var wideMember = new FieldDefinition("FullValue", A.FieldAttributes.Public, module.CorLibTypeFactory.Int64); type.Fields.Add(wideMember); wideField.PutExtraData("AsmResolverField", wideMember);
        var context = new InjectedMethodAnalysisContext(owner, "Store", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [owner, app.SystemTypes.SystemInt32Type]);
        // One path writes AL over a managed object address. The other writes
        // EAX and then SETG AL. Only the merged low byte reaches the field.
        var code = Convert.FromHexString("4889c885d27504b001eb0889d083fa000f9fc0884110" + (observeHighBits ? "48894118" : "") + "c3");
        context.RawBytes = new BinarySlice(code);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(code));
        var instructions = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, instructions));
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        context.ControlFlowGraph.RemoveUnreachableBlocks(); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        if (!observeHighBits)
            Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.IntegerInsert && i.Operands[1] is LocalVariable { Type: var old } && old == owner), Is.False);
        SsaForm.Remove(context); Simplifier.Simplify(context);
        var method = new MethodDefinition("Store", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [type.ToTypeSignature(), module.CorLibTypeFactory.Int32])); type.Methods.Add(method);
        if (observeHighBits)
        {
            Assert.That(Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(context, method))!.Message,
                Does.Contain("Cannot preserve partial writes"));
            return;
        }
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var native = Marshal.GetDelegateForFunctionPointer<StoreBoolean>(cpu.Address); var storage = Marshal.AllocHGlobal(24);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var loaded = Reflection.Assembly.Load(image).GetType("Tests.Holder")!;
                var value = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loaded);
                foreach (var input in new[] { int.MinValue, -256, -1, 0, 1, 256, int.MaxValue })
                foreach (var previous in new[] { false, true })
                {
                    for (var index = 0; index < 24; index++) Marshal.WriteByte(storage, index, 0x5a);
                    Marshal.WriteByte(storage, 16, previous ? (byte)1 : (byte)0);
                    loaded.GetField("Value")!.SetValue(value, previous);
                    native(storage, input); loaded.GetMethod("Store")!.Invoke(null, [value, input]);
                    Assert.That(loaded.GetField("Value")!.GetValue(value), Is.EqualTo(Marshal.ReadByte(storage, 16) != 0));
                    for (var index = 0; index < 24; index++) if (index != 16) Assert.That(Marshal.ReadByte(storage, index), Is.EqualTo(0x5a));
                }
                var error = Assert.Throws<Reflection.TargetInvocationException>(() => loaded.GetMethod("Store")!.Invoke(null, [null, 1]));
                Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [Test]
    public unsafe void MergedByteSlicesKeepOtherObservedRegisterBits()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        // R8 supplies the original full register. Both paths replace only AL,
        // then store that byte and return every bit of RAX.
        (string Name, string Program)[] fixtures = [("Merged", "4c89c085d27504b080eb02b07f8801c3"),
            ("Loop", "4c89c085d27406b07fffca75fa8801c3")];
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            foldConstants: true, recoverIntegerSlices: true, analyzeStack: true);
        foreach (var (name, program) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<StoreByte>(cpu.Address);
            foreach (var type in types)
            foreach (var branch in new[] { 0, 1, 2, 5 })
            foreach (var old in new[] { 0L, -1L, long.MinValue, long.MaxValue, 0x0123456789abcdefL })
            {
                var recovered = (StoreByte)type.GetMethod(name)!.CreateDelegate(typeof(StoreByte));
                byte[] expected = [11, 37, 83]; byte[] actual = [11, 37, 83];
                fixed (byte* e = expected) fixed (byte* a = actual)
                    Assert.That(recovered(a + 1, branch, old), Is.EqualTo(native(e + 1, branch, old)));
                Assert.That(actual, Is.EqualTo(expected));
            }
        }
    }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Compute(long input, long unused, long old);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void Clear(IntPtr instance);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void StoreBoolean(IntPtr instance, int input);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private unsafe delegate long StoreByte(byte* destination, long unused, long old);
}
