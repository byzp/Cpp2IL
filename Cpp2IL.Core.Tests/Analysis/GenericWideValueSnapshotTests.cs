using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericWideValueSnapshotTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void AClosedFieldSnapshotKeepsItsOriginalValueAcrossMutationAndCollection(bool reference, bool padded)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var resultType = reference ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemInt64Type;
        var firstType = padded ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemObjectType;
        using var fixture = new Fixture(app, firstType, resultType, null);
        var input = new LocalVariable("input", new Register(null, "rcx"), new ByRefTypeAnalysisContext(fixture.Closed)) { ParameterIndex = 0 };
        var replacement = new LocalVariable("replacement", new Register(null, "rdx"), resultType) { ParameterIndex = 1 };
        var vector = new LocalVariable("vector", new Register(null, "xmm0", 1));
        var storage = new LocalVariable("spill", new Register(null, "native_stack_wide_fixture") { IsStorage = true });
        var output = new LocalVariable("output", new Register(null, "rax", 1), resultType);
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", resultType,
            MethodAttributes.Public | MethodAttributes.Static, [input.Type!, resultType]);
        var mutate = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Change", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [input.Type!, resultType]);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, fixture.Module.CorLibTypeFactory.Object.Type);
        fixture.Module.TopLevelTypes.Add(calls);
        var closed = fixture.Closed.ToTypeSignature() as GenericInstanceTypeSignature;
        Assert.That(closed, Is.Not.Null);
        var change = new MethodDefinition("Change", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(fixture.Module.CorLibTypeFactory.Void, [closed!.MakeByReferenceType(), resultType.ToTypeSignature()]));
        calls.Methods.Add(change); mutate.PutExtraData("AsmResolverMethod", change);
        var field = fixture.Model.Fields[1];
        var member = new MemberReference(closed.ToTypeDefOrRef(), field.Name, field.Signature);
        change.CilMethodBody = new CilMethodBody();
        var il = change.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Call, fixture.Module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!));
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, member); il.Add(CilOpCodes.Ret);
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(1, OpCode.Move, vector, new MemoryOperand(input) { WidthBits = 128 }),
            new Instruction(2, OpCode.Move, new MemoryOperand(storage) { WidthBits = 128 }, vector),
            new Instruction(3, OpCode.CallVoid, mutate, input, replacement),
            new Instruction(4, OpCode.Move, output, new MemoryOperand(storage, addend: 8) { WidthBits = 64 }),
            new Instruction(5, OpCode.Return, output)]);
        Assert.That(NativeWideValueSpills.Run(method), Is.True);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.Operands.OfType<MemoryOperand>().Any(m => m.Base == storage)), Is.False);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(resultType.ToTypeSignature(), [closed.MakeByReferenceType(), resultType.ToTypeSignature()]));
        calls.Methods.Add(run); IlGenerator.GenerateIl(method, run);
        Assert.That(method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        using var native = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("4883ec380f10010f1144242048895108488b4424284883c438c3"));
        var copy = Marshal.GetDelegateForFunctionPointer<NativeCopy>(native.Address);
        var memory = Marshal.AllocHGlobal(16);
        try
        {
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = System.Reflection.Assembly.Load(bytes);
            var record = loaded.GetType("Tests.Record`2")!.MakeGenericType(padded ? typeof(int) : typeof(object), reference ? typeof(object) : typeof(long));
            foreach (var value in new long[] { 0, -1, long.MinValue, long.MaxValue, 0x123456789abcdef })
            {
                var instance = Activator.CreateInstance(record)!;
                object before = reference ? new object() : value;
                object after = reference ? new object() : ~value;
                object marker = padded ? 73 : new object();
                record.GetField("First")!.SetValue(instance, marker); record.GetField("Second")!.SetValue(instance, before);
                object[] args = [instance, after];
                Marshal.WriteInt64(memory, padded ? 73 : 7);
                Marshal.WriteInt64(memory, 8, reference ? 1 : value);
                Assert.That(copy(memory, reference ? 2 : ~value), Is.EqualTo(reference ? 1 : value));
                var observed = loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, args);
                Assert.That(observed, reference ? Is.SameAs(before) : Is.EqualTo(before));
                Assert.That(record.GetField("Second")!.GetValue(args[0]), reference ? Is.SameAs(after) : Is.EqualTo(after));
                Assert.That(record.GetField("First")!.GetValue(args[0]), padded ? Is.EqualTo(marker) : Is.SameAs(marker));
                Assert.That(Marshal.ReadInt64(memory, 8), Is.EqualTo(reference ? 2 : ~value));
                Assert.That(Marshal.ReadInt64(memory), Is.EqualTo(padded ? 73 : 7));
            }
        }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("field order")]
    [TestCase("field type")]
    [TestCase("field scope")]
    [TestCase("field name")]
    [TestCase("layout")]
    [TestCase("packing")]
    [TestCase("size")]
    [TestCase("open")]
    public void AClosedSnapshotCannotHideAnUnprovedEmittedLayout(string mismatch)
    {
        using var fixture = new Fixture(app, app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType, mismatch);
        Assert.That(() => NativeSymbolicValueLayout.Require(fixture.Closed), Throws.TypeOf<DecompilerException>());
    }

    [TestCase(false)]
    [TestCase(true)]
    public void SpillEscapesAndPartialReferenceLoadsStayUnrecovered(bool escape)
    {
        using var fixture = new Fixture(app, app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType, null);
        var input = new LocalVariable("input", new Register(null, "rcx"), new ByRefTypeAnalysisContext(fixture.Closed)) { ParameterIndex = 0 };
        var vector = new LocalVariable("vector", new Register(null, "xmm0", 1));
        var storage = new LocalVariable("spill", new Register(null, "native_stack_wide_fixture") { IsStorage = true });
        var output = new LocalVariable("output", new Register(null, "rax", 1), app.SystemTypes.SystemObjectType);
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, [input.Type!]);
        var reader = escape ? (IOperand)new AddressOf(storage) : new MemoryOperand(storage, addend: 8) { WidthBits = 32 };
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(1, OpCode.Move, vector, new MemoryOperand(input) { WidthBits = 128 }),
            new Instruction(2, OpCode.Move, new MemoryOperand(storage) { WidthBits = 128 }, vector),
            new Instruction(3, OpCode.Move, output, reader), new Instruction(4, OpCode.Return, output)]);
        Assert.That(NativeWideValueSpills.Run(method), Is.False);
    }

    private sealed class Fixture : IDisposable
    {
        public AssemblyDefinition Assembly { get; }
        public ModuleDefinition Module => Assembly.ManifestModule!;
        public TypeDefinition Model { get; }
        public GenericInstanceTypeAnalysisContext Closed { get; }

        public Fixture(ApplicationAnalysisContext app, TypeAnalysisContext first, TypeAnalysisContext second, string? invalid)
        {
            var name = "GenericWide" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
            Assembly.Modules.Add(new ModuleDefinition(name + ".dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))));
            var owner = app.InjectAssembly(name, new Version(1, 0, 0, 0)).InjectType("Tests", "Record`2", app.SystemTypes.SystemValueTypeType,
                TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            var a = new GenericParameterTypeAnalysisContext("TFirst", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
            var b = new GenericParameterTypeAnalysisContext("TSecond", 1, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
            owner.GenericParameters.Add(a); owner.GenericParameters.Add(b);
            Model = new TypeDefinition("Tests", "Record`2", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            Model.GenericParameters.Add(new GenericParameter("TFirst")); Model.GenericParameters.Add(new GenericParameter("TSecond"));
            Module.TopLevelTypes.Add(Model); owner.PutExtraData("AsmResolverType", Model);
            foreach (var (fieldName, parameter) in new[] { ("First", a), ("Second", b) })
            {
                var field = new InjectedFieldAnalysisContext(fieldName, parameter, FieldAttributes.Public, owner, 0); owner.Fields.Add(field);
                var emitted = new FieldDefinition(fieldName, A.FieldAttributes.Public, parameter.ToTypeSignature());
                Model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
            }
            Closed = owner.MakeGenericInstanceType([invalid == "open" ? a : first, second]);
            if (invalid == "field order") { var field = Model.Fields[0]; Model.Fields.Remove(field); Model.Fields.Add(field); }
            if (invalid == "field type") Model.Fields[1].Signature!.FieldType = Module.CorLibTypeFactory.Int64;
            if (invalid == "field name") Model.Fields[1].Name = "DifferentField";
            if (invalid == "field scope") Model.Fields[1].Signature!.FieldType = new TypeReference(new AssemblyReference("OtherCore", new Version(1, 0, 0, 0)), "System", "Object").ToTypeSignature(false);
            if (invalid == "layout") Model.Attributes &= ~A.TypeAttributes.LayoutMask;
            if (invalid == "packing") Model.ClassLayout = new ClassLayout(1, 0);
            if (invalid == "size") Model.ClassLayout = new ClassLayout(0, 8);
        }

        public void Dispose() { }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeCopy(IntPtr memory, long replacement);
}
