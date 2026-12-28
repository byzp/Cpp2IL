using System;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericReferenceLeafMetadataTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void ClosedGenericReferenceLeafReadsAndWritesTheOriginalField(bool write)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var f = new Fixture("System.ValueTuple`2");
        IlGenerator.GenerateIl(f.Read, f.ReadDefinition);
        if (write) IlGenerator.GenerateIl(f.Write, f.WriteDefinition);
        else { f.WriteDefinition.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody(); f.WriteDefinition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldnull); f.WriteDefinition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Throw); }
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly);
        using var reader = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488b4118c3"));
        using var writer = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("48895118488b4118c3"));
        var nativeRead = Marshal.GetDelegateForFunctionPointer<NativeRead>(reader.Address);
        var nativeWrite = Marshal.GetDelegateForFunctionPointer<NativeWrite>(writer.Address);
        var storage = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(binary); var holder = loaded.GetType("Tests.Holder")!;
                var read = holder.GetMethod("Read")!; var set = holder.GetMethod("Write")!; var value = holder.GetField("Value")!;
                object?[] values = [null, new object(), new string('x', 2), new string('x', 2)];
                for (var index = 0; index < values.Length; index++)
                {
                    var owner = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holder);
                    value.SetValue(owner, (39, values[index])); Marshal.WriteInt64(storage, 24, index);
                    Assert.That(read.Invoke(null, [owner]), Is.SameAs(values[(int)nativeRead(storage)]));
                    if (write)
                    {
                        var replacement = (index + 1) % values.Length;
                        Assert.That(set.Invoke(null, [owner, values[replacement]]), Is.SameAs(values[(int)nativeWrite(storage, replacement)]));
                        Assert.That(read.Invoke(null, [owner]), Is.SameAs(values[replacement]));
                        Assert.That(((ValueTuple<int, object?>)value.GetValue(owner)!).Item1, Is.EqualTo(39));
                    }
                }
                var exception = Assert.Throws<TargetInvocationException>(() => read.Invoke(null, [null]));
                Assert.That(exception!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [Test]
    public void ClosedGenericMetadataKeepsPrivateFrameworkFieldsInaccessible()
    {
        var f = new Fixture("System.Collections.Generic.KeyValuePair`2");
        Assert.That(NativePropertyFieldReads.IsPrivateOutsideOwner(f.Access.FieldPath[^1], f.ReadDefinition), Is.True);
        var exception = Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(f.Read, f.ReadDefinition));
        Assert.That(exception!.Message, Does.Contain("inaccessible managed reference"));
    }

    [Test]
    public void ClosedGenericMetadataKeepsReadonlyStorageImmutable()
    {
        var f = new Fixture("System.ValueTuple`2");
        f.Access.FieldPath[^1].GetFieldDefinition().IsInitOnly = true;
        IlGenerator.GenerateIl(f.Read, f.ReadDefinition);
        Assert.That(() => IlGenerator.GenerateIl(f.Write, f.WriteDefinition), Throws.TypeOf<DecompilerException>().With.Message.Contains("readonly managed reference field storage"));
    }

    [Test]
    public void SingleReferenceFrameworkValueKeepsTaskIdentityAndCompactingGc()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var f = new Fixture("System.Runtime.CompilerServices.TaskAwaiter`1");
        var leaf = f.Access.FieldPath[^1]; var ownerType = ((GenericInstanceTypeAnalysisContext)leaf.DeclaringType).GenericType;
        Assert.That(NativePropertyFieldReads.IsSingleReferenceStorage(leaf), Is.True,
            "fields=" + string.Join(',', ownerType.Fields.Select(field => field.Name + ":" + field.FieldType.FullName + ":" + field.Attributes))
            + ";cctor=" + ownerType.Definition?.HasCctor + ";methods=" + string.Join(',', ownerType.Methods.Select(method => method.Name))
            + ";size=" + Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(leaf.DeclaringType, 8)
            + ";As=" + string.Join(';', leaf.AppContext.AssembliesByName["mscorlib"].GetTypeByFullName("System.Runtime.CompilerServices.Unsafe")!.Methods.Where(method => method.Name == "As").Select(method => method.FullNameWithSignature + ":" + method.Attributes)));
        IlGenerator.GenerateIl(f.Read, f.ReadDefinition);
        f.WriteDefinition.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
        f.WriteDefinition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldnull); f.WriteDefinition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Throw);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488b4110c3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address); var storage = Marshal.AllocHGlobal(24);
        try
        {
            System.Threading.Tasks.Task<int>?[] tasks = [null, System.Threading.Tasks.Task.FromResult(1), System.Threading.Tasks.Task.FromResult(1), System.Threading.Tasks.Task.FromException<int>(new InvalidOperationException("failure"))];
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var holder = System.Reflection.Assembly.Load(binary).GetType("Tests.Holder")!;
                var read = holder.GetMethod("Read")!;
                for (var index = 0; index < tasks.Length; index++)
                {
                    var owner = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holder);
                    holder.GetField("Value")!.SetValue(owner, tasks[index] == null ? default(System.Runtime.CompilerServices.TaskAwaiter<int>) : tasks[index]!.GetAwaiter());
                    Marshal.WriteInt64(storage, 16, index);
                    GC.Collect(2, GCCollectionMode.Forced, true, true);
                    Assert.That(read.Invoke(null, [owner]), Is.SameAs(tasks[(int)native(storage)]));
                }
                var exception = Assert.Throws<TargetInvocationException>(() => read.Invoke(null, [null]));
                Assert.That(exception!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
        Assert.That(() => IlGenerator.GenerateIl(f.Write, f.WriteDefinition), Throws.TypeOf<DecompilerException>().With.Message.Contains("readonly managed reference field storage"));
    }

    private sealed class Fixture
    {
        internal readonly AssemblyDefinition Assembly;
        internal readonly InjectedMethodAnalysisContext Read, Write;
        internal readonly MethodDefinition ReadDefinition, WriteDefinition;
        internal readonly NativeScalarFieldAccessAnalysisContext Access;
        internal Fixture(string typeName)
        {
            var app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var single = typeName == "System.Runtime.CompilerServices.TaskAwaiter`1";
            var pair = app.AssembliesByName["mscorlib"].GetTypeByFullName(typeName)!.MakeGenericInstanceType(single ? [app.SystemTypes.SystemInt32Type] : [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemObjectType]);
            Assembly = new AssemblyDefinition("GenericReferenceLeaf" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("GenericReferenceLeaf.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); Assembly.Modules.Add(module);
            var holder = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Holder", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var definition = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(definition); holder.PutExtraData("AsmResolverType", definition);
            var field = new InjectedFieldAnalysisContext("Value", pair, FieldAttributes.Public, holder, 16); holder.Fields.Add(field);
            var emitted = new FieldDefinition("Value", A.FieldAttributes.Public, pair.ToTypeSignature()); definition.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
            Access = NativeScalarFieldAccessAnalysisContext.CreateSlice(field, new MemoryOperand { WidthBits = 64 }, single ? 0 : 8);
            Assert.That(Access.IsManagedReferenceLeaf, Is.True); Assert.That(Access.FieldPath[^1], Is.TypeOf<ConcreteGenericFieldAnalysisContext>());
            var returnedType = single ? Access.FieldType : app.SystemTypes.SystemObjectType;
            Read = new InjectedMethodAnalysisContext(holder, "Read", returnedType, MethodAttributes.Public | MethodAttributes.Static, [holder]);
            Write = new InjectedMethodAnalysisContext(holder, "Write", returnedType, MethodAttributes.Public | MethodAttributes.Static, [holder, returnedType]);
            ReadDefinition = Define(Read); WriteDefinition = Define(Write);
            var owner = new LocalVariable("owner", new Register(null, "owner"), holder) { ParameterIndex = 0 };
            var input = new LocalVariable("input", new Register(null, "input"), returnedType) { ParameterIndex = 1 };
            var result = new LocalVariable("result", new Register(null, "result"), returnedType);
            var access = new FieldReference(Access, owner, Access.Offset);
            Read.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, result, access), new Instruction(1, OpCode.Return, result)]);
            Write.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, access, input), new Instruction(1, OpCode.Move, result, access), new Instruction(2, OpCode.Return, result)]);
            MethodDefinition Define(MethodAnalysisContext method)
            {
                var result = new MethodDefinition(method.Name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                    MethodSignature.CreateStatic(method.ReturnType.ToTypeSignature(), method.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature())));
                definition.Methods.Add(result); method.PutExtraData("AsmResolverMethod", result); return result;
            }
        }
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeRead(nint owner);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeWrite(nint owner, long value);
}
