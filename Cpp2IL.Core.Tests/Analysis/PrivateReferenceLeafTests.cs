using System;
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
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class PrivateReferenceLeafTests
{
    [TestCase("leaf", false)]
    [TestCase("leaf", true)]
    [TestCase("parent", false)]
    [TestCase("parent", true)]
    [TestCase("root", false)]
    [TestCase("root", true)]
    [TestCase("readonly root", false)]
    [TestCase("readonly parent", false)]
    [TestCase("readonly leaf", false)]
    [TestCase("public readonly root", false)]
    [TestCase("public readonly parent", false)]
    [TestCase("public readonly leaf", false)]
    [TestCase("seeded leaf", false)]
    public unsafe void PrivateNestedReferenceStorageRetainsNativeIdentityAndRecompiledCSharp(string kind, bool write)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var f = new Fixture(kind);
        if (kind == "seeded leaf")
        {
            var result = (LocalVariable)f.Read.ControlFlowGraph!.Instructions.First(instruction => instruction.OpCode == OpCode.Move).Destination!;
            result.Type = f.Read.AppContext.SystemTypes.SystemInt64Type;
            var returned = new LocalVariable("returned", new Register(null, "returned"), f.Read.AppContext.SystemTypes.SystemObjectType);
            var load = f.Read.ControlFlowGraph.Instructions.First(instruction => instruction.OpCode == OpCode.Move);
            f.Read.ControlFlowGraph = new ISILControlFlowGraph([load, new Instruction(1, OpCode.Move, returned, result), new Instruction(2, OpCode.Return, returned)]);
            LocalVariables.ResolveTypesAndFields(f.Read);
            Assert.That(result.Type, Is.SameAs(f.Read.AppContext.SystemTypes.SystemObjectType));
        }
        IlGenerator.GenerateIl(f.Read, f.ReadDefinition);
        if (write)
        {
            IlGenerator.GenerateIl(f.Write, f.WriteDefinition);
            IlGenerator.GenerateIl(f.Address, f.AddressDefinition);
        }
        else
        {
            f.WriteDefinition.CilMethodBody = new CilMethodBody(); f.WriteDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull); f.WriteDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
            f.AddressDefinition.CilMethodBody = new CilMethodBody(); f.AddressDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull); f.AddressDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
        }
        Assert.That(f.Read.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly);
        var bodies = f.Assembly.ManifestModule!.GetAllTypes().SelectMany(type => type.Methods).ToDictionary(method => method, method => method.CilMethodBody);
        foreach (var method in bodies.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "PrivateReferenceStream" + Guid.NewGuid().ToString("N"));
        byte[] streamed;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([f.Assembly], directory, releaseMethodBodies: true, fillOneMethod: method =>
            {
                if (ReferenceEquals(method, f.ReadDefinition)) IlGenerator.GenerateIl(f.Read, method);
                else if (write && ReferenceEquals(method, f.WriteDefinition)) IlGenerator.GenerateIl(f.Write, method);
                else if (write && ReferenceEquals(method, f.AddressDefinition)) IlGenerator.GenerateIl(f.Address, method);
                else method.CilMethodBody = bodies[method];
                Assert.That(f.Assembly.ManifestModule.GetAllTypes().Sum(type => type.Methods.Count), Is.EqualTo(bodies.Count));
            });
            Assert.That(bodies.Keys.All(method => method.CilMethodBody == null), Is.True);
            streamed = File.ReadAllBytes(Path.Combine(directory, f.Assembly.ManifestModule.Name!));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
        using var reader = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488b4120c3"));
        using var writer = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("48895120488b4120c3"));
        var nativeRead = Marshal.GetDelegateForFunctionPointer<NativeRead>(reader.Address);
        var nativeWrite = Marshal.GetDelegateForFunctionPointer<NativeWrite>(writer.Address);
        var storage = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image), streamed, NativeScalarStackStorageTests.Recompile(streamed) })
            {
                var loaded = System.Reflection.Assembly.Load(binary); var holder = loaded.GetType("Tests.Holder")!;
                var outer = loaded.GetType("Tests.Outer")!; var inner = loaded.GetType("Tests.Inner")!;
                var rootField = holder.GetField("Value", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!;
                var parentField = outer.GetField("Inner", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!;
                var leafField = inner.GetField("Reference", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!;
                Assert.That(rootField.IsPrivate, Is.EqualTo(kind.Contains("root") && !kind.StartsWith("public ")));
                Assert.That(parentField.IsPrivate, Is.EqualTo(kind.Contains("parent") && !kind.StartsWith("public ")));
                Assert.That(leafField.IsPrivate, Is.EqualTo(kind.Contains("leaf") && !kind.StartsWith("public ")));
                Assert.That(rootField.IsInitOnly, Is.EqualTo(kind.EndsWith("readonly root")));
                Assert.That(parentField.IsInitOnly, Is.EqualTo(kind.EndsWith("readonly parent")));
                Assert.That(leafField.IsInitOnly, Is.EqualTo(kind.EndsWith("readonly leaf")));
                var calls = loaded.GetType("Tests.Calls")!;
                object?[] values = [null, new object(), new string('a', 2), new string('a', 2)];
                for (var index = 0; index < values.Length; index++)
                {
                    var innerValue = Activator.CreateInstance(inner)!; inner.GetField("Counter")!.SetValue(innerValue, 19); leafField.SetValue(innerValue, values[index]);
                    var outerValue = Activator.CreateInstance(outer)!; outer.GetField("Tag")!.SetValue(outerValue, 41L); parentField.SetValue(outerValue, innerValue);
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holder); rootField.SetValue(instance, outerValue);
                    Marshal.WriteInt64(storage, 32, index);
                    Assert.That(calls.GetMethod("Read")!.Invoke(null, [instance]), Is.SameAs(values[(int)nativeRead(storage)]));
                    if (write)
                    {
                        var replacement = (index + 1) % values.Length;
                        Assert.That(calls.GetMethod("Write")!.Invoke(null, [instance, values[replacement]]), Is.SameAs(values[(int)nativeWrite(storage, replacement)]));
                        calls.GetMethod("SetThroughAddress")!.Invoke(null, [instance, values[index]]);
                        Assert.That(calls.GetMethod("Read")!.Invoke(null, [instance]), Is.SameAs(values[index]));
                    }
                    var afterOuter = rootField.GetValue(instance)!; var afterInner = parentField.GetValue(afterOuter)!;
                    Assert.That(outer.GetField("Tag")!.GetValue(afterOuter), Is.EqualTo(41L));
                    Assert.That(inner.GetField("Counter")!.GetValue(afterInner), Is.EqualTo(19));
                    Assert.That(leafField.GetValue(afterInner), Is.SameAs(values[index]));
                }
                var error = Assert.Throws<TargetInvocationException>(() => calls.GetMethod("Read")!.Invoke(null, [null]));
                Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                if (write)
                {
                    error = Assert.Throws<TargetInvocationException>(() => calls.GetMethod("Write")!.Invoke(null, [null, new object()]));
                    Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("readonly root")]
    [TestCase("readonly parent")]
    [TestCase("readonly leaf")]
    [TestCase("public readonly root")]
    [TestCase("public readonly parent")]
    [TestCase("public readonly leaf")]
    public void ReadonlyStorageDoesNotExposeAMutableReference(string kind)
    {
        var f = new Fixture(kind);
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(f.Write, f.WriteDefinition));
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(f.Address, f.AddressDefinition));
    }

    [Test]
    public void MultipleNativeDefinitionsDoNotInventAReferenceTypeOrEmitAReferenceAsIntegerBits()
    {
        var f = new Fixture("leaf");
        var read = f.Read.ControlFlowGraph!.Instructions.First(instruction => instruction.OpCode == OpCode.Move);
        var result = (LocalVariable)read.Destination!;
        result.Type = f.Read.AppContext.SystemTypes.SystemInt64Type;
        f.Read.ReturnType = f.Read.AppContext.SystemTypes.SystemInt64Type;
        f.ReadDefinition.Signature!.ReturnType = f.ReadDefinition.DeclaringModule!.CorLibTypeFactory.Int64;
        f.Read.ControlFlowGraph = new ISILControlFlowGraph([read, new Instruction(1, OpCode.Move, result, new Immediate(17)), new Instruction(2, OpCode.Return, result)]);
        LocalVariables.ResolveTypesAndFields(f.Read);
        Assert.That(result.Type, Is.SameAs(f.Read.AppContext.SystemTypes.SystemInt64Type));
        var exception = Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(f.Read, f.ReadDefinition));
        Assert.That(exception!.Message, Does.Contain("managed reference field read as native scalar bits"));
    }

    [Test]
    public void ProvenReferenceLeafRetainsNativeNullComparisonAfterNumericTypeGuess()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var f = new Fixture("leaf");
        var load = f.Read.ControlFlowGraph!.Instructions.First(instruction => instruction.OpCode == OpCode.Move);
        var value = (LocalVariable)load.Destination!;
        value.Type = f.Read.AppContext.SystemTypes.SystemInt64Type;
        var result = new LocalVariable("isNull", new Register(null, "isNull"), f.Read.AppContext.SystemTypes.SystemBooleanType);
        f.Read.ReturnType = f.Read.AppContext.SystemTypes.SystemBooleanType;
        f.ReadDefinition.Signature!.ReturnType = f.ReadDefinition.DeclaringModule!.CorLibTypeFactory.Boolean;
        f.Read.ControlFlowGraph = new ISILControlFlowGraph([
            load, new Instruction(1, OpCode.IntegerCompareFlag, result, value, new Immediate(0), new Immediate(64), new Immediate((long)IntegerFlag.Zero)),
            new Instruction(2, OpCode.Return, result),
        ]);
        LocalVariables.ResolveTypesAndFields(f.Read);
        Assert.That(value.Type, Is.SameAs(f.Read.AppContext.SystemTypes.SystemObjectType));
        IlGenerator.GenerateIl(f.Read, f.ReadDefinition);
        foreach (var method in new[] { f.WriteDefinition, f.AddressDefinition })
        { method.CilMethodBody = new CilMethodBody(); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull); method.CilMethodBody.Instructions.Add(CilOpCodes.Throw); }
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("48837920000f94c00fb6c0c3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        var storage = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(binary); var holder = loaded.GetType("Tests.Holder")!;
                var outer = loaded.GetType("Tests.Outer")!; var inner = loaded.GetType("Tests.Inner")!;
                var leaf = inner.GetField("Reference", BindingFlags.Instance | BindingFlags.NonPublic)!;
                var invoke = loaded.GetType("Tests.Calls")!.GetMethod("Read")!;
                foreach (var input in new object?[] { null, new object(), "value" })
                {
                    var nested = Activator.CreateInstance(inner)!; leaf.SetValue(nested, input);
                    var parent = Activator.CreateInstance(outer)!; outer.GetField("Inner")!.SetValue(parent, nested);
                    var root = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holder); holder.GetField("Value")!.SetValue(root, parent);
                    Marshal.WriteInt64(storage, 32, input == null ? 0 : 0x12345678);
                    Assert.That(invoke.Invoke(null, [root]), Is.EqualTo(native(storage) != 0));
                }
                var exception = Assert.Throws<TargetInvocationException>(() => invoke.Invoke(null, [null]));
                Assert.That(exception!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    private sealed class Fixture
    {
        internal readonly AssemblyDefinition Assembly;
        internal readonly InjectedMethodAnalysisContext Read, Write, Address;
        internal readonly MethodDefinition ReadDefinition, WriteDefinition, AddressDefinition;

        internal Fixture(string kind)
        {
            var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var inner = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Plane")!;
            var outer = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Ray")!;
            inner.Fields.Clear(); outer.Fields.Clear();
            var counter = new InjectedFieldAnalysisContext("Counter", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, inner, 0); inner.Fields.Add(counter);
            var leaf = new InjectedFieldAnalysisContext("Reference", app.SystemTypes.SystemObjectType,
                (kind.Contains("leaf") && !kind.StartsWith("public ") ? FieldAttributes.Private : FieldAttributes.Public) | (kind.EndsWith("readonly leaf") ? FieldAttributes.InitOnly : 0), inner, 8); inner.Fields.Add(leaf);
            var tag = new InjectedFieldAnalysisContext("Tag", app.SystemTypes.SystemInt64Type, FieldAttributes.Public, outer, 0); outer.Fields.Add(tag);
            var parent = new InjectedFieldAnalysisContext("Inner", inner,
                (kind.Contains("parent") && !kind.StartsWith("public ") ? FieldAttributes.Private : FieldAttributes.Public) | (kind.EndsWith("readonly parent") ? FieldAttributes.InitOnly : 0), outer, 8); outer.Fields.Add(parent);
            Assembly = new AssemblyDefinition("PrivateReferenceLeaf" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("PrivateReferenceLeaf.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); Assembly.Modules.Add(module);
            foreach (var pair in new[] { (inner, "Inner"), (outer, "Outer") })
            {
                var type = new TypeDefinition("Tests", pair.Item2, A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
                    module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(type); pair.Item1.PutExtraData("AsmResolverType", type);
            }
            foreach (var field in new[] { counter, leaf, tag, parent })
            {
                var definition = new FieldDefinition(field.Name, (A.FieldAttributes)field.Attributes, field.FieldType.ToTypeSignature());
                field.DeclaringType.GetExtraData<TypeDefinition>("AsmResolverType")!.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
            }
            var holder = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Holder", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var storage = new InjectedFieldAnalysisContext("Value", outer,
                (kind.Contains("root") && !kind.StartsWith("public ") ? FieldAttributes.Private : FieldAttributes.Public) | (kind.EndsWith("readonly root") ? FieldAttributes.InitOnly : 0), holder, 16); holder.Fields.Add(storage);
            var holderDefinition = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(holderDefinition); holder.PutExtraData("AsmResolverType", holderDefinition);
            var root = new FieldDefinition("Value", (A.FieldAttributes)storage.Attributes, outer.ToTypeSignature()); holderDefinition.Fields.Add(root); storage.PutExtraData("AsmResolverField", root);
            var calls = new InjectedTypeAnalysisContext(holder.DeclaringAssembly, "Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var caller = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(caller); calls.PutExtraData("AsmResolverType", caller);
            var access = NativeScalarFieldAccessAnalysisContext.CreateSlice(storage, new MemoryOperand { WidthBits = 64 }, 16);
            Assert.That(access.IsManagedReferenceLeaf, Is.True);
            var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemObjectType);
            Read = new InjectedMethodAnalysisContext(calls, "Read", app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, [holder]);
            Write = new InjectedMethodAnalysisContext(calls, "Write", app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, [holder, app.SystemTypes.SystemObjectType]);
            Address = new InjectedMethodAnalysisContext(calls, "Address", reference, MethodAttributes.Public | MethodAttributes.Static, [holder]);
            ReadDefinition = Define(Read); WriteDefinition = Define(Write); AddressDefinition = Define(Address);
            foreach (var method in new[] { Read, Write, Address })
            {
                var receiver = new LocalVariable("receiver", new Register(null, "rcx"), holder) { ParameterIndex = 0 };
                var value = new LocalVariable("value", new Register(null, "rdx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 1 };
                var result = new LocalVariable("result", new Register(null, "rax"), method.ReturnType);
                var field = new FieldReference(access, receiver, access.Offset);
                var load = new Instruction(1, OpCode.Move, result, method == Address ? new AddressOf(field) : field);
                method.ControlFlowGraph = new ISILControlFlowGraph(method == Write
                    ? [new Instruction(0, OpCode.Move, field, value), load, new Instruction(2, OpCode.Return, result)]
                    : [load, new Instruction(2, OpCode.Return, result)]);
            }
            var setter = new MethodDefinition("SetThroughAddress", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [holderDefinition.ToTypeSignature(), module.CorLibTypeFactory.Object])); caller.Methods.Add(setter);
            setter.CilMethodBody = new CilMethodBody(); setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); setter.CilMethodBody.Instructions.Add(CilOpCodes.Call, AddressDefinition);
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1); setter.CilMethodBody.Instructions.Add(CilOpCodes.Stind_Ref); setter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);

            MethodDefinition Define(MethodAnalysisContext method)
            {
                var definition = new MethodDefinition(method.Name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                    MethodSignature.CreateStatic(method.ReturnType.ToTypeSignature(), method.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature())));
                caller.Methods.Add(definition); method.PutExtraData("AsmResolverMethod", definition); return definition;
            }
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeRead(IntPtr receiver);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeWrite(IntPtr receiver, long value);
}
