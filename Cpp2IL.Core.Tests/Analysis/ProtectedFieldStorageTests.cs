using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ProtectedFieldStorageTests
{
    [TestCase(FieldAttributes.Family, false, false)]
    [TestCase(FieldAttributes.Family, false, true)]
    [TestCase(FieldAttributes.FamORAssem, false, false)]
    [TestCase(FieldAttributes.FamANDAssem, true, false)]
    public unsafe void DerivedReceiverRetainsNativeReadsWritesAliasesAndUnmodifiedCSharp(FieldAttributes access, bool sameAssembly, bool deeperReceiver)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var f = new Fixture(access, sameAssembly, deeperReceiver: deeperReceiver);
        foreach (var method in f.Methods)
        {
            var definition = method.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            IlGenerator.GenerateIl(method, definition);
            Assert.That(method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            Assert.That(definition.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IFieldDescriptor), Is.True);
        }
        Assert.That(NativePropertyFieldReads.StorageHelper(f.Field, true), Is.Null, "framework owners cannot supply an injected accessor");
        var originalOwner = MetadataInitializationFlagRecoveryTests.Serialize(f.Owner.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var originalCaller = MetadataInitializationFlagRecoveryTests.Serialize(f.Caller.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var directory = Path.Combine(Path.GetTempPath(), "ProtectedFields" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, f.Owner.Name + ".dll"), originalOwner);
            File.WriteAllBytes(Path.Combine(directory, f.Caller.Name + ".dll"), originalCaller);
            var rebuiltOwner = PrivateFieldStorageTests.Recompile(directory, f.Owner.Name, []);
            File.WriteAllBytes(Path.Combine(directory, f.Owner.Name + ".dll"), rebuiltOwner);
            var rebuiltCaller = sameAssembly ? rebuiltOwner : PrivateFieldStorageTests.Recompile(directory, f.Caller.Name, [rebuiltOwner]);
            using var reader = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488b4110c3"));
            using var writer = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("48895110488b4110c3"));
            var nativeRead = Marshal.GetDelegateForFunctionPointer<NativeRead>(reader.Address);
            var nativeWrite = Marshal.GetDelegateForFunctionPointer<NativeWrite>(writer.Address);
            long* storage = stackalloc long[4];
            foreach (var pair in new[] { (originalOwner, originalCaller), (rebuiltOwner, rebuiltCaller) })
            {
                var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
                try
                {
                    var owner = loader.LoadFromStream(new MemoryStream(pair.Item1));
                    loader.Resolving += (_, name) => name.Name == owner.GetName().Name ? owner : null;
                    var caller = sameAssembly ? owner : loader.LoadFromStream(new MemoryStream(pair.Item2));
                    var baseType = owner.GetType("Tests.Base")!; var child = caller.GetType("Tests.Child")!;
                    var field = baseType.GetField("Storage", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    Assert.That(field.Attributes & FieldAttributes.FieldAccessMask, Is.EqualTo(access));
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(deeperReceiver ? caller.GetType("Tests.Grandchild")! : child);
                    foreach (var value in new[] { 0L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL })
                    {
                        storage[2] = value; field.SetValue(instance, value);
                        Assert.That(child.GetMethod("Read")!.Invoke(null, [instance]), Is.EqualTo(nativeRead((IntPtr)storage)));
                        Assert.That(child.GetMethod("Write")!.Invoke(null, [instance, ~value]), Is.EqualTo(nativeWrite((IntPtr)storage, ~value)));
                        Assert.That(field.GetValue(instance), Is.EqualTo(storage[2]));
                        child.GetMethod("SetThroughAddress")!.Invoke(null, [instance, value]);
                        Assert.That(field.GetValue(instance), Is.EqualTo(value));
                    }
                    foreach (var name in new[] { "Read", "Write", "SetThroughAddress" })
                    {
                        var error = Assert.Throws<TargetInvocationException>(() => child.GetMethod(name)!.Invoke(null, name == "Read" ? [null] : [null, 7L]));
                        Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    [TestCase("base receiver")]
    [TestCase("sibling receiver")]
    [TestCase("private field")]
    [TestCase("restricted assembly")]
    [TestCase("hidden field")]
    public void InheritanceDoesNotPermitUnrelatedReceiversOrPrivateStorage(string reason)
    {
        var access = reason == "private field" ? FieldAttributes.Private : reason == "restricted assembly" ? FieldAttributes.FamANDAssem : FieldAttributes.Family;
        var f = new Fixture(access, false, reason);
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(f.Methods[0], f.Methods[0].GetExtraData<MethodDefinition>("AsmResolverMethod")!));
    }

    private sealed class Fixture
    {
        internal readonly AssemblyAnalysisContext Owner;
        internal readonly AssemblyAnalysisContext Caller;
        internal readonly FieldAnalysisContext Field;
        internal readonly InjectedMethodAnalysisContext[] Methods;

        internal Fixture(FieldAttributes access, bool sameAssembly, string? reason = null, bool deeperReceiver = false)
        {
            var app = TestGameLoader.LoadSimple2019Game();
            Owner = app.InjectAssembly("System.ProtectedStorage" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var baseType = Owner.InjectType("Tests", "Base", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Field = new InjectedFieldAnalysisContext("Storage", app.SystemTypes.SystemInt64Type, access, baseType, 16); baseType.Fields.Add(Field);
            Caller = sameAssembly ? Owner : app.InjectAssembly("ProtectedStorageCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var child = Caller.InjectType("Tests", "Child", baseType, TypeAttributes.Public);
            if (reason == "hidden field") child.Fields.Add(new InjectedFieldAnalysisContext("Storage", app.SystemTypes.SystemInt64Type, FieldAttributes.Public, child, 24));
            var receiverType = reason == "base receiver" ? baseType : reason == "sibling receiver" ? Caller.InjectType("Tests", "Sibling", baseType, TypeAttributes.Public)
                : deeperReceiver ? Caller.InjectType("Tests", "Grandchild", child, TypeAttributes.Public) : child;
            var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type);
            var read = child.InjectMethodContext("Read", app.SystemTypes.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, receiverType);
            var write = child.InjectMethodContext("Write", app.SystemTypes.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, receiverType, app.SystemTypes.SystemInt64Type);
            var address = child.InjectMethodContext("Address", reference, MethodAttributes.Public | MethodAttributes.Static, receiverType);
            Methods = [read, write, address];
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            foreach (var method in Methods)
            {
                var receiver = new LocalVariable("receiver", new Register(null, "rcx"), receiverType) { ParameterIndex = 0 };
                var value = new LocalVariable("value", new Register(null, "rdx"), app.SystemTypes.SystemInt64Type) { ParameterIndex = 1 };
                var result = new LocalVariable("result", new Register(null, "rax"), method.ReturnType);
                var field = new FieldReference(Field, receiver, Field.Offset);
                var load = new Instruction(1, OpCode.Move, result, method == address ? new AddressOf(field) : field);
                method.ControlFlowGraph = new ISILControlFlowGraph(method == write
                    ? [new Instruction(0, OpCode.Move, field, value), load, new Instruction(2, OpCode.Return, result)]
                    : [load, new Instruction(2, OpCode.Return, result)]);
            }
            var definition = child.GetExtraData<TypeDefinition>("AsmResolverType")!;
            var addressDefinition = address.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            var setter = new MethodDefinition("SetThroughAddress", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(definition.DeclaringModule!.CorLibTypeFactory.Void, [addressDefinition.Signature!.ParameterTypes[0], definition.DeclaringModule.CorLibTypeFactory.Int64]));
            definition.Methods.Add(setter); setter.CilMethodBody = new CilMethodBody();
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); setter.CilMethodBody.Instructions.Add(CilOpCodes.Call, addressDefinition);
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1); setter.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I8); setter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeRead(IntPtr receiver);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeWrite(IntPtr receiver, long value);
}
