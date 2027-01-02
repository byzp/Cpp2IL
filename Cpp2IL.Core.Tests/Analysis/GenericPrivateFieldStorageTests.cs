using System;
using System.Collections.Generic;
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
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericPrivateFieldStorageTests
{
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, false, true)]
    [TestCase(true, true, true)]
    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    public void ClosedGenericStorageKeepsItsValueAndReferenceAcrossAssemblies(bool valueOwner, bool referenceField, bool privateField)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game();
        var owners = app.InjectAssembly("GenericStorageOwners", new Version(1, 0, 0, 0));
        var holder = owners.InjectType("Tests", "Holder`1", valueOwner ? app.SystemTypes.SystemValueTypeType : app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | (valueOwner ? TypeAttributes.SequentialLayout | TypeAttributes.Sealed : 0));
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, holder);
        holder.GenericParameters.Add(parameter);
        var offset = valueOwner ? 0 : 16;
        var field = new InjectedFieldAnalysisContext("Storage", parameter, privateField ? FieldAttributes.Private : FieldAttributes.Public, holder, offset);
        holder.Fields.Add(field);
        var fieldType = referenceField ? app.SystemTypes.SystemStringType : app.SystemTypes.SystemInt64Type;
        var closed = holder.MakeGenericInstanceType([fieldType]);
        TypeAnalysisContext receiver = valueOwner ? new ByRefTypeAnalysisContext(closed) : closed;
        var callers = app.InjectAssembly("GenericStorageCalls", new Version(1, 0, 0, 0));
        var calls = callers.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        var readBytes = Convert.FromHexString(valueOwner ? "488b01c3" : "488b4110c3");
        var writeBytes = Convert.FromHexString(valueOwner ? "488911488b01c3" : "48895110488b4110c3");
        var addressBytes = Convert.FromHexString(valueOwner ? "488d01c3" : "488d4110c3");
        var read = new NativeMethod(calls, "Read", fieldType, [receiver], readBytes);
        var write = new NativeMethod(calls, "Write", fieldType, [receiver, fieldType], writeBytes);
        var address = new NativeMethod(calls, "Address", new ByRefTypeAnalysisContext(fieldType), [receiver], addressBytes);
        var otherType = referenceField ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemStringType;
        var otherOwner = holder.MakeGenericInstanceType([otherType]);
        var otherRead = new NativeMethod(calls, "OtherRead", otherType, [valueOwner ? new ByRefTypeAnalysisContext(otherOwner) : otherOwner], readBytes);
        calls.Methods.Add(read); calls.Methods.Add(write); calls.Methods.Add(address); calls.Methods.Add(otherRead);
        var directory = Path.Combine(Path.GetTempPath(), "GenericStorage" + Guid.NewGuid().ToString("N"));
        try
        {
            new Output().DoOutput(app, directory);
            foreach (var method in new[] { read, write, address, otherRead })
                Assert.That(method.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo("Recovered"));
            var originalOwners = File.ReadAllBytes(Path.Combine(directory, "GenericStorageOwners.dll"));
            var originalCalls = File.ReadAllBytes(Path.Combine(directory, "GenericStorageCalls.dll"));
            var rebuiltOwners = PrivateFieldStorageTests.Recompile(directory, "GenericStorageOwners", []);
            File.WriteAllBytes(Path.Combine(directory, "GenericStorageOwners.dll"), rebuiltOwners);
            var rebuiltCalls = PrivateFieldStorageTests.Recompile(directory, "GenericStorageCalls", [rebuiltOwners]);
            using var readCpu = new X86PointerMemoryTests.NativeProgram(readBytes);
            using var writeCpu = new X86PointerMemoryTests.NativeProgram(writeBytes);
            using var addressCpu = new X86PointerMemoryTests.NativeProgram(addressBytes);
            var nativeRead = Marshal.GetDelegateForFunctionPointer<NativeAccess>(readCpu.Address);
            var nativeWrite = Marshal.GetDelegateForFunctionPointer<NativeAccess>(writeCpu.Address);
            var nativeAddress = Marshal.GetDelegateForFunctionPointer<NativeAccess>(addressCpu.Address);
            var memory = Marshal.AllocHGlobal(40); var pointer = IntPtr.Add(memory, 8);
            try
            {
                foreach (var pair in new[] { (originalOwners, originalCalls), (rebuiltOwners, rebuiltCalls) })
                {
                    var loader = new AssemblyLoadContext("GenericStorage" + Guid.NewGuid().ToString("N"), true);
                    try
                    {
                        PrivateFieldStorageTests.LoadReferenceHelpers(loader, directory);
                        var ownerAssembly = loader.LoadFromStream(new MemoryStream(pair.Item1));
                        loader.Resolving += (_, name) => name.Name == ownerAssembly.GetName().Name ? ownerAssembly : null;
                        var callAssembly = loader.LoadFromStream(new MemoryStream(pair.Item2));
                        var holderType = ownerAssembly.GetType("Tests.Holder`1")!.MakeGenericType(referenceField ? typeof(string) : typeof(long));
                        var storage = holderType.GetField("Storage", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!;
                        Assert.That(storage.IsPrivate, Is.EqualTo(privateField));
                        var callType = callAssembly.GetType("Tests.Calls")!;
                        var otherHolder = ownerAssembly.GetType("Tests.Holder`1")!.MakeGenericType(referenceField ? typeof(long) : typeof(string));
                        var otherInstance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(otherHolder);
                        object otherValue = referenceField ? 0x123456789abcdefL : new string('b', 31);
                        otherHolder.GetField("Storage", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.SetValue(otherInstance, otherValue);
                        var otherResult = callType.GetMethod("OtherRead")!.Invoke(null, [otherInstance]);
                        Assert.That(otherResult, referenceField ? Is.EqualTo(otherValue) : Is.SameAs(otherValue));
                        object?[] values = referenceField ? [null, new string('a', 3), new string('a', 3), "", new string('x', 257)]
                            : [0L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL];
                        var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holderType);
                        for (var index = 0; index < values.Length; index++)
                        {
                            var current = values[index]; var replacement = values[(index + 1) % values.Length];
                            var bits = referenceField ? current == null ? 0L : (index + 1) * 4096L : (long)current!;
                            var replacementBits = referenceField ? replacement == null ? 0L : ((index + 1) % values.Length + 1) * 4096L : (long)replacement!;
                            Marshal.WriteInt64(memory, 0, 0x123456789abcdefL);
                            Marshal.WriteInt64(pointer, offset + 8, 0x76543210L);
                            Marshal.WriteInt64(pointer, offset, bits); storage.SetValue(instance, current);
                            Assert.That(nativeRead(pointer, 0), Is.EqualTo(bits));
                            var observed = callType.GetMethod("Read")!.Invoke(null, [instance]);
                            Assert.That(observed, referenceField ? Is.SameAs(current) : Is.EqualTo(current));
                            Assert.That(nativeAddress(pointer, 0), Is.EqualTo(IntPtr.Add(pointer, offset).ToInt64()));
                            Assert.That(nativeWrite(pointer, replacementBits), Is.EqualTo(replacementBits));
                            object?[] arguments = [instance, replacement];
                            observed = callType.GetMethod("Write")!.Invoke(null, arguments);
                            instance = arguments[0]!;
                            Assert.That(observed, referenceField ? Is.SameAs(replacement) : Is.EqualTo(replacement));
                            Assert.That(storage.GetValue(instance), referenceField ? Is.SameAs(replacement) : Is.EqualTo(replacement));
                            arguments = [instance, current];
                            callType.GetMethod("SetThroughAddress")!.Invoke(null, arguments); instance = arguments[0]!;
                            Assert.That(storage.GetValue(instance), referenceField ? Is.SameAs(current) : Is.EqualTo(current));
                            GC.Collect(); GC.WaitForPendingFinalizers();
                            Assert.That(storage.GetValue(instance), referenceField ? Is.SameAs(current) : Is.EqualTo(current));
                            Assert.That(Marshal.ReadInt64(pointer, offset), Is.EqualTo(replacementBits));
                            Assert.That(Marshal.ReadInt64(memory, 0), Is.EqualTo(0x123456789abcdefL));
                            Assert.That(Marshal.ReadInt64(pointer, offset + 8), Is.EqualTo(0x76543210L));
                        }
                        if (!valueOwner)
                        {
                            foreach (var name in new[] { "Read", "Write", "SetThroughAddress" })
                            {
                                var error = Assert.Throws<TargetInvocationException>(() => callType.GetMethod(name)!.Invoke(null,
                                    name == "Read" ? [null] : [null, values[1]]));
                                Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                            }
                        }
                    }
                    finally { loader.Unload(); }
                }
            }
            finally { Marshal.FreeHGlobal(memory); }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    private sealed class NativeMethod : InjectedMethodAnalysisContext
    {
        public NativeMethod(TypeAnalysisContext owner, string name, TypeAnalysisContext result, TypeAnalysisContext[] parameters, byte[] bytes)
            : base(owner, name, result, MethodAttributes.Public | MethodAttributes.Static, parameters) => RawBytes = new BinarySlice(bytes);
        public override ulong UnderlyingPointer => 0x1000;
    }

    private sealed class Output : AsmResolverDllOutputFormatIlRecovery
    {
        protected override List<AssemblyDefinition> PrepareAssemblies(ApplicationAnalysisContext app)
        {
            var assemblies = base.PrepareAssemblies(app).Where(assembly => assembly.Name == "GenericStorageOwners" || assembly.Name == "GenericStorageCalls"
                || assembly.Name == "System.Cpp2IL.FrameworkMethods" || assembly.Name == "Cpp2IL.NativeReferences").ToList();
            var calls = assemblies.Single(assembly => assembly.Name == "GenericStorageCalls").ManifestModule!.GetAllTypes().Single(type => type.Name == "Calls");
            var address = calls.Methods.Single(method => method.Name == "Address");
            var setter = new MethodDefinition("SetThroughAddress", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(calls.DeclaringModule!.CorLibTypeFactory.Void, [address.Signature!.ParameterTypes[0],
                    ((ByReferenceTypeSignature)address.Signature.ReturnType).BaseType]));
            calls.Methods.Add(setter); setter.CilMethodBody = new CilMethodBody();
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); setter.CilMethodBody.Instructions.Add(CilOpCodes.Call, address);
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Stobj, ((ByReferenceTypeSignature)address.Signature.ReturnType).BaseType.ToTypeDefOrRef());
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            return assemblies;
        }

        protected override void FillMethodBody(MethodDefinition method, MethodAnalysisContext context)
        {
            var count = context.AppContext.AllTypes.Sum(type => type.GetExtraData<TypeDefinition>("AsmResolverType")?.Methods.Count ?? 0);
            base.FillMethodBody(method, context);
            Assert.That(context.AppContext.AllTypes.Sum(type => type.GetExtraData<TypeDefinition>("AsmResolverType")?.Methods.Count ?? 0), Is.EqualTo(count));
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeAccess(IntPtr owner, long bits);
}
