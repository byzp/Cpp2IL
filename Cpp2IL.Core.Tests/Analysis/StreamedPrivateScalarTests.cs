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
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class StreamedPrivateScalarTests
{
    [Test]
    public void PrivateEnumStorageCanExposeOnlyItsScalarBitsWithoutWideningTheEnum()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("PrivateEnumScalar" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var hidden = assembly.InjectType("Tests", "Hidden", app.SystemTypes.EnumType, TypeAttributes.NotPublic | TypeAttributes.Sealed);
        hidden.EnumUnderlyingType = app.SystemTypes.SystemUInt32Type;
        hidden.InjectFieldContext("value__", app.SystemTypes.SystemUInt32Type, FieldAttributes.Public | FieldAttributes.SpecialName | FieldAttributes.RTSpecialName);
        var owner = assembly.InjectType("Tests", "Value", app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var field = owner.InjectFieldContext("Bits", hidden, FieldAttributes.Private); field.Offset = 0;
        var sentinel = owner.InjectFieldContext("Sentinel", app.SystemTypes.SystemUInt32Type, FieldAttributes.Public); sentinel.Offset = 4;
        owner.InjectMethodContext("Read", app.SystemTypes.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(owner));
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        Assert.That(NativePropertyFieldReads.HasPublicStorageType(hidden), Is.False);
        NativePropertyFieldReads.PrepareStorageHelpers(app);
        Assert.That(NativePropertyFieldReads.StorageHelper(field, false), Is.Null, "The private enum must not become a public signature.");
        var helper = NativePropertyFieldReads.ScalarHelper(field, app.SystemTypes.SystemUInt32Type, 4, false);
        Assert.That(helper, Is.Not.Null);
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2ILPrivateEnum" + Guid.NewGuid().ToString("N"));
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!], directory,
                releaseMethodBodies: true, fillOneMethod: method =>
                {
                    if (method.Name != "Read") return;
                    method.CilMethodBody = new CilMethodBody();
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Call, helper!);
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                });
            var image = File.ReadAllBytes(Path.Combine(directory, assembly.Name + ".dll"));
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(binary);
                var value = loaded.GetType("Tests.Value")!;
                var member = value.GetField("Bits", BindingFlags.Instance | BindingFlags.NonPublic)!;
                Assert.That(member.IsPrivate && !member.FieldType.IsPublic, Is.True);
                Assert.That(Enum.GetUnderlyingType(member.FieldType), Is.EqualTo(typeof(uint)));
                foreach (var bits in new uint[] { 0, 1, 0x80000000, 0x7fffffff, 0xffffffff, 0x12345678 })
                {
                    var instance = Activator.CreateInstance(value)!;
                    member.SetValue(instance, Enum.ToObject(member.FieldType, bits));
                    value.GetField("Sentinel")!.SetValue(instance, 0xa5a55a5au);
                    object[] arguments = [instance];
                    Assert.That(value.GetMethod("Read")!.Invoke(null, arguments), Is.EqualTo(bits));
                    Assert.That(Convert.ToUInt32(member.GetValue(arguments[0])), Is.EqualTo(bits));
                    Assert.That(value.GetField("Sentinel")!.GetValue(arguments[0]), Is.EqualTo(0xa5a55a5au));
                }
            }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PrivateScalarHelpersAreInTheCollectedMetadataAndPreserveNativeFieldBits(bool readonlyField)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var context = app.AssembliesByName["UnityEngine.PhysicsModule"].GetTypeByFullName("UnityEngine.RaycastHit")!;
        var field = context.Fields.Single(field => field.Name == "m_Distance");
        var assembly = new AssemblyDefinition("PrivateScalar" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PrivateScalar.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(owner); context.PutExtraData("AsmResolverType", owner);
        var emitted = new FieldDefinition("m_Distance", A.FieldAttributes.Private | (readonlyField ? A.FieldAttributes.InitOnly : 0), module.CorLibTypeFactory.Single);
        owner.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        owner.Fields.Add(new FieldDefinition("Sentinel", A.FieldAttributes.Public, module.CorLibTypeFactory.UInt32));
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(calls);
        var read = new MethodDefinition("Read", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Single, [owner.ToTypeSignature().MakeByReferenceType()]));
        calls.Methods.Add(read);
        var write = new MethodDefinition("Write", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [owner.ToTypeSignature().MakeByReferenceType(), module.CorLibTypeFactory.UInt32]));
        if (!readonlyField) calls.Methods.Add(write);
        NativePropertyFieldReads.PrepareStorageHelpers(app);
        var count = owner.Methods.Count;
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2ILPrivateScalar" + Guid.NewGuid().ToString("N"));
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], directory, releaseMethodBodies: true, fillOneMethod: method =>
            {
                if (method.DeclaringType != calls) return;
                var helper = NativePropertyFieldReads.ScalarHelper(field, app.SystemTypes.SystemSingleType, 4, method == write);
                Assert.That(helper, Is.Not.Null);
                Assert.That(owner.Methods.Count, Is.EqualTo(count), "Recovery must not append members after collecting the metadata table.");
                method.CilMethodBody = new CilMethodBody();
                method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                if (method == write) method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
                method.CilMethodBody.Instructions.Add(CilOpCodes.Call, helper!);
                method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            });
            var path = Path.Combine(directory, module.Name!);
            var restored = ModuleDefinition.FromFile(path);
            var instruction = restored.GetAllTypes().Single(type => type.Name == "Calls").Methods.Single(method => method.Name == "Read")
                .CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call);
            Assert.That(instruction.Operand, Is.AssignableTo<IMethodDescriptor>());
            var raw = File.ReadAllBytes(path);
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("8911C3"));
            var native = Marshal.GetDelegateForFunctionPointer<NativeWrite>(cpu.Address);
            var storage = Marshal.AllocHGlobal(8);
            try
            {
                foreach (var image in new[] { raw, NativeScalarStackStorageTests.Recompile(raw) })
                {
                    var loaded = System.Reflection.Assembly.Load(image);
                    var value = loaded.GetType("Tests.Value")!;
                    var member = value.GetField("m_Distance", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    Assert.That(member.IsPrivate && member.IsInitOnly == readonlyField, Is.True);
                    var methods = loaded.GetType("Tests.Calls")!;
                    foreach (var bits in new uint[] { 0, 1, 0x80000000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 0xffffffff })
                    {
                        Marshal.WriteInt32(storage, 4, unchecked((int)0xa5a55a5a)); native(storage, bits);
                        var instance = Activator.CreateInstance(value)!;
                        member.SetValue(instance, BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                        value.GetField("Sentinel")!.SetValue(instance, 0xa5a55a5au);
                        object?[] arguments = [instance];
                        var result = (float)methods.GetMethod("Read")!.Invoke(null, arguments)!;
                        Assert.That(BitConverter.SingleToInt32Bits(result), Is.EqualTo(Marshal.ReadInt32(storage)));
                        if (!readonlyField)
                        {
                            native(storage, ~bits);
                            arguments = [arguments[0], ~bits]; methods.GetMethod("Write")!.Invoke(null, arguments);
                            Assert.That(BitConverter.SingleToInt32Bits((float)member.GetValue(arguments[0])!), Is.EqualTo(Marshal.ReadInt32(storage)));
                        }
                        Assert.That(value.GetField("Sentinel")!.GetValue(arguments[0]), Is.EqualTo(0xa5a55a5au));
                        Assert.That(unchecked((uint)Marshal.ReadInt32(storage, 4)), Is.EqualTo(0xa5a55a5au));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(storage); }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeWrite(IntPtr pointer, uint bits);
}
