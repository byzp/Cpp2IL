using System;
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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReadOnlyValueConstantTests
{
    [Test]
    public void CompleteImmutableValueBitsSurviveNativeCilAndCSharpCopies()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var type = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector4")!;
        foreach (var bits in new[] {
            "00000000000000000000000000000000", "0000803F00000080010000000000807F",
            "0100807F4523C17F010080FF4523C1FF", "FFFFFFFF000000804433221188776655",
            "0000803F0000803F0000803F0000803F" })
        {
            var bytes = Convert.FromHexString(bits);
            var assembly = new AssemblyDefinition("ValueConstant" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("ValueConstant.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
            var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(value); type.PutExtraData("AsmResolverType", value);
            foreach (var field in type.Fields.Where(field => !field.IsStatic))
            {
                var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single); value.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
            }
            var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
            var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(value.ToTypeSignature())); owner.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
            NativeReadOnlyValueConstants.Emit(type, method, bytes); method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var rebuilt = NativeScalarStackStorageTests.Recompile(image);
            // One native 128-bit load followed by one 128-bit store, using the
            // same immutable embedded bytes and an output region with sentinels.
            var program = Convert.FromHexString("0F1005090000000F1101C39090909090").Concat(bytes).ToArray();
            using var cpu = new X86PointerMemoryTests.NativeProgram(program);
            var native = Marshal.GetDelegateForFunctionPointer<NativeCopy>(cpu.Address);
            var storage = Marshal.AllocHGlobal(40);
            try
            {
                for (var index = 0; index < 40; index++) Marshal.WriteByte(storage, index, 0xa5);
                native(storage + 8);
                for (var index = 0; index < 40; index++)
                    Assert.That(Marshal.ReadByte(storage, index), Is.EqualTo(index is >= 8 and < 24 ? bytes[index - 8] : (byte)0xa5));
                foreach (var binary in new[] { image, rebuilt })
                {
                    var loaded = Assembly.Load(binary); var result = loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [])!;
                    var fields = new[] { "x", "y", "z", "w" };
                    for (var index = 0; index < fields.Length; index++)
                        Assert.That(BitConverter.SingleToInt32Bits((float)result.GetType().GetField(fields[index])!.GetValue(result)!), Is.EqualTo(Marshal.ReadInt32(storage, 8 + index * 4)));
                }
            }
            finally { Marshal.FreeHGlobal(storage); }
        }
    }

    [Test]
    public void PrivateReadonlyAggregateReadCopiesTheOriginalValueAndCannotExposeAWritableAddress()
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var type = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector4")!;
        var assembly = new AssemblyDefinition("ReadonlyAggregate" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReadonlyAggregate.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(value); type.PutExtraData("AsmResolverType", value);
        foreach (var field in type.Fields.Where(field => !field.IsStatic))
        {
            var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single); value.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var storage = new InjectedFieldAnalysisContext("Identity", type, FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly, type, 0);
        var emitted = new FieldDefinition("Identity", A.FieldAttributes.Private | A.FieldAttributes.Static | A.FieldAttributes.InitOnly, value.ToTypeSignature()); value.Fields.Add(emitted); storage.PutExtraData("AsmResolverField", emitted);
        var bytes = Convert.FromHexString("0000803F00000080010000004523C17F");
        var initializer = new MethodDefinition(".cctor", A.MethodAttributes.Private | A.MethodAttributes.Static | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); value.Methods.Add(initializer); initializer.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        NativeReadOnlyValueConstants.Emit(type, initializer, bytes); initializer.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, emitted); initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        owner.PutExtraData("AsmResolverType", calls);
        var context = new InjectedMethodAnalysisContext(owner, "Run", type, MethodAttributes.Public | MethodAttributes.Static, []);
        var result = new LocalVariable("result", new Register(null, "xmm0"), type);
        var fieldReference = new FieldReference(NativeAggregateFieldAnalysisContext.Create(type, storage), new LocalVariable("unused", new Register(null, "rcx"), type), 0);
        context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, result, fieldReference), new Instruction(1, OpCode.Return, result)]);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(value.ToTypeSignature())); calls.Methods.Add(method);
        IlGenerator.GenerateIlDirect(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var addressType = new ByRefTypeAnalysisContext(type);
        var addressContext = new InjectedMethodAnalysisContext(owner, "Address", addressType, MethodAttributes.Public | MethodAttributes.Static, []);
        var address = new LocalVariable("address", new Register(null, "rax"), addressType);
        addressContext.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, address, new AddressOf(fieldReference)), new Instruction(1, OpCode.Return, address)]);
        var addressMethod = new MethodDefinition("Address", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(value.ToTypeSignature().MakeByReferenceType())); calls.Methods.Add(addressMethod);
        Assert.That(() => IlGenerator.GenerateIlDirect(addressContext, addressMethod), Throws.TypeOf<DecompilerException>().With.Message.Contains("inaccessible native aggregate storage"));
        calls.Methods.Remove(addressMethod);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Assembly.Load(binary); var resultValue = loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [])!;
            var original = loaded.GetType("Tests.Value")!.GetField("Identity", BindingFlags.Static | BindingFlags.NonPublic)!;
            Assert.That(original.IsPrivate && original.IsInitOnly, Is.True);
            var fields = new[] { "x", "y", "z", "w" };
            for (var index = 0; index < fields.Length; index++)
                Assert.That(BitConverter.SingleToInt32Bits((float)resultValue.GetType().GetField(fields[index])!.GetValue(resultValue)!), Is.EqualTo(BitConverter.ToInt32(bytes, index * 4)));
        }
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeCopy(IntPtr output);
}
