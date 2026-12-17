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
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class StructFieldReceiverTests
{
    [TestCase("local", "move")]
    [TestCase("local", "add")]
    [TestCase("local", "address")]
    [TestCase("value parameter", "move")]
    [TestCase("value parameter", "add")]
    [TestCase("value parameter", "address")]
    [TestCase("ref parameter", "move")]
    [TestCase("ref parameter", "add")]
    [TestCase("ref parameter", "address")]
    [TestCase("value this", "move")]
    [TestCase("value this", "add")]
    [TestCase("value this", "address")]
    [TestCase("reference", "move")]
    [TestCase("reference", "add")]
    [TestCase("reference", "address")]
    public void FieldWritesAndAliasesPreserveTheReceiverAndItsCopySemantics(string receiver, string operation)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            Assert.Ignore("Requires the x64 native-code harness");
        var fixture = Compile(receiver, operation);
        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([fixture.Assembly], [bytes])[0];
        using var cpu = new X86PointerMemoryTests.NativeProgram(operation == "move"
            ? new byte[] { 0x89, 0x11, 0x8b, 0x01, 0xc3 } : new byte[] { 0x01, 0x11, 0x8b, 0x01, 0xc3 });
        var native = Marshal.GetDelegateForFunctionPointer<NativeWrite>(cpu.Address);
        foreach (var binary in new[] { bytes, source })
        {
            var loaded = Reflection.Assembly.Load(binary);
            var holder = loaded.GetType("Tests.Holder")!;
            var field = holder.GetField("X")!;
            var run = loaded.GetType(receiver == "value this" ? "Tests.Holder" : "Tests.Calls")!.GetMethod("Run")!;
            foreach (var initial in new[] { 0, 13, -1, int.MinValue, int.MaxValue })
            foreach (var input in new[] { 7, 0, -1, int.MinValue, int.MaxValue })
            {
                var owner = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holder);
                field.SetValue(owner, initial);
                var nativeStorage = Marshal.AllocHGlobal(4);
                try
                {
                    Marshal.WriteInt32(nativeStorage, receiver == "local" ? 0 : initial);
                    var expected = native(nativeStorage, input);
                    var arguments = receiver is "local" or "value this" ? new object[] { input } : new object[] { owner, input };
                    Assert.That(run.Invoke(receiver == "value this" ? owner : null, arguments), Is.EqualTo(expected), receiver + "/" + operation);
                    var published = receiver == "ref parameter" ? arguments[0] : owner;
                    var preserved = receiver is "local" or "value parameter" ? initial : Marshal.ReadInt32(nativeStorage);
                    Assert.That(field.GetValue(published), Is.EqualTo(preserved), "writes must affect the original receiver only for ref, this and reference inputs");
                }
                finally { Marshal.FreeHGlobal(nativeStorage); }
            }
        }
    }

    [TestCase("move")]
    [TestCase("add")]
    [TestCase("address")]
    public void ReferenceOwnersKeepTheirOriginalNullFault(string operation)
    {
        var fixture = Compile("reference", operation);
        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([fixture.Assembly], [bytes])[0];
        foreach (var binary in new[] { bytes, source })
        {
            var run = Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            Assert.That(() => run.Invoke(null, [null, 7]), Throws.TypeOf<Reflection.TargetInvocationException>()
                .With.InnerException.TypeOf<NullReferenceException>());
        }
    }

    [Test]
    public void AnOriginalVector3LayoutKeepsEveryScalarNativeReturnBufferWrite()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            Assert.Ignore("Requires the x64 native-code harness");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        Assert.That(TypeSizes.UnboxedSize(vector, 8), Is.EqualTo(12));
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        Assert.That(fields.Select(field => field.Offset), Is.EqualTo(new[] { 0, 4, 8 }));
        var assembly = new AssemblyDefinition("VectorReturn" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("VectorReturn.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Vector3", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(type); vector.PutExtraData("AsmResolverType", type);
        foreach (var field in fields)
        {
            var definition = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            type.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var calls = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(type.ToTypeSignature()));
        calls.Methods.Add(method);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", vector, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, []);
        var program = Convert.FromHexString("c7010000803fc7410400000040c74108000040404889c8c3");
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(program));
        var nativeBody = new List<Native.Instruction>(); while (decoder.IP < (ulong)program.Length) nativeBody.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, nativeBody));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeReturn>(cpu.Address);
        var address = Marshal.AllocHGlobal(12);
        try
        {
            for (var offset = 0; offset < 12; offset += 4) Marshal.WriteInt32(address, offset, -1);
            Assert.That(native(address), Is.EqualTo(address));
            foreach (var image in new[] { binary, recompiled })
            {
                var result = Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, null)!;
                foreach (var field in fields)
                    Assert.That(BitConverter.SingleToInt32Bits((float)result.GetType().GetField(field.Name)!.GetValue(result)!),
                        Is.EqualTo(Marshal.ReadInt32(address, field.Offset)), field.Name);
            }
        }
        finally { Marshal.FreeHGlobal(address); }
    }

    private static (AssemblyDefinition Assembly, MethodAnalysisContext Context) Compile(string receiver, string operation)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = receiver == "reference";
        var holder = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Holder",
            reference ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemValueTypeType,
            Reflection.TypeAttributes.Public | Reflection.TypeAttributes.Sealed);
        var field = new InjectedFieldAnalysisContext("X", app.SystemTypes.SystemInt32Type, Reflection.FieldAttributes.Public, holder, 0);
        holder.Fields.Add(field);
        var assembly = new AssemblyDefinition("StructReceivers" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("StructReceivers.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var holderDefinition = new TypeDefinition("Tests", "Holder", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.Sealed
            | (reference ? 0 : IlAttributes.TypeAttributes.SequentialLayout), reference ? module.CorLibTypeFactory.Object.Type
                : new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(holderDefinition); holder.PutExtraData("AsmResolverType", holderDefinition);
        var fieldDefinition = new FieldDefinition("X", IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        holderDefinition.Fields.Add(fieldDefinition); field.PutExtraData("AsmResolverField", fieldDefinition);
        var calls = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Update", app.SystemTypes.SystemInt32Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type), app.SystemTypes.SystemInt32Type]);
        var update = new MethodDefinition("Update", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32.MakeByReferenceType(), module.CorLibTypeFactory.Int32]));
        calls.Methods.Add(update); target.PutExtraData("AsmResolverMethod", update); update.CilMethodBody = new CilMethodBody();
        var updateIl = update.CilMethodBody.Instructions;
        updateIl.Add(CilOpCodes.Ldarg_0); updateIl.Add(CilOpCodes.Dup); updateIl.Add(CilOpCodes.Ldind_I4); updateIl.Add(CilOpCodes.Ldarg_1);
        updateIl.Add(CilOpCodes.Add); updateIl.Add(CilOpCodes.Stind_I4); updateIl.Add(CilOpCodes.Ldarg_0); updateIl.Add(CilOpCodes.Ldind_I4); updateIl.Add(CilOpCodes.Ret);
        var instance = receiver == "value this";
        var localReceiver = receiver == "local";
        TypeAnalysisContext receiverType = receiver == "ref parameter" ? new ByRefTypeAnalysisContext(holder) : holder;
        var parameters = localReceiver || instance ? new[] { app.SystemTypes.SystemInt32Type } : new[] { receiverType, app.SystemTypes.SystemInt32Type };
        var context = new InjectedMethodAnalysisContext(instance ? holder : app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            Reflection.MethodAttributes.Public | (instance ? 0 : Reflection.MethodAttributes.Static), parameters);
        // Deliberately use a local name unrelated to the metadata argument name.
        // Signature positions must select the real parameter address.
        var owner = new LocalVariable("nativeOwner", new Register(null, "owner"), receiverType)
            { IsThis = instance, ParameterIndex = localReceiver || instance ? null : 0 };
        var input = new LocalVariable("nativeValue", new Register(null, "value"), app.SystemTypes.SystemInt32Type)
            { ParameterIndex = localReceiver || instance ? 0 : 1 };
        var result = new LocalVariable("callResult", new Register(null, "result"), app.SystemTypes.SystemInt32Type);
        var access = new FieldReference(field, owner, 0);
        var write = operation switch
        {
            "move" => new Instruction(0, OpCode.Move, access, input),
            "add" => new Instruction(0, OpCode.Add, access, access, input),
            _ => new Instruction(0, OpCode.Call, target, result, new AddressOf(access), input),
        };
        context.ControlFlowGraph = new ISILControlFlowGraph([write, new Instruction(1, OpCode.Return, access)]);
        context.Locals = [owner, input, result]; context.ParameterLocals = localReceiver ? [input] : [owner, input];
        var signatures = localReceiver || instance ? new[] { module.CorLibTypeFactory.Int32 }
            : new TypeSignature[] { receiver == "ref parameter" ? holderDefinition.ToTypeSignature().MakeByReferenceType() : holderDefinition.ToTypeSignature(), module.CorLibTypeFactory.Int32 };
        var definition = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | (instance ? 0 : IlAttributes.MethodAttributes.Static),
            instance ? MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32, signatures) : MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, signatures));
        (instance ? holderDefinition : calls).Methods.Add(definition); IlGenerator.GenerateIl(context, definition);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        return (assembly, context);
    }

    private delegate int NativeWrite(IntPtr storage, int value);
    private delegate IntPtr NativeReturn(IntPtr storage);
}
