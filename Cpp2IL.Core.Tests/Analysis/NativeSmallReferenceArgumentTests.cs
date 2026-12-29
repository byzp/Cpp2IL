using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeSmallReferenceArgumentTests
{
    [TestCase(32, null)]
    [TestCase(72, null)]
    [TestCase(32, "missing zero")]
    [TestCase(32, "partial zero")]
    [TestCase(32, "escaped address")]
    [TestCase(32, "overlapping read")]
    [TestCase(32, "integer use")]
    public void AnAddressCapturedBeforeZeroingStillObservesConstructorWrites(int nativeOffset, string? refusal)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Runtime.CompilerServices.TaskAwaiter")!;
        var originalField = value.Fields.Single(field => !field.IsStatic);
        originalField.OverrideFieldType = app.SystemTypes.SystemObjectType;
        try
        {
            var assembly = new AssemblyDefinition("ReferenceArgument" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("ReferenceArgument.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
            assembly.Modules.Add(module);
            var model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
            var field = new FieldDefinition(originalField.Name, (A.FieldAttributes)originalField.Attributes, module.CorLibTypeFactory.Object);
            model.Fields.Add(field); originalField.PutExtraData("AsmResolverField", field);
            var constructor = new InjectedMethodAnalysisContext(value, ".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public,
                [app.SystemTypes.SystemObjectType]);
            var ctorDefinition = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Object]));
            model.Methods.Add(ctorDefinition); constructor.PutExtraData("AsmResolverMethod", ctorDefinition);
            ctorDefinition.CilMethodBody = new CilMethodBody();
            var ctor = ctorDefinition.CilMethodBody.Instructions;
            ctor.Add(CilOpCodes.Ldarg_0); ctor.Add(CilOpCodes.Ldarg_1); ctor.Add(CilOpCodes.Stfld, field);
            ctor.Add(CilOpCodes.Call, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "GC")
                .CreateMemberReference("Collect", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)));
            ctor.Add(CilOpCodes.Ret);
            var consumer = new InjectedMethodAnalysisContext(value, "Consume", app.SystemTypes.SystemObjectType,
                MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemObjectType, value]);
            var consumed = new MethodDefinition("Consume", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Object, model.ToTypeSignature()]));
            model.Methods.Add(consumed); consumer.PutExtraData("AsmResolverMethod", consumed);
            consumed.CilMethodBody = new CilMethodBody();
            consumed.CilMethodBody.Instructions.Add(CilOpCodes.Ldarga, consumed.Parameters.GetBySignatureIndex(2));
            consumed.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, field); consumed.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            app.MethodsByAddress[128] = [constructor]; app.MethodsByAddress[256] = [consumer];
            var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(owner);
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
                MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType]);
            var initialization = refusal == "missing zero" ? "" : (refusal == "partial zero" ? "c74424" : "48c74424") + nativeOffset.ToString("X2") + "00000000";
            var escape = refusal == "escaped address" ? "488d4424" + nativeOffset.ToString("X2") + "4889442408" : "";
            var prefix = Convert.FromHexString("534883ec304889cb488d4c24" + nativeOffset.ToString("X2") + "4889da" + initialization + escape);
            var bytes = prefix.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - prefix.Length - 5))
                .Concat(Convert.FromHexString((refusal == "overlapping read" ? "8b5424" + (nativeOffset + 4).ToString("X2") : "")
                    + "4c8b4424" + nativeOffset.ToString("X2") + (refusal == "integer use" ? "4983c001" : "") + "31c931d2")).ToList();
            var second = bytes.Count; bytes.Add(0xe8); bytes.AddRange(BitConverter.GetBytes(256 - second - 5));
            bytes.AddRange(Convert.FromHexString("4883c4305bc3"));
            var program = bytes.ToArray();
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
            var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
            context.RawBytes = new BinarySlice(program);
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
            StackAnalyzer.Analyze(context);
            var types = context.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey);
            if (refusal != null)
            {
                Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction is
                    { OpCode: OpCode.Move, Operands: [Register { Name: "r8" }, Register { IsStorage: true } source] }
                    && types != null && types.TryGetValue(source.Name, out var sourceType) && sourceType == value), Is.False,
                    "Unproven memory or reference-bit uses must not become a managed value argument.");
                return;
            }
            Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.Operands.Any(operand => operand is Register { IsStorage: true })), Is.True);
            context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
            LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context);
            DeadCodeEliminator.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
            var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [module.CorLibTypeFactory.Object]));
            owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
            Assert.That(context.AnalysisWarnings, Is.Empty);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var rebuilt = NativeScalarStackStorageTests.Recompile(image);
            var nativeImage = program.Concat(Enumerable.Repeat((byte)0xcc, 128 - program.Length)).Concat(Convert.FromHexString("488911c3"))
                .Concat(Enumerable.Repeat((byte)0xcc, 256 - 132)).Concat(Convert.FromHexString("4c89c0c3")).ToArray();
            // The larger offset reuses the caller's home area, which its caller reserves.
            var wrapper = Convert.FromHexString("4883ec38e8050000004883c438c3");
            using var cpu = new X86PointerMemoryTests.NativeProgram(wrapper.Concat(nativeImage).ToArray());
            var runNative = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
            foreach (var binary in new[] { image, rebuilt })
            {
                var run = Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var input in new object?[] { null, new object(), new byte[4096], new string('x', 7) })
                {
                    var handle = input == null ? default : GCHandle.Alloc(input);
                    try
                    {
                        var token = input == null ? IntPtr.Zero : GCHandle.ToIntPtr(handle);
                        Assert.That(runNative(token), Is.EqualTo(token));
                        var collections = GC.CollectionCount(GC.MaxGeneration);
                        Assert.That(run.Invoke(null, [input]), Is.SameAs(input));
                        Assert.That(GC.CollectionCount(GC.MaxGeneration), Is.GreaterThan(collections));
                    }
                    finally { if (handle.IsAllocated) handle.Free(); }
                }
            }
        }
        finally { app.MethodsByAddress.Remove(128); app.MethodsByAddress.Remove(256); originalField.OverrideFieldType = null; }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate IntPtr NativeRun(IntPtr input);
}
