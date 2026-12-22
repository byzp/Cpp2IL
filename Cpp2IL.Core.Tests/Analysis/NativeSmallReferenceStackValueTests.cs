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
using Cpp2IL.Core.Utils;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeSmallReferenceStackValueTests
{
    [TestCase("initialized")]
    [TestCase("missing zero")]
    [TestCase("constructor initializes")]
    [TestCase("constructor after buffer")]
    [TestCase("partial zero")]
    [TestCase("interior receiver")]
    [TestCase("extra reference use")]
    [TestCase("escaped address")]
    [TestCase("conditional constructor")]
    [TestCase("wrong read width")]
    [TestCase("throwing constructor")]
    public void ReusedParameterHomeRetainsConstructorWritesAndEarlierReferenceReads(string scenario)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Runtime.CompilerServices.TaskAwaiter")!;
        var original = value.Fields.Single(field => !field.IsStatic);
        Assert.That(original.Offset, Is.Zero);
        Assert.That(TypeSizes.UnboxedSize(value, 8), Is.EqualTo(8));
        original.OverrideFieldType = app.SystemTypes.SystemObjectType;
        var assembly = new AssemblyDefinition("ReferenceHome" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReferenceHome.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(model);
        value.PutExtraData("AsmResolverType", model);
        var field = new FieldDefinition(original.Name, (A.FieldAttributes)original.Attributes, module.CorLibTypeFactory.Object);
        model.Fields.Add(field);
        original.PutExtraData("AsmResolverField", field);
        var ctor = new InjectedMethodAnalysisContext(value, ".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public,
            [app.SystemTypes.SystemObjectType]);
        var ctorDefinition = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Object]));
        model.Methods.Add(ctorDefinition);
        ctor.PutExtraData("AsmResolverMethod", ctorDefinition);
        ctorDefinition.CilMethodBody = new CilMethodBody();
        var ci = ctorDefinition.CilMethodBody.Instructions;
        ci.Add(CilOpCodes.Ldarg_0); ci.Add(CilOpCodes.Ldarg_1); ci.Add(CilOpCodes.Stfld, field);
        ci.Add(CilOpCodes.Call, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "GC")
            .CreateMemberReference("Collect", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)));
        if (scenario == "throwing constructor")
        {
            ci.Add(CilOpCodes.Newobj, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
            ci.Add(CilOpCodes.Throw);
        }
        else ci.Add(CilOpCodes.Ret);
        app.MethodsByAddress[128] = [ctor];
        var observer = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Observer",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var seen = new InjectedFieldAnalysisContext("Seen", app.SystemTypes.SystemObjectType, FieldAttributes.Public, observer, 16);
        observer.Fields.Add(seen);
        var emittedObserver = new TypeDefinition("Tests", "Observer", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(emittedObserver); observer.PutExtraData("AsmResolverType", emittedObserver);
        var emittedSeen = new FieldDefinition("Seen", A.FieldAttributes.Public, module.CorLibTypeFactory.Object);
        emittedObserver.Fields.Add(emittedSeen); seen.PutExtraData("AsmResolverField", emittedSeen);
        var pointer = new InjectedFieldAnalysisContext("Pointer", app.AssembliesByName["mscorlib"].GetTypeByFullName("System.IntPtr")!,
            FieldAttributes.Public, observer, 24);
        observer.Fields.Add(pointer);
        var emittedPointer = new FieldDefinition("Pointer", A.FieldAttributes.Public, module.CorLibTypeFactory.IntPtr);
        emittedObserver.Fields.Add(emittedPointer); pointer.PutExtraData("AsmResolverField", emittedPointer);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        // Save the input before its incoming RCX register becomes the receiver.
        if (scenario is "constructor initializes" or "constructor after buffer") ctor.RawBytes = new BinarySlice(Convert.FromHexString("488911c3"));
        var initialization = scenario is "missing zero" or "constructor initializes" or "constructor after buffer" ? "" : scenario == "partial zero" ? "c744246000000000" : "48c744246000000000";
        var nativeReceiver = scenario == "interior receiver" ? "488d4c2464" : "488d4c2460";
        var escaped = scenario == "escaped address" ? "488d44246048894218" : "";
        var branch = scenario == "conditional constructor" ? "4585c97405" : "";
        var head = Convert.FromHexString("534883ec304889cb488b44246048894210" + escaped + initialization + "4889da" + nativeReceiver + branch);
        var tail = (scenario == "wrong read width" ? "8b442460" : "488b442460")
            + (scenario == "extra reference use" ? "488910" : "") + "4883c4305bc3";
        byte[]? bufferBody = null;
        if (scenario == "constructor after buffer")
        {
            var bufferType = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
            var bufferModel = new TypeDefinition("Tests", "BufferValue", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(bufferModel);
            bufferType.PutExtraData("AsmResolverType", bufferModel);
            foreach (var originalField in bufferType.Fields.Where(field => !field.IsStatic))
            {
                var definition = new FieldDefinition(originalField.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
                bufferModel.Fields.Add(definition); originalField.PutExtraData("AsmResolverField", definition);
            }
            var buffer = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Buffer", bufferType,
                MethodAttributes.Public | MethodAttributes.Static, []);
            bufferBody = Convert.FromHexString("c70100000000c7410400000000c74108000000004889c8c3");
            var declared = new MethodDefinition("Buffer", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(bufferModel.ToTypeSignature()));
            owner.Methods.Add(declared); buffer.PutExtraData("AsmResolverMethod", declared);
            Lift(buffer, bufferBody); IlGenerator.GenerateIl(buffer, declared);
            app.MethodsByAddress[256] = [buffer];
            var prefix = Convert.FromHexString("53574883ec584889cb4889d7488d4c2420");
            head = prefix.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - prefix.Length - 5))
                .Concat(Convert.FromHexString("4889fa488b842490000000488942104889da488d8c2490000000")).ToArray();
            tail = "488b8424900000004883c4585f5bc3";
        }
        var program = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5))
            .Concat(Convert.FromHexString(tail)).ToArray();
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", value,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType, observer,
                app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemObjectType]);
        try
        {
            if (scenario is not ("initialized" or "constructor initializes" or "constructor after buffer" or "throwing constructor"))
            {
                var error = Assert.Throws<DecompilerException>(() => Generate());
                Assert.That(error!.Message, Does.Contain("native").IgnoreCase);
                return;
            }
            Generate();
            Assert.That(context.AnalysisWarnings, Is.Empty);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var copies = new[] { image, NativeScalarStackStorageTests.Recompile(image) };
            // Supply a real fifth native argument in an allocated caller frame.
            var wrapper = Convert.FromHexString("4883ec384c89442420e8050000004883c438c3");
            var nativeImage = wrapper.Concat(program).Concat(Enumerable.Repeat((byte)0xcc, 128 - program.Length))
                .Concat(Convert.FromHexString("488911c3"));
            if (bufferBody != null) nativeImage = nativeImage.Concat(Enumerable.Repeat((byte)0xcc, 256 - 132)).Concat(bufferBody);
            using var cpu = new X86PointerMemoryTests.NativeProgram(nativeImage.ToArray());
            var execute = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
            object?[] values = [null, new object(), new object[3], new string('x', 7)];
            foreach (var binary in copies)
            {
                var loaded = Assembly.Load(binary); var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var observerType = loaded.GetType("Tests.Observer")!;
                var resultField = loaded.GetType("Tests.Value")!.GetField(original.Name, BindingFlags.Instance | BindingFlags.NonPublic)!;
                foreach (var input in values) foreach (var incoming in values)
                {
                    var handles = new List<GCHandle>();
                    IntPtr Token(object? item)
                    {
                        if (item == null) return IntPtr.Zero;
                        var handle = GCHandle.Alloc(item); handles.Add(handle); return GCHandle.ToIntPtr(handle);
                    }
                    var output = Marshal.AllocHGlobal(40);
                    try
                    {
                        for (var index = 0; index < 40; index++) Marshal.WriteByte(output, index, 0x5a);
                        var inputToken = Token(input); var incomingToken = Token(incoming);
                        Assert.That(execute(inputToken, output, incomingToken), Is.EqualTo(inputToken));
                        Assert.That(Marshal.ReadIntPtr(output, 16), Is.EqualTo(incomingToken));
                        for (var index = 0; index < 40; index++) if (index < 16 || index >= 24)
                            Assert.That(Marshal.ReadByte(output, index), Is.EqualTo(0x5a));
                        var receiver = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(observerType);
                        var collections = GC.CollectionCount(GC.MaxGeneration);
                        if (scenario == "throwing constructor")
                        {
                            var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [input, receiver, 0L, 0L, incoming]));
                            Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>());
                            Assert.That(observerType.GetField("Seen")!.GetValue(receiver), Is.SameAs(incoming));
                            Assert.That(GC.CollectionCount(GC.MaxGeneration), Is.GreaterThan(collections));
                            continue;
                        }
                        var result = run.Invoke(null, [input, receiver, 0L, 0L, incoming]);
                        Assert.That(GC.CollectionCount(GC.MaxGeneration), Is.GreaterThan(collections));
                        Assert.That(resultField.GetValue(result), Is.SameAs(input));
                        Assert.That(observerType.GetField("Seen")!.GetValue(receiver), Is.SameAs(incoming));
                    }
                    finally { Marshal.FreeHGlobal(output); foreach (var handle in handles) handle.Free(); }
                }
            }
        }
        finally { app.MethodsByAddress.Remove(128); app.MethodsByAddress.Remove(256); original.OverrideFieldType = null; }

        void Generate()
        {
            Lift(context, program);
            var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(model.ToTypeSignature(), [module.CorLibTypeFactory.Object, emittedObserver.ToTypeSignature(),
                    module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Object]));
            owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        }
    }

    private static void Lift(MethodAnalysisContext context, byte[] program)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
        context.RawBytes = new BinarySlice(program);
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context);
        DeadCodeEliminator.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate IntPtr NativeRun(IntPtr input, IntPtr observer, IntPtr incoming);
}
