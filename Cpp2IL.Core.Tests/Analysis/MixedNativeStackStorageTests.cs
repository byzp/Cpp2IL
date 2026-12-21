using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class MixedNativeStackStorageTests
{
    [TestCase(0, "complete")] [TestCase(1, "complete")] [TestCase(2, "complete")]
    [TestCase(0, "unwritten scalar")] [TestCase(0, "unwritten value")]
    public void ScalarAndTypedArgumentStorageKeepIndependentInitialization(int component, string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var fields = value.Fields.Where(field => !field.IsStatic).ToArray();
        Assert.That(fields.Select(field => field.Offset), Is.EqualTo(new[] { 0, 4, 8 }));
        var assembly = new AssemblyDefinition("MixedStack" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("MixedStack.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var data = new TypeDefinition("Tests", "Data", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(data);
        value.PutExtraData("AsmResolverType", data);
        foreach (var field in fields)
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            data.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var observe = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [value]);
        var observer = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt32, [data.ToTypeSignature()])); owner.Methods.Add(observer);
        observe.PutExtraData("AsmResolverMethod", observer);
        var read = Convert.FromHexString(component == 0 ? "8b01c3" : component == 1 ? "8b4104c3" : "8b4108c3");
        Lift(observe, read, 128); IlGenerator.GenerateIl(observe, observer);
        app.MethodsByAddress[128] = [observe];
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt64Type]);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int64])); owner.Methods.Add(method);
        var prefix = "534883ec604889cb" + (kind == "unwritten scalar" ? "" : "4889542420") + "894c2424"
            + "894c244089542444" + (kind == "unwritten value" ? "" : "4889d048c1e82089442448") + "488d4c2440";
        var head = Convert.FromHexString(prefix);
        var call = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5)).ToArray();
        var program = call.Concat(Convert.FromHexString("488b5424204831d04883c4605bc3")).ToArray();
        try
        {
            if (kind != "complete")
            {
                Assert.That(() => { Lift(caller, program, 0); IlGenerator.GenerateIl(caller, method); },
                    Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized"));
                return;
            }
            Lift(caller, program, 0);
            Assert.That(caller.GetExtraData<Dictionary<string, int>>("NativeScalarStackStorageSizes"), Is.Not.Null.And.Not.Empty);
            Assert.That(caller.GetExtraData<Dictionary<string, TypeAnalysisContext>>("NativeStackReturnBufferTypes"), Is.Not.Null.And.Not.Empty);
            IlGenerator.GenerateIl(caller, method);
        }
        finally { app.MethodsByAddress.Remove(128); }
        foreach (var context in new[] { observe, caller })
        {
            Assert.That(context.AnalysisWarnings, Is.Empty);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var source = NativeScalarStackStorageTests.Recompile(binary);
        var machine = program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Length)).Concat(read).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(machine);
        var native = Marshal.GetDelegateForFunctionPointer<Run>(cpu.Address);
        int[] seeds = [0, 1, -1, int.MinValue, int.MaxValue, 0x7fa00001, unchecked((int)0xffa00001), 0x12345678];
        long[] patterns = [0, 1, -1, long.MinValue, long.MaxValue, 0x123456789abcdef, 0x7fa0000180000000, unchecked((long)0xffa0000100000001UL)];
        foreach (var image in new[] { binary, source })
        {
            var run = Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var seed in seeds) foreach (var pattern in patterns)
            {
                var input = component == 0 ? (uint)seed : component == 1 ? (uint)pattern : (uint)((ulong)pattern >> 32);
                var expected = input ^ ((ulong)(uint)pattern | ((ulong)(uint)seed << 32));
                Assert.That(native(seed, pattern), Is.EqualTo(expected));
                Assert.That(run.Invoke(null, [seed, pattern]), Is.EqualTo(expected));
            }
        }
    }

    private static void Lift(MethodAnalysisContext context, byte[] bytes, ulong address)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Iced.Intel.Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) body.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, body));
        context.ParameterOperands = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context);
        DeadCodeEliminator.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        CallArgumentTrimmer.Run(context);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Run(int seed, long pattern);
}
