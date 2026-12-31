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
using N = Iced.Intel;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeWideValueProjectionTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext record = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        record = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.LowLevel.PlayerLoopSystem")!;
    }

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(true, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, true, true)]
    public void AShiftedWideLoadReturnsOnlyItsOriginalSelectedField(bool reference, bool spill, bool mutateSource)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 Linux or Windows.");
        var program = spill ? "4883ec380f10010f11442420488b4424284883c438c3" : "0f1001660f73d80866480f7ec0c3";
        if (mutateSource) program = program.Replace("0f1001", "0f100148c7410800000000");
        var image = Compile(program, reference);
        var images = new[] { image, NativeScalarStackStorageTests.Recompile(image) };
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<Read>(cpu.Address);
        var memory = Marshal.AllocHGlobal(40);
        try
        {
            foreach (var binary in images)
            {
                var loaded = R.Assembly.Load(binary);
                var type = loaded.GetType("Tests.Record")!;
                var method = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var fields = type.GetFields().OrderBy(field => field.MetadataToken).ToArray();
                foreach (var bits in new ulong[] { 0, 1, ulong.MaxValue, 0x8000000000000000, 0x7ff000007f800000, 0x123456789abcdef })
                {
                    var input = Activator.CreateInstance(type)!;
                    var expected = bits == 0 ? null : new object();
                    for (var index = 0; index < fields.Length; index++)
                    {
                        var value = unchecked((long)(bits + (ulong)index * 37));
                        Marshal.WriteInt64(memory, index * 8, index == 1 ? unchecked((long)bits) : value);
                        fields[index].SetValue(input, reference && index < 3 ? index == 1 ? expected : new object() : index == 1 ? unchecked((long)bits) : value);
                    }
                    Assert.That(native(memory, 0), Is.EqualTo(bits));
                    object[] arguments = [input, 0L];
                    var observed = method.Invoke(null, arguments);
                    if (reference)
                    {
                        GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
                        Assert.That(observed, Is.SameAs(expected));
                        Assert.That(fields[1].GetValue(arguments[0]), Is.SameAs(mutateSource ? null : expected));
                    }
                    else
                    {
                        Assert.That(unchecked((ulong)(long)observed!), Is.EqualTo(bits));
                        Assert.That(unchecked((ulong)(long)fields[1].GetValue(arguments[0])!), Is.EqualTo(mutateSource ? 0UL : bits));
                    }
                    Assert.That(Marshal.ReadInt64(memory, 16), Is.EqualTo(unchecked((long)(bits + 74))));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("offset", false)]
    [TestCase("offset", true)]
    [TestCase("field order", false)]
    [TestCase("field order", true)]
    [TestCase("field type", false)]
    [TestCase("field type", true)]
    [TestCase("field scope", false)]
    [TestCase("field scope", true)]
    [TestCase("layout", false)]
    [TestCase("layout", true)]
    [TestCase("packing", false)]
    [TestCase("packing", true)]
    [TestCase("size", false)]
    [TestCase("size", true)]
    [TestCase("partial reference", false)]
    [TestCase("partial reference", true)]
    public void AProjectionCannotHideUnprovenReferenceStorage(string mismatch, bool spill)
    {
        var program = spill ? "4883ec380f10010f11442420488b4424284883c438c3" : "0f1001660f73d80866480f7ec0c3";
        if (mismatch == "partial reference") program = program.Replace("488b442428", "8b442428").Replace("66480f7ec0", "660f7ec0");
        Assert.That(() => Compile(program, true, mismatch), Throws.TypeOf<DecompilerException>());
    }

    private byte[] Compile(string program, bool reference, string? invalid = null)
    {
        var fields = record.Fields.Where(field => !field.IsStatic).ToArray();
        var types = fields.Select(field => field.OverrideFieldType).ToArray();
        var offsets = fields.Select(field => field.OverrideOffset).ToArray();
        try
        {
            for (var index = 0; index < fields.Length; index++) fields[index].FieldType = reference && index < 3
                ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemInt64Type;
            if (invalid == "offset") fields[1].Offset = 4;
            var assembly = new AssemblyDefinition("WideProjection" + Guid.NewGuid().ToString("N"), new Version(1,0,0,0));
            var module = new ModuleDefinition("WideProjection.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4,0,0,0))); assembly.Modules.Add(module);
            var model = new TypeDefinition("Tests", "Record", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model);
            record.PutExtraData("AsmResolverType", model);
            foreach (var field in fields)
            {
                var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
                model.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
            }
            if (invalid == "field order") { var first = model.Fields[0]; model.Fields.Remove(first); model.Fields.Add(first); }
            if (invalid == "field type") model.Fields[1].Signature!.FieldType = module.CorLibTypeFactory.Int64;
            if (invalid == "field scope") model.Fields[1].Signature!.FieldType = new TypeReference(
                new AsmResolver.DotNet.AssemblyReference("OtherCoreLibrary", new Version(1, 0, 0, 0)), "System", "Object").ToTypeSignature(false);
            if (invalid == "layout") model.Attributes &= ~A.TypeAttributes.LayoutMask;
            if (invalid == "packing") model.ClassLayout = new ClassLayout(1,0);
            if (invalid == "size") model.ClassLayout = new ClassLayout(0,32);
            var result = reference && invalid != "partial reference" ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemInt64Type;
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", result,
                R.MethodAttributes.Public | R.MethodAttributes.Static, [new ByRefTypeAnalysisContext(record), app.SystemTypes.SystemInt64Type]);
            var bytes = Convert.FromHexString(program); var decoder = N.Decoder.Create(64,new N.ByteArrayCodeReader(bytes));
            var native = new List<N.Instruction>(); while(decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
            context.RawBytes = new BinarySlice(bytes);
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context,native));
            context.ParameterOperands = [new Register(null,"rcx"), new Register(null,"rdx")];
            StackAnalyzer.Analyze(context); context.ControlFlowGraph.RemoveUnreachableBlocks(); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
            SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
            var owner = new TypeDefinition("Tests","Calls",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
            var method = new MethodDefinition("Run",A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(result.ToTypeSignature(), [model.ToTypeSignature().MakeByReferenceType(),module.CorLibTypeFactory.Int64])); owner.Methods.Add(method);
            IlGenerator.GenerateIl(context,method);
            if (context.AnalysisWarnings.Count != 0 || context.GetExtraData<string[]>("IlGenerationIssues") is { Length: >0 })
                throw new DecompilerException("Projection retains incomplete native behavior: "
                    + string.Join("; ", context.AnalysisWarnings.Concat(context.GetExtraData<string[]>("IlGenerationIssues") ?? [])));
            return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        }
        finally
        {
            for(var index=0;index<fields.Length;index++) { fields[index].OverrideFieldType=types[index]; fields[index].OverrideOffset=offsets[index]; }
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Read(IntPtr value, long unused);
}
