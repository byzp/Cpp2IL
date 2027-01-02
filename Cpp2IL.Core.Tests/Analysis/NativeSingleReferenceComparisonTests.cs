using System;
using System.Collections.Generic;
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
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeSingleReferenceComparisonTests
{
    [TestCase("instance", false)]
    [TestCase("instance", true)]
    [TestCase("pair", false)]
    [TestCase("pair", true)]
    [TestCase("reference", true)]
    [TestCase("null", true)]
    [TestCase("test", true)]
    [TestCase("carry", true)]
    public void NativeReferenceCarriersKeepIdentityInNormalizedAndRecompiledValues(string kind, bool privateReadonly)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        using var fixture = new Fixture(privateReadonly);
        var program = Program(kind, 64);
        var (context, method) = fixture.Prepare(kind, program);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.ParameterLocals.Where(local => local.Type == fixture.Value), Is.Not.Empty);
        Assert.That(context.ParameterLocals.Where(local => local.Type == fixture.Value).All(local => !local.IsThis
            ? local.ParameterIndex != null : kind == "instance"), Is.True);
        Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Box
            || instruction.OpCode == CilOpCodes.Conv_I || instruction.OpCode == CilOpCodes.Conv_U), Is.False);
        Assert.That(method.CilMethodBody.Instructions.Count(instruction => instruction.OpCode == CilOpCodes.Ldfld),
            Is.EqualTo(kind is "instance" or "pair" ? 2 : 1));
        var images = fixture.Images();
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCompare>(cpu.Address);
        var shared = new object();
        object?[] references = [null, shared, new object(), new string('x', 7), new string('x', 7), new byte[4096]];
        foreach (var image in images)
        {
            var type = Assembly.Load(image).GetType("Tests.Value")!;
            var field = type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic).Single();
            Assert.That(field.IsPrivate, Is.EqualTo(privateReadonly));
            Assert.That(field.IsInitOnly, Is.EqualTo(privateReadonly));
            var run = type.GetMethod("Compare")!;
            Assert.That(run.GetParameters()[0].ParameterType, Is.EqualTo(type));
            foreach (var left in references) foreach (var right in references)
            {
                var leftHandle = left == null ? default : GCHandle.Alloc(left);
                var rightHandle = right == null || ReferenceEquals(left, right) ? default : GCHandle.Alloc(right);
                try
                {
                    var a = left == null ? IntPtr.Zero : GCHandle.ToIntPtr(leftHandle);
                    var b = right == null ? IntPtr.Zero : ReferenceEquals(left, right) ? a : GCHandle.ToIntPtr(rightHandle);
                    var expected = kind == "instance" ? native((IntPtr)(&a), b) : native(a, b);
                    Assert.That(expected != 0, Is.EqualTo(kind is "null" or "test" ? left == null
                        : kind == "carry" ? left != null : ReferenceEquals(left, right)));
                    var first = Activator.CreateInstance(type, [left])!;
                    var second = Activator.CreateInstance(type, [right])!;
                    var arguments = kind switch
                    {
                        "instance" => new[] { second },
                        "pair" => new[] { first, second },
                        "reference" => new[] { first, right },
                        _ => new[] { first },
                    };
                    GC.Collect();
                    Assert.That(run.Invoke(kind == "instance" ? first : null, arguments), Is.EqualTo(expected != 0));
                    Assert.That(field.GetValue(first), Is.SameAs(left));
                    Assert.That(field.GetValue(second), Is.SameAs(right));
                }
                finally
                {
                    if (leftHandle.IsAllocated) leftHandle.Free();
                    if (rightHandle.IsAllocated) rightHandle.Free();
                }
            }
        }
    }

    [TestCase(8, "width")]
    [TestCase(16, "width")]
    [TestCase(32, "width")]
    [TestCase(64, "extra field")]
    [TestCase(64, "offset")]
    [TestCase(64, "auto layout")]
    [TestCase(64, "explicit layout")]
    [TestCase(64, "emitted size")]
    [TestCase(64, "emitted field")]
    [TestCase(64, "emitted type")]
    [TestCase(64, "nonparameter")]
    [TestCase(64, "scalar operand")]
    public void UnprovenReferenceBitsRemainRejected(int width, string refusal)
    {
        using var fixture = new Fixture(true);
        var (context, method) = fixture.Prepare("reference", Program("reference", width));
        switch (refusal)
        {
            case "extra field":
                fixture.Value.Fields.Add(new InjectedFieldAnalysisContext("Other", fixture.App.SystemTypes.SystemObjectType, FieldAttributes.Public, fixture.Value, offset: 0));
                break;
            case "offset": fixture.Field.Offset = 4; break;
            case "auto layout": fixture.Value.Attributes = (fixture.Value.Attributes & ~TypeAttributes.LayoutMask) | TypeAttributes.AutoLayout; break;
            case "explicit layout": fixture.Value.Attributes = (fixture.Value.Attributes & ~TypeAttributes.LayoutMask) | TypeAttributes.ExplicitLayout; break;
            case "emitted size": fixture.Model.ClassLayout = new ClassLayout(0, 16); break;
            case "emitted field": fixture.Model.Fields.Add(new FieldDefinition("Other", A.FieldAttributes.Public, fixture.Module.CorLibTypeFactory.Object)); break;
            case "emitted type": fixture.EmittedField.Signature = new FieldSignature(fixture.Module.CorLibTypeFactory.Int64); break;
            case "nonparameter":
                context.ParameterLocals.Single(local => local.Type == fixture.Value).ParameterIndex = null;
                break;
            case "scalar operand":
                var comparison = context.ControlFlowGraph!.Instructions.Single(instruction => instruction.OpCode == OpCode.IntegerCompareFlag);
                comparison.SetOperand(2, new Immediate(7));
                break;
        }
        Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>());
    }

    private static byte[] Program(string kind, int width) => Convert.FromHexString(kind switch
    {
        // Original by-value instance comparison, including its alignment NOP.
        "instance" => "6690483b110f94c0c3",
        "null" => "4883f9000f94c0c3",
        "test" => "4885c90f94c0c3",
        "carry" => "31c04839c80f92c0c3",
        _ => (width switch { 8 => "38d1", 16 => "6639d1", 32 => "39d1", _ => "4839d1" }) + "0f94c0c3",
    });

    private sealed class Fixture : IDisposable
    {
        internal readonly ApplicationAnalysisContext App;
        internal readonly TypeAnalysisContext Value;
        internal readonly FieldAnalysisContext Field;
        internal readonly AssemblyDefinition Assembly;
        internal readonly ModuleDefinition Module;
        internal readonly TypeDefinition Model;
        internal readonly FieldDefinition EmittedField;
        private readonly TypeAttributes originalAttributes;
        private readonly FieldAttributes? originalFieldAttributes;
        private readonly string root = Path.Combine(Path.GetTempPath(), "cpp2il-single-reference-" + Guid.NewGuid().ToString("N"));

        internal Fixture(bool privateReadonly)
        {
            App = TestGameLoader.LoadSimple2019Game();
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(App);
            Value = App.AssembliesByName["mscorlib"].GetTypeByFullName("System.Runtime.CompilerServices.TaskAwaiter")!;
            Field = Value.Fields.Single(field => !field.IsStatic);
            originalAttributes = Value.Attributes; originalFieldAttributes = Field.OverrideAttributes;
            Field.OverrideFieldType = App.SystemTypes.SystemObjectType;
            Field.Attributes = privateReadonly ? FieldAttributes.Private | FieldAttributes.InitOnly : FieldAttributes.Public;
            Assembly = new AssemblyDefinition("SingleReference" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            Module = new ModuleDefinition(Assembly.Name + ".dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
            Assembly.Modules.Add(Module);
            Model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
                Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            Module.TopLevelTypes.Add(Model); Value.PutExtraData("AsmResolverType", Model);
            EmittedField = new FieldDefinition(Field.Name, (A.FieldAttributes)Field.Attributes, Module.CorLibTypeFactory.Object);
            Model.Fields.Add(EmittedField); Field.PutExtraData("AsmResolverField", EmittedField);
            var constructor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void, [Module.CorLibTypeFactory.Object]));
            Model.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, EmittedField);
            constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }

        internal (MethodAnalysisContext Context, MethodDefinition Method) Prepare(string kind, byte[] program)
        {
            var parameters = kind switch
            {
                "instance" => new[] { Value },
                "pair" => new[] { Value, Value },
                "reference" => new[] { Value, App.SystemTypes.SystemObjectType },
                _ => new[] { Value },
            };
            var attributes = MethodAttributes.Public | (kind == "instance" ? 0 : MethodAttributes.Static);
            var context = new InjectedMethodAnalysisContext(Value, "Compare", App.SystemTypes.SystemBooleanType, attributes, parameters);
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
            var native = new List<Iced.Intel.Instruction>();
            while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
            context.RawBytes = new BinarySlice(program);
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            context.ParameterOperands = App.InstructionSet.GetParameterOperandsFromMethod(context);
            StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
            LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context);
            DeadCodeEliminator.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
            var signature = parameters.Select(parameter => parameter.ToTypeSignature()).ToArray();
            var method = new MethodDefinition("Compare", (A.MethodAttributes)attributes, kind == "instance"
                ? MethodSignature.CreateInstance(Module.CorLibTypeFactory.Boolean, signature)
                : MethodSignature.CreateStatic(Module.CorLibTypeFactory.Boolean, signature));
            Model.Methods.Add(method);
            return (context, method);
        }

        internal byte[][] Images()
        {
            var input = Path.Combine(root, "Assemblies"); var references = Path.Combine(root, "References");
            Directory.CreateDirectory(input);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(Assembly);
            File.WriteAllBytes(Path.Combine(input, Module.Name!), image);
            using var resource = typeof(CSharpMetadataRestorer).Assembly.GetManifestResourceStream("Cpp2IL.Core.Framework.mscorlib.dll")!;
            using var stream = new MemoryStream(); resource.CopyTo(stream);
            var core = ModuleDefinition.FromBytes(stream.ToArray()); core.Name = "mscorlib.dll";
            foreach (var method in core.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.CilMethodBody != null))
            {
                method.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = false, MaxStack = 1 };
                method.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull); method.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
            }
            core.Write(Path.Combine(input, "mscorlib.dll"));
            var bridge = new ModuleDefinition("Cpp2IL.NativeReferences.dll", new AssemblyReference(core.Assembly!));
            new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0)).Modules.Add(bridge);
            bridge.Write(Path.Combine(input, bridge.Name!));
            CSharpMetadataRestorer.Restore(input, references, preserveMethodBodies: true);
            Assert.That(File.ReadAllBytes(Path.Combine(input, Module.Name!)), Is.EqualTo(image));
            var normalized = File.ReadAllBytes(Path.Combine(references, Module.Name!));
            var normalizedModel = ModuleDefinition.FromBytes(normalized).TopLevelTypes.Single(type => type.Name == "Value");
            Assert.That(normalizedModel.Fields.Single().Attributes, Is.EqualTo(EmittedField.Attributes));
            Assert.That(normalizedModel.Methods.Single(method => method.Name == "Compare").FullName,
                Is.EqualTo(Model.Methods.Single(method => method.Name == "Compare").FullName));
            return [image, normalized, NativeScalarStackStorageTests.Recompile(normalized)];
        }

        public void Dispose()
        {
            Value.Attributes = originalAttributes; Field.OverrideAttributes = originalFieldAttributes;
            Field.OverrideFieldType = null; Field.OverrideOffset = null;
            Value.Fields.RemoveAll(field => field is InjectedFieldAnalysisContext);
            if (Directory.Exists(root)) Directory.Delete(root, true);
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate byte NativeCompare(IntPtr left, IntPtr right);
}
