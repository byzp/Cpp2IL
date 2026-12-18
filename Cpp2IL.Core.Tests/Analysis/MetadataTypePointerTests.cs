using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using LibCpp2IL;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class MetadataTypePointerTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(MetadataUsageType.Type)]
    [TestCase(MetadataUsageType.TypeInfo)]
    public void RealMetadataSlotsKeepTheirPointerKindThroughCopies(MetadataUsageType kind)
    {
        var (load, context, copy, represented) = Load(kind, app.Binary.PointerSizeBytes * 8);
        MetadataResolver.ResolveAll(context);
        LocalVariables.ResolveTypesAndFields(context);
        if (kind == MetadataUsageType.TypeInfo)
        {
            Assert.That(load.Operands[1], Is.SameAs(represented));
            Assert.That(((LocalVariable)load.Destination!).Type, Is.TypeOf<RuntimeClassTypeAnalysisContext>());
            Assert.That(copy.Type, Is.TypeOf<RuntimeClassTypeAnalysisContext>());
            Assert.That(MetadataValueProof.ExactType(copy, MetadataValueProof.Definitions(context.ControlFlowGraph!.Instructions)), Is.SameAs(represented));
        }
        else
        {
            Assert.That(load.Operands[1], Is.TypeOf<RuntimeTypeMetadataAnalysisContext>());
            var pointer = (RuntimeTypeMetadataAnalysisContext)load.Operands[1];
            Assert.That(pointer.RepresentedType, Is.SameAs(represented));
            Assert.That(copy.Type, Is.SameAs(pointer));
            Assert.That(MetadataValueProof.ExactType(copy, MetadataValueProof.Definitions(context.ControlFlowGraph!.Instructions)), Is.Null);
            Assert.That(KeyFunctionRecovery.IsInstTarget(pointer), Is.False);
            Assert.That(CompareExchangeRecovery.IsManagedReference(pointer), Is.False);
        }
    }

    [TestCase(0)]
    [TestCase(8)]
    [TestCase(16)]
    [TestCase(32)]
    public void PartialSlotReadsCannotBecomeCompleteClassPointers(int width)
    {
        var (load, context, _, _) = Load(MetadataUsageType.TypeInfo, width);
        var original = load.Operands[1];
        MetadataResolver.ResolveAll(context);
        Assert.That(load.Operands[1], Is.EqualTo(original));
    }

    [Test]
    public void NativeTypePointersCannotAuthorizeClassInitializationOrAllocation()
    {
        var (load, context, copy, _) = Load(MetadataUsageType.Type, app.Binary.PointerSizeBytes * 8);
        var result = new LocalVariable("result", new Register(null, "rax"));
        var call = new Instruction(3, OpCode.Call, new StringLiteral("il2cpp_runtime_class_init_export"), result, copy);
        context.ControlFlowGraph = new ISILControlFlowGraph([load, new Instruction(1, OpCode.Move, copy, load.Operands[0]), call,
            new Instruction(4, OpCode.Return, new Immediate(0))]);
        MetadataResolver.ResolveAll(context);
        KeyFunctionRecovery.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        var allocation = new Instruction(2, OpCode.Newobj, result, load.Operands[1]);
        Assert.That(() => ObjectAllocationRecovery.ResolveType(context, allocation),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("concrete reference type"));
    }

    [TestCase("closed", true)]
    [TestCase("open", false)]
    [TestCase("type pointer", false)]
    [TestCase("class pointer", false)]
    [TestCase("byref", false)]
    [TestCase("pointer", false)]
    [TestCase("mixed phi", false)]
    public void ConstructedClassTokensKeepTheirIdentityAndDoNotAuthorizeOtherPointerKinds(string kind, bool exact)
    {
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var type = new GenericInstanceTypeAnalysisContext(definition, [kind == "open" ? definition.GenericParameters[0] : app.SystemTypes.SystemStringType]);
        IOperand value = kind switch
        {
            "type pointer" => new RuntimeTypeMetadataAnalysisContext(type, type.DeclaringAssembly),
            "class pointer" => new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly),
            "byref" => new ByRefTypeAnalysisContext(type),
            "pointer" => new PointerTypeAnalysisContext(type),
            _ => type,
        };
        var klass = new LocalVariable("class", new Register(null, "class"));
        var copy = new LocalVariable("copy", new Register(null, "copy"));
        var call = new Instruction(2, OpCode.CallVoid, new StringLiteral("il2cpp_runtime_class_init_export"), copy);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, klass, value),
            new Instruction(1, kind == "mixed phi" ? OpCode.Phi : OpCode.Move,
                kind == "mixed phi" ? [copy, klass, app.SystemTypes.SystemObjectType] : [copy, klass]), call,
            new Instruction(3, OpCode.Return)]) };
        var proven = MetadataValueProof.ExactType(copy, MetadataValueProof.Definitions(context.ControlFlowGraph.Instructions));
        Assert.That(proven, exact ? Is.SameAs(type) : Is.Null);
        KeyFunctionRecovery.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(exact ? OpCode.RunClassConstructor : OpCode.CallVoid));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void TypeMetadataBecomesTheCorrectReflectionTypeOrHandle(bool handle)
    {
        var represented = app.SystemTypes.SystemStringType;
        var pointer = new RuntimeTypeMetadataAnalysisContext(represented, represented.DeclaringAssembly);
        var result = new LocalVariable("result", new Register(null, "rax"));
        var returnType = handle ? app.AssembliesByName["mscorlib"].GetTypeByFullName("System.RuntimeTypeHandle")! : app.SystemTypes.SystemTypeType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", returnType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        var operation = handle ? new Instruction(0, OpCode.Move, result, pointer)
            : new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_vm_reflection_get_type_object"), result, pointer);
        context.ControlFlowGraph = new ISILControlFlowGraph([operation, new Instruction(1, OpCode.Return, result)]);
        KeyFunctionRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context);
        if (!handle) Assert.That(operation.OpCode, Is.EqualTo(OpCode.GetType));
        var assembly = new AssemblyDefinition("MetadataTypes" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Types", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(returnType.ToTypeSignature()));
        owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("MetadataTypeSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        foreach (var loaded in new[] { Assembly.Load(bytes), Assembly.Load(output.ToArray()) })
            Assert.That(loaded.GetType("Tests.Types")!.GetMethod("Run")!.Invoke(null, null),
                Is.EqualTo(handle ? (object)typeof(string).TypeHandle : typeof(string)));
    }

    private (Instruction Load, MethodAnalysisContext Context, LocalVariable Copy, TypeAnalysisContext Represented) Load(MetadataUsageType kind, int width)
    {
        var slot = app.LibCpp2IlContext.Metadata.metadataUsageDic![(uint)kind].Select(entry => app.Binary.GetRawMetadataUsage(entry.Key))
            .First(address => app.LibCpp2IlContext.GetRawTypeGlobalByAddress(address)?.Type == kind);
        var represented = app.ResolveIl2CppType(app.LibCpp2IlContext.GetTypeGlobalByAddress(slot)!);
        var local = new LocalVariable("metadata", new Register(null, "rcx"));
        var copy = new LocalVariable("copy", new Register(null, "copy"));
        var load = new Instruction(0, OpCode.Move, local, new MemoryOperand(addend: unchecked((long)slot)) { WidthBits = width });
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemIntPtrType, MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([load, new Instruction(1, OpCode.Move, copy, local), new Instruction(2, OpCode.Return, new Immediate(0))]) };
        return (load, context, copy, represented);
    }
}
