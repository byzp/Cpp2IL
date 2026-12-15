using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayAllocationRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("int", "SzArrayNew")]
    [TestCase("string", "SzArrayNew")]
    [TestCase("struct", "SzArrayNew")]
    [TestCase("int", "il2cpp_vm_array_new_specific")]
    [TestCase("string", "il2cpp_vm_array_new_specific")]
    [TestCase("struct", "il2cpp_vm_array_new_specific")]
    [TestCase("int", "il2cpp_array_new_specific")]
    [TestCase("string", "il2cpp_array_new_specific")]
    [TestCase("struct", "il2cpp_array_new_specific")]
    [TestCase("int", "direct")]
    public void ArrayLengthWidthIdentityAndZeroInitializationSurviveCSharpRecompilation(string kind, string helper)
    {
        var arrayType = new SzArrayTypeAnalysisContext(kind switch
        {
            "int" => app.SystemTypes.SystemInt32Type,
            "string" => app.SystemTypes.SystemStringType,
            _ => app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DateTime")!,
        });
        var (context, allocation, length) = Context(arrayType, helper, false);
        Assert.That(allocation.OpCode, Is.EqualTo(OpCode.NewArr));
        Assert.That(allocation.Destination, Is.TypeOf<LocalVariable>());
        Assert.That(allocation.Sources, Does.Contain(length));
        Assert.That(((LocalVariable)allocation.Destination!).Type, Is.SameAs(arrayType));
        foreach (var run in Compile(context))
        {
            foreach (var size in new[] { 0L, 1, 3, 8, 0x100000000L, 0x100000003L, -1, (long)int.MaxValue + 1, long.MinValue })
            {
                // Real Windows SzArrayNew begins MOV EDX,EDX. NewSpecific
                // instead checks unsigned RDX <= 0x7FFFFFFF and raises
                // System.OverflowException before allocation on the other edge.
                var nativeLength = helper is "SzArrayNew" or "direct" ? (ulong)(uint)size : (ulong)size;
                if (nativeLength > int.MaxValue)
                {
                    Assert.That(() => run(size), Throws.TypeOf<OverflowException>());
                    continue;
                }
                var first = (Array)run(size)!; var second = (Array)run(size)!;
                Assert.That(first, Is.Not.SameAs(second));
                Assert.That(first.LongLength, Is.EqualTo((long)nativeLength));
                Assert.That(first.GetType().GetElementType(), Is.EqualTo(kind switch { "int" => typeof(int), "string" => typeof(string), _ => typeof(DateTime) }));
                foreach (var value in first)
                    Assert.That(value, Is.EqualTo(kind switch { "int" => (object)0, "struct" => default(DateTime), _ => null }));
            }
        }
    }

    [TestCase("SzArrayNew")]
    [TestCase("il2cpp_vm_array_new_specific")]
    public void UnusedAllocationRetainsItsLengthComputationAndOverflow(string helper)
    {
        var (context, allocation, _) = Context(new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type), helper, true);
        Assert.That(allocation.OpCode, Is.EqualTo(OpCode.NewArr));
        Assert.That(context.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Add), Is.True);
        foreach (var run in Compile(context))
        {
            Assert.That(run(2), Is.Null);
            Assert.That(() => run(int.MaxValue), Throws.TypeOf<OverflowException>());
        }
    }

    [Test]
    public void AHelperWithAnUnprovenVectorTypeStaysARealCall()
    {
        var (context, allocation, _) = Context(app.SystemTypes.SystemObjectType, "SzArrayNew", false);
        Assert.That(allocation.OpCode, Is.EqualTo(OpCode.Call));
        allocation.OpCode = OpCode.NewArr;
        allocation.SetOperands(allocation.Operands[1], app.SystemTypes.SystemObjectType, new Immediate(2));
        Assert.That(() => Compile(context), Throws.TypeOf<DecompilerException>().With.Message.Contains("exact vector type"));
    }

    private (MethodAnalysisContext Context, Instruction Allocation, LocalVariable Length) Context(TypeAnalysisContext type, string helper, bool unused)
    {
        var parameter = new Register(null, "rcx"); var length = new Register(null, "rdx"); var result = new Register(null, "rax");
        var allocation = helper == "direct" ? new Instruction(1, OpCode.NewArr, result, type, length)
            : new Instruction(1, OpCode.Call, new StringLiteral(helper), result, type, length);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Allocate", app.SystemTypes.SystemObjectType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Add, length, parameter, new Immediate(unused ? 1 : 0)),
                allocation, new Instruction(2, OpCode.Move, new Register(null, "r9"), new Immediate(0)),
                new Instruction(3, OpCode.Return, unused ? new Register(null, "r9") : result)]),
            ParameterOperands = [parameter],
        };
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        LocalVariables.ResolveTypesAndFields(context); ArrayRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
        var lengthLocal = (LocalVariable)allocation.Operands[helper == "direct" || allocation.OpCode == OpCode.NewArr ? 2 : 3];
        SsaSimplifier.Run(context); SsaForm.Remove(context);
        return (context, allocation, lengthLocal);
    }

    private static Func<long, object?>[] Compile(MethodAnalysisContext context)
    {
        var assembly = new AssemblyDefinition("ArrayAllocation" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ArrayAllocation.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "ArrayAllocation", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [module.CorLibTypeFactory.Int64])); type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        var direct = System.Reflection.Assembly.Load(bytes).GetType("Tests.ArrayAllocation")!.GetMethod("Run")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ArrayAllocation.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("ArrayAllocation.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ArrayAllocationSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var compiled = new MemoryStream(); var emit = compilation.Emit(compiled);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        return [(Func<long, object?>)direct.CreateDelegate(typeof(Func<long, object?>)),
            (Func<long, object?>)System.Reflection.Assembly.Load(compiled.ToArray()).GetType("Tests.ArrayAllocation")!.GetMethod("Run")!.CreateDelegate(typeof(Func<long, object?>))];
    }
}
