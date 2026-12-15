using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class LocalVariableReturnTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("int")]
    [TestCase("uint")]
    [TestCase("long")]
    [TestCase("long small")]
    [TestCase("ulong")]
    [TestCase("ulong small")]
    [TestCase("float")]
    [TestCase("double")]
    [TestCase("string")]
    [TestCase("null")]
    [TestCase("bool")]
    public void ConstantsSurviveLocalCreationAndUnmodifiedCSharpRecompilation(string kind)
    {
        (TypeAnalysisContext Type, IOperand Value, object? Expected) fixture = kind switch
        {
            "int" => (app.SystemTypes.SystemInt32Type, new Immediate(int.MinValue), int.MinValue),
            "uint" => (app.SystemTypes.SystemUInt32Type, new Immediate(uint.MaxValue), uint.MaxValue),
            "long" => (app.SystemTypes.SystemInt64Type, new Immediate(long.MinValue), long.MinValue),
            "long small" => (app.SystemTypes.SystemInt64Type, new Immediate(7), 7L),
            "ulong" => (app.SystemTypes.SystemUInt64Type, new Immediate(-1), ulong.MaxValue),
            "ulong small" => (app.SystemTypes.SystemUInt64Type, new Immediate(7), 7UL),
            "float" => (app.SystemTypes.SystemSingleType, new FloatLiteral(-1.5f), -1.5f),
            "double" => (app.SystemTypes.SystemDoubleType, new DoubleLiteral(1.25), 1.25),
            "string" => (app.SystemTypes.SystemStringType, new StringLiteral("original\n文本"), "original\n文本"),
            "null" => (app.SystemTypes.SystemObjectType, new Immediate(0), null),
            _ => (app.SystemTypes.SystemBooleanType, new Immediate(1), true),
        };
        var (type, value, expected) = fixture;
        var ret = new Instruction(0, OpCode.Return, value);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([ret]) };
        LocalVariables.CreateAll(context);
        Assert.That(ret.Operands, Is.EqualTo(new[] { value }), "naming locals must not replace a return value");
        Assert.That(context.Locals, Is.Empty);
        LocalVariables.ResolveTypesAndFields(context);

        var assembly = new AssemblyDefinition("ConstantReturn" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ConstantReturn.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Constants", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(type.ToTypeSignature())); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        Assert.That(System.Reflection.Assembly.Load(bytes).GetType("Tests.Constants")!.GetMethod("Run")!.Invoke(null, null), Is.EqualTo(expected));

        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ConstantReturn.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("ConstantReturn.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        Assert.That(source, Does.Not.Contain("Expected I"), "constant loads must match the declared CIL stack width");
        var compilation = CSharpCompilation.Create("ConstantReturnSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var compiled = new MemoryStream(); var emit = compilation.Emit(compiled);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
        Assert.That(System.Reflection.Assembly.Load(compiled.ToArray()).GetType("Tests.Constants")!.GetMethod("Run")!.Invoke(null, null), Is.EqualTo(expected));
    }
}
