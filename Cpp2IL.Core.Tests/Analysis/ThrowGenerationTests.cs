using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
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

public class ThrowGenerationTests
{
    [Test]
    public void ExistingExceptionsKeepIdentityAndFaultingReadsThroughCSharp()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var ownerContext = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Thrower",
            app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var arrayType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemExceptionType);
        var assembly = new AssemblyDefinition("Throws" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Thrower", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        ownerContext.PutExtraData("AsmResolverType", owner);
        var field = ownerContext.InjectFieldContext("Error", app.SystemTypes.SystemExceptionType, FieldAttributes.Public | FieldAttributes.Static);
        var fieldDefinition = new FieldDefinition("Error", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, field.FieldType.ToTypeSignature());
        owner.Fields.Add(fieldDefinition); field.PutExtraData("AsmResolverField", fieldDefinition);
        foreach (var kind in new[] { "Local", "Field", "Array", "Null" })
        {
            TypeAnalysisContext[] parameters = kind switch
            {
                "Local" => [app.SystemTypes.SystemExceptionType],
                "Array" => [arrayType, app.SystemTypes.SystemInt32Type],
                _ => [],
            };
            var locals = parameters.Select((type, index) => new LocalVariable("arg" + index, new Register(null, "arg" + index), type) { ParameterIndex = index }).ToList();
            IOperand value = kind switch
            {
                "Local" => locals[0],
                "Array" => new ArrayAccess(locals[0], locals[1]),
                "Field" => new FieldReference(field, new LocalVariable("owner", new Register(null, "owner"), ownerContext), 0),
                _ => new Immediate(0),
            };
            var context = new InjectedMethodAnalysisContext(ownerContext, kind, app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, parameters)
            { ParameterLocals = locals, Locals = locals.ToList(), ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Throw, value)]) };
            var method = new MethodDefinition(kind, IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, parameters.Select(type => type.ToTypeSignature()).ToArray()));
            owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ThrowSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        foreach (var loaded in new[] { Assembly.Load(bytes), Assembly.Load(output.ToArray()) })
        {
            var type = loaded.GetType("Tests.Thrower")!;
            var error = new InvalidOperationException("original exception message");
            type.GetField("Error")!.SetValue(null, error);
            Assert.That(Thrown("Local", [error]), Is.SameAs(error));
            Assert.That(Thrown("Field", null), Is.SameAs(error));
            Assert.That(Thrown("Array", [new Exception[] { error }, 0]), Is.SameAs(error));
            Assert.That(Thrown("Array", [new Exception[] { error }, 1]), Is.TypeOf<IndexOutOfRangeException>());
            Assert.That(Thrown("Array", [null, 0]), Is.TypeOf<NullReferenceException>());
            Assert.That(Thrown("Array", [new Exception[] { null! }, 0]), Is.TypeOf<NullReferenceException>());
            Assert.That(Thrown("Null", null), Is.TypeOf<NullReferenceException>());

            // Native reset raisers discard the local stack/cache while keeping
            // the original exception and its unrelated managed state.
            var stale = new InvalidOperationException("original reset message");
            try { throw stale; } catch (Exception) { }
            var cachedStack = typeof(Exception).GetField("_stackTraceString", BindingFlags.NonPublic | BindingFlags.Instance)!;
            var remoteStack = typeof(Exception).GetField("_remoteStackTraceString", BindingFlags.NonPublic | BindingFlags.Instance)!;
            cachedStack.SetValue(stale, "stale local stack"); remoteStack.SetValue(stale, "original remote stack\n");
            stale.Data["original"] = 17; stale.HelpLink = "original help";
            var reset = Thrown("Local", [stale])!;
            Assert.That(reset, Is.SameAs(stale));
            Assert.That(cachedStack.GetValue(reset), Is.Null);
            Assert.That(remoteStack.GetValue(reset), Is.EqualTo("original remote stack\n"));
            Assert.That(reset.StackTrace, Does.Not.Contain("stale local stack"));
            Assert.That(reset.Message, Is.EqualTo("original reset message"));
            Assert.That(reset.Data["original"], Is.EqualTo(17));
            Assert.That(reset.HelpLink, Is.EqualTo("original help"));
            Exception? Thrown(string name, object?[]? arguments) => Assert.Throws<TargetInvocationException>(() => type.GetMethod(name)!.Invoke(null, arguments))!.InnerException;
        }
    }
}
