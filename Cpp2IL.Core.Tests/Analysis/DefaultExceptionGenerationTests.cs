using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class DefaultExceptionGenerationTests
{
    [TestCase("instance only", true)]
    [TestCase("own initializer", false)]
    [TestCase("explicit base initializer", false)]
    [TestCase("BeforeFieldInit base", true)]
    [TestCase("private constructor", false)]
    public void RecoveryCannotIntroduceAStaticConstructorCallObligation(string kind, bool accepted)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var baseType = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "BaseException", app.SystemTypes.SystemExceptionType,
            TypeAttributes.Public | (kind == "BeforeFieldInit base" ? TypeAttributes.BeforeFieldInit : 0));
        var type = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Exception", baseType, TypeAttributes.Public);
        type.InjectMethodContext(".ctor", app.SystemTypes.SystemVoidType, kind == "private constructor" ? MethodAttributes.Private : MethodAttributes.Public);
        if (kind == "own initializer") type.InjectMethodContext(".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        if (kind is "explicit base initializer" or "BeforeFieldInit base") baseType.InjectMethodContext(".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        Assert.That(ThrowHelperRecovery.FindDefaultConstructor(type) != null, Is.EqualTo(accepted));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FactoriesAndThrowWrappersKeepTheExactConstructorAndItsSideEffectsThroughCSharp(bool constructorThrows)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var throwerContext = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Thrower", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var exceptionContext = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "ObservedException", app.SystemTypes.SystemExceptionType, TypeAttributes.Public);
        var constructor = exceptionContext.InjectMethodContext(".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var assembly = new AssemblyDefinition("DefaultException" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Thrower", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var exceptionType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Exception");
        var observed = new TypeDefinition("Tests", "ObservedException", A.TypeAttributes.Public, exceptionType); module.TopLevelTypes.Add(observed);
        throwerContext.PutExtraData("AsmResolverType", owner); exceptionContext.PutExtraData("AsmResolverType", observed);
        var counter = throwerContext.InjectFieldContext("Counter", app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static);
        var after = throwerContext.InjectFieldContext("After", app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static);
        var counterDefinition = new FieldDefinition("Counter", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        var afterDefinition = new FieldDefinition("After", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        owner.Fields.Add(counterDefinition); owner.Fields.Add(afterDefinition);
        counter.PutExtraData("AsmResolverField", counterDefinition); after.PutExtraData("AsmResolverField", afterDefinition);
        var ctor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        observed.Methods.Add(ctor); constructor.PutExtraData("AsmResolverMethod", ctor);
        ctor.CilMethodBody = new CilMethodBody();
        var il = ctor.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldstr, "original constructor message");
        il.Add(CilOpCodes.Call, exceptionType.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String])));
        il.Add(CilOpCodes.Ldsfld, counterDefinition); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, counterDefinition);
        if (constructorThrows)
        {
            il.Add(CilOpCodes.Ldstr, "constructor failed");
            il.Add(CilOpCodes.Newobj, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String])));
            il.Add(CilOpCodes.Throw);
        }
        else il.Add(CilOpCodes.Ret);

        foreach (var kind in new[] { "Create", "Discard", "Raise" })
        {
            var result = new LocalVariable("exception", new Register(null, "rax"));
            var call = kind == "Discard" ? new Instruction(1, OpCode.CallVoid, new Immediate(0x1234), new Immediate(77))
                : new Instruction(1, OpCode.Call, new Immediate(0x1234), result, new Immediate(77));
            ThrowHelperRecovery.RecoverDefaultConstruction(call, new ThrowHelperRecovery.DefaultConstruction(constructor, kind == "Raise"));
            if (kind == "Create") Assert.That(call.Destination, Is.SameAs(result));
            var ownerLocal = new LocalVariable("owner", new Register(null, "owner"), throwerContext);
            var graph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, new FieldReference(counter, ownerLocal, 0), new Immediate(10)), call,
                new Instruction(2, OpCode.Move, new FieldReference(after, ownerLocal, 0), new Immediate(1)),
                kind == "Create" ? new Instruction(3, OpCode.Return, result) : new Instruction(3, OpCode.Return)]);
            graph.RemoveUnreachableBlocks();
            var context = new InjectedMethodAnalysisContext(throwerContext, kind, kind == "Create" ? exceptionContext : app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.Static, []) { ControlFlowGraph = graph };
            // Allocation/initialization cannot disappear just because its result is dead.
            DeadCodeEliminator.Run(context);
            Assert.That(graph.Instructions.Contains(call), Is.True);
            Assert.That(call.OpCode, Is.EqualTo(kind == "Raise" ? OpCode.Throw : OpCode.NewException));
            var method = new MethodDefinition(kind, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(kind == "Create" ? observed.ToTypeSignature() : module.CorLibTypeFactory.Void));
            owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }

        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("DefaultExceptionSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        foreach (var loaded in new[] { Assembly.Load(bytes), Assembly.Load(output.ToArray()) })
        {
            var type = loaded.GetType("Tests.Thrower")!;
            foreach (var kind in new[] { "Create", "Discard", "Raise" })
            {
                type.GetField("Counter")!.SetValue(null, 0); type.GetField("After")!.SetValue(null, 0);
                if (constructorThrows || kind == "Raise")
                {
                    var error = Assert.Throws<TargetInvocationException>(() => type.GetMethod(kind)!.Invoke(null, null))!.InnerException!;
                    Assert.That(error.GetType().FullName, Is.EqualTo(constructorThrows ? "System.InvalidOperationException" : "Tests.ObservedException"));
                    Assert.That(error.Message, Is.EqualTo(constructorThrows ? "constructor failed" : "original constructor message"));
                    Assert.That(type.GetField("After")!.GetValue(null), Is.EqualTo(0));
                }
                else
                {
                    var result = type.GetMethod(kind)!.Invoke(null, null);
                    if (kind == "Create") Assert.That(((Exception)result!).Message, Is.EqualTo("original constructor message"));
                    Assert.That(type.GetField("After")!.GetValue(null), Is.EqualTo(1));
                }
                Assert.That(type.GetField("Counter")!.GetValue(null), Is.EqualTo(11));
            }
        }
    }
}
