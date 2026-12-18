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
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ClassInitializationRecoveryTests
{
    [TestCase(false, false, false, false)]
    [TestCase(false, true, false, false)]
    [TestCase(true, false, false, false)]
    [TestCase(true, true, false, false)]
    [TestCase(false, false, true, false)]
    [TestCase(false, true, true, false)]
    [TestCase(true, false, true, false)]
    [TestCase(true, true, true, false)]
    [TestCase(false, true, true, true)]
    [TestCase(true, true, true, true)]
    public void ClassInitializationKeepsOneTimeEffectsAndCachedFailures(bool throws, bool copiedType, bool guarded, bool lateResolution)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var target = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Initialized",
            app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var effects = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Effects",
            app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var count = new InjectedFieldAnalysisContext("Count", app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static, effects);
        effects.Fields.Add(count);
        var assembly = new AssemblyDefinition("ClassInit" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var targetDefinition = new TypeDefinition("Tests", "Initialized", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var effectsDefinition = new TypeDefinition("Tests", "Effects", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(targetDefinition); module.TopLevelTypes.Add(effectsDefinition);
        target.PutExtraData("AsmResolverType", targetDefinition); effects.PutExtraData("AsmResolverType", effectsDefinition);
        var countDefinition = new FieldDefinition("Count", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        effectsDefinition.Fields.Add(countDefinition); count.PutExtraData("AsmResolverField", countDefinition);
        var constructor = new MethodDefinition(".cctor", IlAttributes.MethodAttributes.Private | IlAttributes.MethodAttributes.Static
            | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        targetDefinition.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
        var il = constructor.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, countDefinition); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, countDefinition);
        if (throws)
        {
            var failure = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
            il.Add(CilOpCodes.Ldstr, "original constructor failure"); il.Add(CilOpCodes.Newobj, failure); il.Add(CilOpCodes.Throw);
        }
        else il.Add(CilOpCodes.Ret);
        var classLocal = new LocalVariable("class", new Register(null, "rcx"));
        var result = new LocalVariable("result", new Register(null, "rax"));
        var call = new Instruction(1, OpCode.Call, new StringLiteral("il2cpp_runtime_class_init_export"), result, copiedType ? classLocal : target);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            Locals = [classLocal, result], ParameterLocals = [],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, classLocal, target), call,
                new Instruction(2, OpCode.Return, new FieldReference(count, new LocalVariable("effects", new Register(null, "effects"), effects), 0)),
            ]),
        };
        if (guarded)
        {
            var status = new LocalVariable("status", new Register(null, "status"), app.SystemTypes.SystemInt32Type);
            var condition = new LocalVariable("condition", new Register(null, "condition"), app.SystemTypes.SystemBooleanType);
            var effectsClass = new LocalVariable("effectsClass", new Register(null, "effectsClass"), new RuntimeClassTypeAnalysisContext(effects, effects.DeclaringAssembly));
            var storage = new LocalVariable("storage", new Register(null, "storage"), new StaticFieldStorageTypeAnalysisContext(effects, effects.DeclaringAssembly));
            var merge = new Instruction(6, OpCode.Move, effectsClass, effects);
            call.Index = 4;
            context.ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, classLocal, target),
                new Instruction(1, OpCode.Move, status, new MemoryOperand(classLocal, addend: 0xe0) { WidthBits = 32 }),
                new Instruction(2, OpCode.CheckNotEqual, condition, status, Imm(0)),
                new Instruction(3, OpCode.ConditionalJump, merge, condition), call, new Instruction(5, OpCode.Jump, merge), merge,
                new Instruction(7, OpCode.Move, storage, new MemoryOperand(effectsClass, addend: 0xb8) { WidthBits = 64 }),
                new Instruction(8, OpCode.Return, new FieldReference(count, storage, 0)),
            ]);
            context.Locals.AddRange([status, condition, effectsClass, storage]);
        }
        if (lateResolution)
        {
            var unused = new LocalVariable("unusedReturn", new Register(null, "unusedReturn"));
            var block = context.ControlFlowGraph!.FindBlockByInstruction(call)!;
            block.Instructions.Insert(block.Instructions.IndexOf(call) + 1, new Instruction(40, OpCode.Move, unused, result));
        }
        KeyFunctionRecovery.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(lateResolution ? OpCode.Call : OpCode.RunClassConstructor));
        MetadataInitGuardRemover.Run(context); DeadCodeEliminator.Run(context);
        if (lateResolution) KeyFunctionRecovery.RecoverClassInitializers(context);
        if (guarded)
        {
            ClassInitializationGuardRecovery.Run(context, 0xe0);
            StaticStorageReadRecovery.Run(context);
            Assert.That(context.ControlFlowGraph!.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>(), Is.Empty,
                "the original constructor operation remains while redundant native status/storage reads disappear");
        }
        Assert.That(call.OpCode, Is.EqualTo(OpCode.RunClassConstructor), "initialization is an observable operation even without a result");
        var caller = new TypeDefinition("Tests", "Caller", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(caller);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32));
        caller.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream);
        foreach (var loaded in LoadAndCompile(stream.ToArray()))
        {
            var run = loaded.GetType("Tests.Caller")!.GetMethod("Run")!;
            var counter = loaded.GetType("Tests.Effects")!.GetField("Count")!;
            for (var attempt = 0; attempt < 2; attempt++)
            {
                if (throws)
                {
                    var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, null));
                    Assert.That(failure!.InnerException, Is.TypeOf<TypeInitializationException>());
                    Assert.That(failure.InnerException!.InnerException, Is.TypeOf<InvalidOperationException>());
                    Assert.That(failure.InnerException.InnerException!.Message, Is.EqualTo("original constructor failure"));
                }
                else Assert.That(run.Invoke(null, null), Is.EqualTo(1));
                Assert.That(counter.GetValue(null), Is.EqualTo(1), "successful and failed initializers execute exactly once");
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void UnprovenOrObservedClassInitCallsAreRetained(bool observedResult)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var obj = new LocalVariable("obj", new Register(null, "obj"), app.SystemTypes.SystemObjectType);
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(app.SystemTypes.SystemObjectType, app.AssembliesByName["mscorlib"]));
        var result = new LocalVariable("result", new Register(null, "result"));
        var call = new Instruction(1, OpCode.Call, new StringLiteral("il2cpp_runtime_class_init_export"), result,
            observedResult ? app.SystemTypes.SystemObjectType : klass);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, klass, new MemoryOperand(obj)), call,
                observedResult ? new Instruction(2, OpCode.Return, result) : new Instruction(2, OpCode.Return, Imm(0)),
            ]),
        };
        KeyFunctionRecovery.Run(context); MetadataInitGuardRemover.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
    }

    [Test]
    public void AnUnknownCallBehindAClassInitializationFlagCannotBeDeleted()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var klass = new LocalVariable("klass", new Register(null, "class"));
        var flag = new LocalVariable("flag", new Register(null, "flag"));
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "ObservableCall", app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var call = new Instruction(3, OpCode.CallVoid, target);
        var merge = new Instruction(5, OpCode.Return, Imm(7));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, klass, app.SystemTypes.SystemObjectType),
                new Instruction(1, OpCode.And, flag, new MemoryOperand(klass, addend: app.Binary.is32Bit ? 0xBD : 0x135), Imm(1)),
                new Instruction(2, OpCode.ConditionalJump, merge, flag), call, new Instruction(4, OpCode.Jump, merge), merge,
            ]),
        };
        MetadataInitGuardRemover.Run(context);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Contain(call));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    private static Assembly[] LoadAndCompile(byte[] bytes)
    {
        var direct = Assembly.Load(bytes);
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ClassInitSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics));
        return [direct, Assembly.Load(output.ToArray())];
    }
}
