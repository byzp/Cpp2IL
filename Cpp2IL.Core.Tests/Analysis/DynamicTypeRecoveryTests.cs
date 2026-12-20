using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class DynamicTypeRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(_app);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ObjectTypeKeepsRuntimeIdentityAndTheOriginalNullFault(bool unused)
    {
        var (context, load, call) = DynamicContext();
        if (unused)
            context.ControlFlowGraph!.Instructions.Last().SetOperands(_app.SystemTypes.SystemStringType);
        KeyFunctionRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(load.OpCode, Is.EqualTo(OpCode.GetType));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(((LocalVariable)call.Destination!).Type, Is.SameAs(_app.SystemTypes.SystemTypeType));
        DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context);
        Assert.That(load.OpCode, Is.EqualTo(OpCode.GetType), "unused GetType must still fault at the original object-header read");
        foreach (var method in Compile(context))
        {
            foreach (var obj in new object[] { new Exception(), new DerivedException(), "text", 42, new int[2] })
                Assert.That(method.Invoke(null, [obj]), Is.EqualTo(unused ? typeof(string) : obj.GetType()));
            AssertNullFault(method);
        }
    }

    [Test]
    public void ConstantTypeObjectIsNotRetypedAsANativeClassPointer()
    {
        var (context, _, call) = DynamicContext();
        call.SetOperand(2, _app.SystemTypes.SystemStringType);
        context.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(9, OpCode.Return, call.Operands[1])]);
        KeyFunctionRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.GetType));
        Assert.That(((LocalVariable)call.Destination!).Type, Is.SameAs(_app.SystemTypes.SystemTypeType));
        foreach (var method in Compile(context))
            Assert.That(method.Invoke(null, [null]), Is.EqualTo(typeof(string)));
    }

    [TestCase("offset")]
    [TestCase("pointer")]
    [TestCase("byref")]
    [TestCase("unknown")]
    [TestCase("other-use")]
    [TestCase("fault-between")]
    [TestCase("multiple-definitions")]
    public void UnprovenPointerChainsArePreserved(string change)
    {
        var (context, load, call) = DynamicContext();
        var instructions = context.ControlFlowGraph!.Instructions.Where(i => i.OpCode != OpCode.Nop).ToList();
        switch (change)
        {
            case "offset": instructions[2].SetOperand(2, Imm(4 * _app.Binary.PointerSizeBytes + 1)); break;
            case "pointer": context.ParameterLocals[0].Type = new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt32Type); break;
            case "byref": context.ParameterLocals[0].Type = new ByRefTypeAnalysisContext(_app.SystemTypes.SystemObjectType); break;
            case "unknown": context.ParameterLocals[0].Type = null; break;
            case "other-use": instructions.Insert(3, new Instruction(6, OpCode.Move, new LocalVariable("other", new Register(null, "other")), new MemoryOperand(load.Destination, addend: 8))); break;
            case "fault-between": instructions.Insert(3, new Instruction(6, OpCode.Move, new LocalVariable("other", new Register(null, "other")), new MemoryOperand(context.ParameterLocals[0], addend: 16))); break;
            case "multiple-definitions": instructions.Insert(3, new Instruction(6, OpCode.Move, load.Destination!, Imm(0))); break;
        }
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(KeyFunctionRecovery.RecoverDynamicTypeObjects(context), Is.False);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(load.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void ResolvedVtableCallDispatchesToTheRuntimeOverride(bool hasInterveningStore, bool tail)
    {
        var exception = _app.SystemTypes.SystemExceptionType;
        var receiver = new LocalVariable("exception", new Register(null, "rcx"), exception) { ParameterIndex = 0 };
        var klass = new LocalVariable("klass", new Register(null, "rdx"));
        var klassCopy = new LocalVariable("klassCopy", new Register(null, "copied"));
        var target = new LocalVariable("target", new Register(null, "r8"));
        var methodInfo = new LocalVariable("methodInfo", new Register(null, "info"));
        var result = new LocalVariable("result", new Register(null, "rax"));
        var slot = exception.Methods.Single(m => m.Name == "get_Message").Definition!.slot;
        var pointerSize = _app.Binary.PointerSizeBytes;
        var offset = (pointerSize == 8 ? 0x138 : 0xC0) + slot * 2 * pointerSize;
        var call = new Instruction(5, tail ? OpCode.IndirectJump : OpCode.IndirectCall, target, result, receiver, methodInfo);
        if (tail)
        {
            call.AddOperands([new LocalVariable("r8", new Register(null, "r8")), new LocalVariable("r9", new Register(null, "r9")),
                new LocalVariable("xmm0", new Register(null, "xmm0")), new LocalVariable("xmm1", new Register(null, "xmm1")),
                new LocalVariable("xmm2", new Register(null, "xmm2")), new LocalVariable("xmm3", new Register(null, "xmm3"))]);
            call.NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];
        }
        var arrayType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemInt32Type);
        var touched = new LocalVariable("touched", new Register(null, "other"), arrayType) { ParameterIndex = 1 };
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Run", _app.SystemTypes.SystemStringType,
            MethodAttributes.Public | MethodAttributes.Static, [exception, arrayType])
        {
            ParameterLocals = [receiver, touched], Locals = [receiver, touched, klass, klassCopy, target, methodInfo, result],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, klass, new MemoryOperand(receiver)),
                hasInterveningStore ? new Instruction(1, OpCode.Move, new ArrayAccess(touched, Imm(0)), Imm(1)) : new Instruction(1, OpCode.Nop),
                new Instruction(2, OpCode.Move, klassCopy, klass),
                new Instruction(3, OpCode.Move, target, new MemoryOperand(klassCopy, addend: offset)),
                new Instruction(4, OpCode.Move, methodInfo, new MemoryOperand(klassCopy, addend: offset + pointerSize)),
                call, new Instruction(6, OpCode.Return, result),
            ]),
        };
        if (tail)
        {
            var oldReturn = context.ControlFlowGraph!.Blocks.Single(block => block.Instructions.Any(instruction => instruction.OpCode == OpCode.Return));
            foreach (var predecessor in oldReturn.Predecessors.ToArray())
            {
                predecessor.Successors.Remove(oldReturn); predecessor.Successors.Add(context.ControlFlowGraph.ExitBlock);
                context.ControlFlowGraph.ExitBlock.Predecessors.Add(predecessor);
            }
            oldReturn.Predecessors.Clear(); context.ControlFlowGraph.Blocks.Remove(oldReturn);
        }
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.IsVirtualCall, Is.True);
        if (tail)
        {
            Assert.That(call.Destination, Is.Not.SameAs(result));
            Assert.That(context.ControlFlowGraph!.Instructions.Last().OpCode, Is.EqualTo(OpCode.Return));
        }
        MetadataResolver.RemoveUnusedVirtualDispatchLookups(context);
        Assert.That(context.ControlFlowGraph!.Instructions[0].OpCode, Is.EqualTo(OpCode.NullCheck));
        Assert.That(context.ControlFlowGraph.Instructions[2].OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(context.ControlFlowGraph.Instructions[3].OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(context.ControlFlowGraph.Instructions[4].OpCode, Is.EqualTo(OpCode.Nop));
        foreach (var method in Compile(context))
        {
            var value = new DerivedException();
            int[] state = [0];
            Assert.That(method.Invoke(null, [value, state]), Is.EqualTo(value.Message));
            Assert.That(state[0], Is.EqualTo(hasInterveningStore ? 1 : 0));
            state[0] = 0;
            var failure = Assert.Throws<TargetInvocationException>(() => method.Invoke(null, [null, state]));
            Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
            Assert.That(state[0], Is.Zero, "the original header fault precedes the later store");
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AConstantOrDifferentObjectsTableIsNotVirtualDispatchOnTheReceiver(bool constant)
    {
        var exception = _app.SystemTypes.SystemExceptionType;
        var first = new LocalVariable("first", new Register(null, "first"), exception);
        var second = new LocalVariable("second", new Register(null, "second"), exception);
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(exception, exception.DeclaringAssembly));
        var result = new LocalVariable("result", new Register(null, "result"));
        var slot = exception.Methods.Single(m => m.Name == "get_Message").Definition!.slot;
        var pointerSize = _app.Binary.PointerSizeBytes;
        var call = new Instruction(1, OpCode.IndirectCall,
            new MemoryOperand(klass, addend: (pointerSize == 8 ? 0x138 : 0xC0) + slot * 2 * pointerSize), result, second);
        var context = new InjectedMethodAnalysisContext(exception, "Run", _app.SystemTypes.SystemStringType, MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, klass, constant ? exception : new MemoryOperand(first)),
                call, new Instruction(2, OpCode.Return, result),
            ]),
        };
        Assert.That(MetadataResolver.ResolveVirtualCalls(context), Is.False);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IndirectCall));
    }

    [Test]
    public void ExactCallReturnTypeOverridesABroadObjectConstraintAndConverges()
    {
        var source = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Source", _app.SystemTypes.SystemStringType,
            MethodAttributes.Static, []);
        var result = new LocalVariable("result", new Register(null, "rax"));
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Run", _app.SystemTypes.SystemObjectType,
            MethodAttributes.Static, [])
        {
            ParameterLocals = [], Locals = [result],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Call, source, result), new Instruction(1, OpCode.Return, result),
            ]),
        };
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [TestCase("value")]
    [TestCase("address")]
    [TestCase("reference")]
    public void ValueTypeVirtualCallsUseTheOriginalReceiverStorage(string form)
    {
        var integer = _app.SystemTypes.SystemInt32Type;
        var receiverType = form == "reference" ? new ByRefTypeAnalysisContext(integer) : integer;
        var receiver = new LocalVariable("value", new Register(null, "rcx"), receiverType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), _app.SystemTypes.SystemStringType);
        var objectToString = _app.SystemTypes.SystemObjectType.Methods.Single(m => m.Name == "ToString" && m.Parameters.Count == 0);
        var call = new Instruction(0, OpCode.Call, objectToString, result, form == "address" ? new AddressOf(receiver) : receiver)
        {
            IsVirtualCall = true,
        };
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Run", _app.SystemTypes.SystemStringType,
            MethodAttributes.Public | MethodAttributes.Static, [receiverType])
        {
            ParameterLocals = [receiver], Locals = [receiver, result],
            ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]),
        };
        foreach (var method in Compile(context))
            foreach (var number in new[] { int.MinValue, -1, 0, 1, int.MaxValue })
                Assert.That(method.Invoke(null, [number]), Is.EqualTo(number.ToString()));
    }

    private (MethodAnalysisContext Context, Instruction Load, Instruction Call) DynamicContext()
    {
        var obj = new LocalVariable("obj", new Register(null, "rcx"), _app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var klass = new LocalVariable("klass", new Register(null, "rdx"));
        var copy = new LocalVariable("copy", new Register(null, "r8"));
        var byval = new LocalVariable("byval", new Register(null, "r9"));
        var result = new LocalVariable("result", new Register(null, "rax"));
        var load = new Instruction(0, OpCode.Move, klass, new MemoryOperand(obj));
        var call = new Instruction(3, OpCode.Call, new StringLiteral(nameof(BaseKeyFunctionAddresses.il2cpp_vm_reflection_get_type_object)), result, byval);
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Run", _app.SystemTypes.SystemTypeType,
            MethodAttributes.Public | MethodAttributes.Static, [_app.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [obj], Locals = [obj, klass, copy, byval, result],
            ControlFlowGraph = new ISILControlFlowGraph([
                load, new Instruction(1, OpCode.Move, copy, klass),
                new Instruction(2, OpCode.Add, byval, copy, Imm(4 * _app.Binary.PointerSizeBytes)),
                call, new Instruction(4, OpCode.Return, result),
            ]),
        };
        return (context, load, call);
    }

    private static MethodInfo[] Compile(MethodAnalysisContext context)
    {
        var assembly = new AssemblyDefinition("TypeRecovery" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "TypeRecovery", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), context.Parameters.Select(p => p.ParameterType.ToTypeSignature())));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var il = new MemoryStream();
        assembly.WriteManifest(il);
        var bytes = il.ToArray();
        var direct = Assembly.Load(bytes).GetType("Tests.TypeRecovery")!.GetMethod("Run")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("TypeSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream();
        var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics));
        return [direct, Assembly.Load(output.ToArray()).GetType("Tests.TypeRecovery")!.GetMethod("Run")!];
    }

    private static void AssertNullFault(MethodInfo method)
    {
        var failure = Assert.Throws<TargetInvocationException>(() => method.Invoke(null, [null]));
        Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
    }

    private sealed class DerivedException : Exception
    {
        public override string Message => "runtime override";
    }
}
