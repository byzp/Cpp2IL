using System;
using System.Collections.Generic;
using System.Linq;
using System.IO;
using Assembly = System.Reflection.Assembly;
using TargetInvocationException = System.Reflection.TargetInvocationException;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using ReflectionMethodAttributes = System.Reflection.MethodAttributes;

namespace Cpp2IL.Core.Tests;

public class IlGeneratorTests
{
    [TestCase(0, 42)]
    [TestCase(1, 17)]
    public void InstanceParametersExcludeImplicitThis(int parameterIndex, int expected)
    {
        var app = Cpp2IlApi.CurrentAppContext!;
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Arguments",
            app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var value = new LocalVariable("_", new Register(null, parameterIndex == 0 ? "rdx" : "r8")) { ParameterIndex = parameterIndex };
        var context = new InjectedMethodAnalysisContext(owner, "Run", app.SystemTypes.SystemInt32Type, ReflectionMethodAttributes.Public,
            [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt32Type])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return, value)]),
            Locals = [value], ParameterLocals = [value],
        };
        var assembly = new AssemblyDefinition("InstanceArgumentsTest" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Arguments", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", MethodAttributes.Public,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream();
        assembly.WriteManifest(output);
        var loadedType = Assembly.Load(output.ToArray()).GetType("Tests.Arguments")!;
        var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loadedType);
        Assert.That(loadedType.GetMethod("Run")!.Invoke(instance, [42, 17]), Is.EqualTo(expected));
    }

    [TestCase(true)]
    [TestCase(false)]
    public void TypeMetadataReturnsHandleOrTypeAccordingToSignature(bool returnsHandle)
    {
        var app = Cpp2IlApi.CurrentAppContext!;
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "TokenOwner",
            app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var returnType = app.AssembliesByName["mscorlib"].GetTypeByFullName(returnsHandle ? "System.RuntimeTypeHandle" : "System.Type")!;
        var context = new InjectedMethodAnalysisContext(owner, "Run", returnType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return, owner)]),
        };
        var assembly = new AssemblyDefinition("TypeHandleTest" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "TokenOwner", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        owner.PutExtraData("AsmResolverType", type);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", returnType.Name).ToTypeSignature(returnsHandle)));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream();
        assembly.WriteManifest(output);
        var loadedType = Assembly.Load(output.ToArray()).GetType("Tests.TokenOwner")!;
        var result = loadedType.GetMethod("Run")!.Invoke(null, null);
        Assert.That(result, Is.EqualTo(returnsHandle ? (object)loadedType.TypeHandle : loadedType));
    }

    [Test]
    public void RecoveredConstantReturnHasExecutableStackHeader()
    {
        var result = GenerateAndInvoke("ReturnsSeven", false, [new Instruction(0, OpCode.Return, Imm(7))]);
        Assert.That(result, Is.EqualTo(7));
    }

    [Test]
    public void UnresolvedIndirectJumpTerminatesWithAnException()
    {
        var exception = Assert.Throws<TargetInvocationException>(() =>
            GenerateAndInvoke("UnresolvedJump", true, [new Instruction(0, OpCode.IndirectJump, Imm(0))]));
        Assert.That(exception!.InnerException, Is.TypeOf<NullReferenceException>(),
            "unresolved control flow must terminate explicitly instead of producing invalid CIL");
    }

    private static object? GenerateAndInvoke(string name, bool returnsVoid, List<Instruction> instructions)
    {
        var app = Cpp2IlApi.CurrentAppContext!;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, name,
            returnsVoid ? app.SystemTypes.SystemVoidType : app.SystemTypes.SystemInt32Type,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph(instructions),
        };
        var assembly = new AssemblyDefinition("RecoveredIlTest" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Recovered", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public,
            module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var method = new MethodDefinition(name,
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(returnsVoid ? module.CorLibTypeFactory.Void : module.CorLibTypeFactory.Int32));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        using var stream = new MemoryStream();
        assembly.WriteManifest(stream);
        var loaded = Assembly.Load(stream.ToArray());
        return loaded.GetType("Tests.Recovered")!.GetMethod(name)!.Invoke(null, null);
    }

    [SetUp]
    public void Setup()
    {
        Cpp2IlApi.ResetInternalState();
        TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void StaticCall_DoesNotLoadMethodInfoOperand()
    {
        var appContext = Cpp2IlApi.CurrentAppContext!;
        var systemObject = appContext.SystemTypes.SystemObjectType;
        var systemVoid = appContext.SystemTypes.SystemVoidType;
        var systemInt = appContext.SystemTypes.SystemInt32Type;

        var callerContext = new InjectedMethodAnalysisContext(
            systemObject,
            "Caller",
            systemVoid,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static,
            []);

        var targetContext = new InjectedMethodAnalysisContext(
            systemObject,
            "TargetStatic",
            systemVoid,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static,
            [systemInt, systemInt]);

        var x = new LocalVariable("x", new Register(null, "x"));
        var y = new LocalVariable("y", new Register(null, "y"));

        var instructions = new List<Instruction>
        {
            
            new(0, OpCode.Move, x, Imm(5)),
            new(1, OpCode.Move, y, Imm(10)),
            // Operand layout: target, arg0, arg1, trailing-non-parameter.
            new(2, OpCode.CallVoid, targetContext, x, y, Imm(999)),
            new(3, OpCode.Return),
        };

        callerContext.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        callerContext.Locals = [x, y];
        callerContext.ParameterLocals = [];
        callerContext.AnalysisWarnings = [];

        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var typeDef = new TypeDefinition("Cpp2IL.Core.Tests", "IlGeneratorTestType", TypeAttributes.Class | TypeAttributes.Public);
        module.TopLevelTypes.Add(typeDef);

        var callerMethodDef = new MethodDefinition("Caller", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        typeDef.Methods.Add(callerMethodDef);

        var targetMethodDef = new MethodDefinition("TargetStatic", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
        typeDef.Methods.Add(targetMethodDef);
        targetContext.PutExtraData("AsmResolverMethod", targetMethodDef);

        IlGenerator.GenerateIl(callerContext, callerMethodDef);

        var il = callerMethodDef.CilMethodBody!.Instructions;

        Assert.That(il.Any(i => i.OpCode == CilOpCodes.Call), Is.True, "expected generated method to contain a call");
        Assert.That(il.Any(i => i.Operand is int intOperand && intOperand == 999), Is.False,
            "trailing non-parameter operand must not be emitted as a call argument");
        Assert.That(il.Count(i => i.OpCode == CilOpCodes.Ldloc), Is.EqualTo(2),
            "expected exactly two Ldloc instructions for the two parameters of the target method");
    }
}
