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
using Cpp2IL.Core.Utils.AsmResolver;
using ReflectionFieldAttributes = System.Reflection.FieldAttributes;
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

    [Test]
    public void FloatComparison_WidensOnlyIntegerSide()
    {
        var appContext = Cpp2IlApi.CurrentAppContext!;
        var (caller, callerDef, module) = CreateCallerMethod(appContext, "CompareFloatToInt");

        var floatLocal = new LocalVariable("f", new Register(null, "f"), appContext.SystemTypes.SystemSingleType);
        var uintLocal = new LocalVariable("u", new Register(null, "u"), appContext.SystemTypes.SystemUInt32Type);
        var floatLocal2 = new LocalVariable("f2", new Register(null, "f2"), appContext.SystemTypes.SystemSingleType);
        var untypedLocal = new LocalVariable("o", new Register(null, "o"));
        var res = new LocalVariable("r", new Register(null, "r"), appContext.SystemTypes.SystemBooleanType);

        var intField = new InjectedFieldAnalysisContext("count", appContext.SystemTypes.SystemInt32Type,
            ReflectionFieldAttributes.Public, appContext.SystemTypes.SystemObjectType);
        intField.PutExtraData("AsmResolverField", new FieldDefinition("count", FieldAttributes.Public, module.CorLibTypeFactory.Int32));

        var instructions = new List<Instruction>
        {
            new(0, OpCode.CheckLess, res, floatLocal, Imm(0)),
            new(1, OpCode.CheckGreater, res, new FloatLiteral(1.5f), new FieldReference(intField, untypedLocal, 0)),
            new(2, OpCode.CheckEqual, res, floatLocal, uintLocal),
            new(3, OpCode.CheckLess, res, floatLocal, floatLocal2),
            new(4, OpCode.CheckEqual, res, floatLocal, untypedLocal),
            new(5, OpCode.Return),
        };

        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        caller.Locals = [floatLocal, uintLocal, floatLocal2, untypedLocal, res];
        caller.ParameterLocals = [];
        caller.AnalysisWarnings = [];

        IlGenerator.GenerateIl(caller, callerDef);
        var il = callerDef.CilMethodBody!.Instructions.ToList();

        Assert.That(il.Count(i => i.OpCode == CilOpCodes.Conv_R4), Is.EqualTo(3), "integer operands must round to the compared Single precision");
        Assert.That(il.Count(i => i.OpCode == CilOpCodes.Conv_R_Un), Is.EqualTo(1), "unsigned int comparison should emit conv.r.un");

        var firstClt = il.FindIndex(i => i.OpCode == CilOpCodes.Clt);
        Assert.That(firstClt, Is.GreaterThanOrEqualTo(3));
        Assert.That(il[firstClt - 1].OpCode, Is.EqualTo(CilOpCodes.Conv_R4));
        Assert.That(il[firstClt - 3].OpCode, Is.Not.EqualTo(CilOpCodes.Conv_R4), "float side must not get a redundant conv.r4");
    }

    [Test]
    public void NumericOpWithStringLiteral_RejectsUnrecoveredOperand()
    {
        var appContext = Cpp2IlApi.CurrentAppContext!;
        var (caller, callerDef, _) = CreateCallerMethod(appContext, "OrWithString");

        var res = new LocalVariable("r", new Register(null, "r"), appContext.SystemTypes.SystemInt32Type);
        var eq = new LocalVariable("eq", new Register(null, "eq"), appContext.SystemTypes.SystemBooleanType);
        var obj = new LocalVariable("o", new Register(null, "o"), appContext.SystemTypes.SystemObjectType);

        var instructions = new List<Instruction>
        {
            new(0, OpCode.Or, res, Str("bogus"), Imm(0x16090000)),
            new(1, OpCode.CheckEqual, eq, obj, Str("ok")),
            new(2, OpCode.Return),
        };

        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        caller.Locals = [res, eq, obj];
        caller.ParameterLocals = [];
        caller.AnalysisWarnings = [];

        var error = Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(caller, callerDef));
        Assert.That(error!.Message, Does.Contain("invalid string literal"));

        caller.ControlFlowGraph = new ISILControlFlowGraph([instructions[1], instructions[2]]);
        IlGenerator.GenerateIl(caller, callerDef);
        Assert.That(callerDef.CilMethodBody!.Instructions.Any(i => i.OpCode == CilOpCodes.Ldstr && Equals(i.Operand, "ok")),
            Is.True, "string equality comparison must still emit ldstr");
    }

    private static (InjectedMethodAnalysisContext Caller, MethodDefinition MethodDef, ModuleDefinition Module) CreateCallerMethod(
        ApplicationAnalysisContext appContext, string name)
    {
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var typeDef = new TypeDefinition("Cpp2IL.Core.Tests", $"{name}Type", TypeAttributes.Class | TypeAttributes.Public);
        module.TopLevelTypes.Add(typeDef);

        void AttachCoreType(TypeAnalysisContext ctx, string typeName, bool isValueType)
        {
            var baseRef = isValueType ? module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType") : null;
            var td = new TypeDefinition("System", typeName, TypeAttributes.Public, baseRef);
            module.TopLevelTypes.Add(td);
            ctx.PutExtraData("AsmResolverType", td);
        }

        AttachCoreType(appContext.SystemTypes.SystemObjectType, "Object", false);
        AttachCoreType(appContext.SystemTypes.SystemBooleanType, "Boolean", true);
        AttachCoreType(appContext.SystemTypes.SystemSingleType, "Single", true);
        AttachCoreType(appContext.SystemTypes.SystemInt32Type, "Int32", true);
        AttachCoreType(appContext.SystemTypes.SystemUInt32Type, "UInt32", true);

        var caller = new InjectedMethodAnalysisContext(
            appContext.SystemTypes.SystemObjectType,
            name,
            appContext.SystemTypes.SystemVoidType,
            ReflectionMethodAttributes.Public | ReflectionMethodAttributes.Static,
            []);

        var methodDef = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        typeDef.Methods.Add(methodDef);
        return (caller, methodDef, module);
    }
}
