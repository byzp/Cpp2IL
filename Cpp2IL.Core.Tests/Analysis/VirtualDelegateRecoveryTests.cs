using System;
using System.Collections.Generic;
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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class VirtualDelegateRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [Test]
    public void VirtualDelegateLdvirtftnDispatchesToDerivedOverrideAndThrowsOnNullTarget()
    {
        var corlib = app.AssembliesByName["mscorlib"];
        var multicast = corlib.GetTypeByFullName("System.MulticastDelegate")!;
        var delType = new InjectedTypeAnalysisContext(corlib, "Tests", "IntGetter", multicast, TypeAttributes.Public | TypeAttributes.Sealed);
        var baseType = new InjectedTypeAnalysisContext(corlib, "Tests", "BaseNode", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var derivedType = new InjectedTypeAnalysisContext(corlib, "Tests", "DerivedNode", baseType, TypeAttributes.Public);

        var delCtor = delType.InjectMethodContext(".ctor", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
            app.SystemTypes.SystemObjectType, app.SystemTypes.SystemIntPtrType);
        var baseMethod = baseType.InjectMethodContext("Get", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot);

        var assembly = new AssemblyDefinition("VirtDelTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);

        var delDef = new TypeDefinition("Tests", "IntGetter", A.TypeAttributes.Public | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "MulticastDelegate"));
        var delCtorDef = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Object, module.CorLibTypeFactory.IntPtr]))
            { ImplAttributes = A.MethodImplAttributes.Runtime | A.MethodImplAttributes.Managed };
        var delInvokeDef = new MethodDefinition("Invoke", A.MethodAttributes.Public | A.MethodAttributes.Virtual | A.MethodAttributes.NewSlot | A.MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32))
            { ImplAttributes = A.MethodImplAttributes.Runtime | A.MethodImplAttributes.Managed };
        delDef.Methods.Add(delCtorDef);
        delDef.Methods.Add(delInvokeDef);
        module.TopLevelTypes.Add(delDef);
        delType.PutExtraData("AsmResolverType", delDef);
        delCtor.PutExtraData("AsmResolverMethod", delCtorDef);

        var baseDef = new TypeDefinition("Tests", "BaseNode", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var baseCtor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        baseCtor.CilMethodBody = new CilMethodBody();
        baseCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        baseCtor.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        baseCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var baseGet = new MethodDefinition("Get", A.MethodAttributes.Public | A.MethodAttributes.Virtual | A.MethodAttributes.NewSlot | A.MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32));
        baseGet.CilMethodBody = new CilMethodBody();
        baseGet.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 11);
        baseGet.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        baseDef.Methods.Add(baseCtor);
        baseDef.Methods.Add(baseGet);
        module.TopLevelTypes.Add(baseDef);
        baseType.PutExtraData("AsmResolverType", baseDef);
        baseMethod.PutExtraData("AsmResolverMethod", baseGet);

        var derivedDef = new TypeDefinition("Tests", "DerivedNode", A.TypeAttributes.Public, baseDef);
        var derivedCtor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        derivedCtor.CilMethodBody = new CilMethodBody();
        derivedCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        derivedCtor.CilMethodBody.Instructions.Add(CilOpCodes.Call, baseCtor);
        derivedCtor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var derivedGet = new MethodDefinition("Get", A.MethodAttributes.Public | A.MethodAttributes.Virtual | A.MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32));
        derivedGet.CilMethodBody = new CilMethodBody();
        derivedGet.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 99);
        derivedGet.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        derivedDef.Methods.Add(derivedCtor);
        derivedDef.Methods.Add(derivedGet);
        module.TopLevelTypes.Add(derivedDef);

        var runnerDef = new TypeDefinition("Tests", "Runner", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(runnerDef);

        var targetParam = new LocalVariable("node", new Register(null, "rcx"), baseType) { ParameterIndex = 0 };
        var delLocal = new LocalVariable("del", new Register(null, "rax"), delType);
        var ctorCall = new Instruction(2, OpCode.CallVoid, delCtor, delLocal, targetParam,
            new RuntimeMethodInfoAnalysisContext(baseMethod, corlib)) { IsVirtualDelegateMethod = true };
        var ctx = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Make", delType,
            MethodAttributes.Public | MethodAttributes.Static, [baseType])
        {
            ParameterLocals = [targetParam],
            Locals = [targetParam, delLocal],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Newobj, delLocal, delType),
                new Instruction(1, OpCode.NullCheck, targetParam),
                ctorCall,
                new Instruction(3, OpCode.Return, delLocal),
            ]),
        };

        var makeDef = new MethodDefinition("Make", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(delDef.ToTypeSignature(), [baseDef.ToTypeSignature()]));
        runnerDef.Methods.Add(makeDef);
        IlGenerator.GenerateIl(ctx, makeDef);
        Assert.That(ctx.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(makeDef.CilMethodBody!.Instructions.Any(i => i.OpCode == CilOpCodes.Ldvirtftn), Is.True);

        using var ms = new MemoryStream();
        assembly.WriteManifest(ms);
        var loaded = Assembly.Load(ms.ToArray());
        var make = loaded.GetType("Tests.Runner")!.GetMethod("Make")!;
        var baseInst = Activator.CreateInstance(loaded.GetType("Tests.BaseNode")!)!;
        var derivedInst = Activator.CreateInstance(loaded.GetType("Tests.DerivedNode")!)!;
        var invoke = loaded.GetType("Tests.IntGetter")!.GetMethod("Invoke")!;

        Assert.That(invoke.Invoke(make.Invoke(null, [baseInst]), null), Is.EqualTo(11));
        Assert.That(invoke.Invoke(make.Invoke(null, [derivedInst]), null), Is.EqualTo(99));
        var nre = Assert.Throws<TargetInvocationException>(() => make.Invoke(null, [null]));
        Assert.That(nre!.InnerException, Is.InstanceOf<NullReferenceException>());
    }
}
