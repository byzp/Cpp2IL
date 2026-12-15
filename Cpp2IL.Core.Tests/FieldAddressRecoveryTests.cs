using System;
using System.IO;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests;

public class FieldAddressRecoveryTests
{
    [TestCase(false, 42)]
    [TestCase(true, 8)]
    public void FieldAddressPreservesStoresAndRefCalls(bool callHelper, int expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Holder",
            app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var field = owner.InjectFieldContext("Value", app.SystemTypes.SystemInt32Type, System.Reflection.FieldAttributes.Public);
        field.Offset = 16;
        var ctx = owner.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, owner, app.SystemTypes.SystemInt32Type);
        var helper = owner.InjectMethodContext("Increment", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        var instance = new LocalVariable("_", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var value = new LocalVariable("_", new Register(null, "rdx"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 1 };
        var address = new LocalVariable("address", new Register(null, "rax"));
        ctx.ParameterLocals = [instance, value];
        ctx.Locals = [instance, value, address];
        ctx.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Add, address, instance, Imm(16L)),
            callHelper ? new Instruction(1, OpCode.CallVoid, helper, address)
                : new Instruction(1, OpCode.Move, new MemoryOperand(address, null, 0), value),
            new Instruction(2, OpCode.Return, new MemoryOperand(instance, null, 16)),
        ]);
        MetadataResolver.ResolveFieldOffsets(ctx);
        DeadCodeEliminator.Run(ctx);

        var assembly = new AssemblyDefinition("FieldAddressTest" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var managedType = new TypeDefinition("Tests", "Holder", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(managedType);
        owner.PutExtraData("AsmResolverType", managedType);
        var managedField = new FieldDefinition("Value", FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        managedType.Fields.Add(managedField);
        field.PutExtraData("AsmResolverField", managedField);
        var helperDef = new MethodDefinition("Increment", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32.MakeByReferenceType()]));
        managedType.Methods.Add(helperDef);
        helper.PutExtraData("AsmResolverMethod", helperDef);
        helperDef.CilMethodBody = new CilMethodBody();
        helperDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        helperDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        helperDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldind_I4);
        helperDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_1);
        helperDef.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        helperDef.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I4);
        helperDef.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [managedType.ToTypeSignature(), module.CorLibTypeFactory.Int32]));
        managedType.Methods.Add(run);
        IlGenerator.GenerateIl(ctx, run);
        using var stream = new MemoryStream();
        assembly.WriteManifest(stream);
        var loadedType = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Tests.Holder")!;
        var obj = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loadedType);
        loadedType.GetField("Value")!.SetValue(obj, 7);
        Assert.That(loadedType.GetMethod("Run")!.Invoke(null, [obj, 42]), Is.EqualTo(expected));
        Assert.That(loadedType.GetField("Value")!.GetValue(obj), Is.EqualTo(expected));
    }
}
