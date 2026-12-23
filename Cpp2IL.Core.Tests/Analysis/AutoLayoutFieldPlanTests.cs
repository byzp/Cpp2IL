using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class AutoLayoutFieldPlanTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [Test]
    public void ProvesMultiFieldAutoLayoutScalarPlanAndRejectsRawPunning()
    {
        var mscorlib = app.AssembliesByName["mscorlib"];
        var valueType = mscorlib.GetTypeByFullName("System.ValueType")!;

        var boolInt = new InjectedTypeAnalysisContext(mscorlib, "Tests", "BoolIntPair", valueType,
            TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.AutoLayout);
        boolInt.Fields.Add(new InjectedFieldAnalysisContext("Item1", app.SystemTypes.SystemBooleanType, FieldAttributes.Public, boolInt, 0));
        boolInt.Fields.Add(new InjectedFieldAnalysisContext("Item2", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, boolInt, 4));

        Assert.That(NativeScalarValueLayout.RegisterWidth(boolInt), Is.Null, "Multi-field AutoLayout must never use raw ldobj punning");
        Assert.That(NativeScalarValueLayout.MemoryWidth(boolInt), Is.Null, "Multi-field AutoLayout must never use raw ldobj punning");

        Assert.That(NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(boolInt, false, out var plan), Is.True);
        Assert.That(plan.SizeBytes, Is.EqualTo(8));
        Assert.That(plan.Fields.Length, Is.EqualTo(2));
        Assert.That(plan.Fields[0].NativeOffset, Is.EqualTo(0));
        Assert.That(plan.Fields[0].WidthBytes, Is.EqualTo(1));
        Assert.That(plan.Fields[1].NativeOffset, Is.EqualTo(4));
        Assert.That(plan.Fields[1].WidthBytes, Is.EqualTo(4));
        Assert.That(plan.DefinedBytes, Is.EqualTo(new[] { true, false, false, false, true, true, true, true }));
        Assert.That(NativeScalarValueLayout.AbiRegisterWidth(boolInt), Is.EqualTo(64));

        // Reference-bearing AutoLayout struct must be rejected.
        var strInt = new InjectedTypeAnalysisContext(mscorlib, "Tests", "StrIntPair", valueType,
            TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.AutoLayout);
        strInt.Fields.Add(new InjectedFieldAnalysisContext("Item1", app.SystemTypes.SystemStringType, FieldAttributes.Public, strInt, 0));
        strInt.Fields.Add(new InjectedFieldAnalysisContext("Item2", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, strInt, 8));
        Assert.That(NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(strInt, false, out _), Is.False);

        // SequentialLayout struct (Vector2) must NOT match AutoLayoutFieldPlan.
        var vec2 = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector2")!;
        Assert.That(NativeScalarValueLayout.TryGetAutoLayoutFieldPlan(vec2, false, out _), Is.False);
    }

    [Test]
    public void FieldByFieldMarshalingRoundTripsAutoLayoutStructOnClr()
    {
        var mscorlib = app.AssembliesByName["mscorlib"];
        var valueType = mscorlib.GetTypeByFullName("System.ValueType")!;
        var pairType = new InjectedTypeAnalysisContext(mscorlib, "Tests", "AutoPair", valueType,
            TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.AutoLayout);
        pairType.Fields.Add(new InjectedFieldAnalysisContext("Flag", app.SystemTypes.SystemBooleanType, FieldAttributes.Public, pairType, 0));
        pairType.Fields.Add(new InjectedFieldAnalysisContext("Number", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, pairType, 4));

        var assembly = new AssemblyDefinition("AutoLayoutMarshal" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("AutoLayoutMarshal.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);

        var emittedStruct = new TypeDefinition("Tests", "AutoPair",
            A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.AutoLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(emittedStruct);
        pairType.PutExtraData("AsmResolverType", emittedStruct);

        var fFlag = new FieldDefinition("Flag", A.FieldAttributes.Public, module.CorLibTypeFactory.Boolean);
        var fNum = new FieldDefinition("Number", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        emittedStruct.Fields.Add(fFlag);
        emittedStruct.Fields.Add(fNum);
        pairType.Fields[0].PutExtraData("AsmResolverField", fFlag);
        pairType.Fields[1].PutExtraData("AsmResolverField", fNum);

        // Native x64: sub rsp, 28h; mov [rsp+20h], cl; mov [rsp+24h], edx; mov rax, [rsp+20h]; add rsp, 28h; ret
        var code = Convert.FromHexString("4883EC28884C242089542424488B4424204883C428C3");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "MakePair", pairType,
            MethodAttributes.Public | MethodAttributes.Static,
            [app.SystemTypes.SystemBooleanType, app.SystemTypes.SystemInt32Type])
        {
            RawBytes = new BinarySlice(code),
        };
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(code));
        var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)code.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context);
        LocalVariables.CreateAll(context);
        IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context);
        DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context);
        IntegerStorageRecovery.Run(context);
        DeadCodeEliminator.Run(context);
        SsaForm.Remove(context);
        CopyCoalescer.Run(context);
        Simplifier.Simplify(context);

        var owner = new TypeDefinition("Tests", "Runner", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var makeMethod = new MethodDefinition("MakePair", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(emittedStruct.ToTypeSignature(), [module.CorLibTypeFactory.Boolean, module.CorLibTypeFactory.Int32]));
        owner.Methods.Add(makeMethod);
        IlGenerator.GenerateIl(context, makeMethod);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);

        using var ms = new MemoryStream();
        assembly.WriteManifest(ms);
        var loaded = Assembly.Load(ms.ToArray());
        var run = loaded.GetType("Tests.Runner")!.GetMethod("MakePair")!;
        var pairClrType = loaded.GetType("Tests.AutoPair")!;
        var flagField = pairClrType.GetField("Flag")!;
        var numField = pairClrType.GetField("Number")!;

        foreach (var (flag, num) in new[] { (false, 0), (true, 42), (true, -123456), (false, int.MaxValue), (true, int.MinValue) })
        {
            var res = run.Invoke(null, [flag, num])!;
            Assert.That(flagField.GetValue(res), Is.EqualTo(flag));
            Assert.That(numField.GetValue(res), Is.EqualTo(num));
        }
    }
}
