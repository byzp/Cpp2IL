using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeOrdinarySharedCallRecoveryTests
{
    private static readonly string[] Raw = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];

    [TestCase(2)]
    [TestCase(3)]
    public void OrdinaryBaseConstructorsKeepAllNativeReferenceWritesThroughIlAndUnchangedCSharp(int arity)
    {
        RequireNative();
        var hex = "488951104c894118" + (arity == 3 ? "4c894920" : "") + "c3";
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
        using var dispatch = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("4989ca498b0a498b52084d8b42104d8b4a18498b4220ffe0"));
        var fixture = Fixture(arity, (ulong)cpu.CodeAddress);
        var inputs = Inputs(hex, fixture.Target.UnderlyingPointer);
        var resolved = arity == 2 ? MetadataResolver.ResolveAmbiguousCalls(fixture.Caller, inputs)
            : NativeOrdinarySharedCallRecovery.TryResolve(fixture.Caller, fixture.Call, fixture.Candidates, inputs, StackProof(hex));
        Assert.That(resolved, Is.True); Assert.That(fixture.Call.Operands[0], Is.SameAs(fixture.Target));
        Assert.That(fixture.Call.NativeArgumentRegisters, Is.Null); Assert.That(fixture.Call.NativeStackArgumentOffsets, Is.Null);
        CallArgumentTrimmer.Run(fixture.Caller);
        Assert.That(fixture.Call.Operands.Count, Is.EqualTo(2 + arity));
        var image = EmitConstructor(fixture, arity);
        var native = Marshal.GetDelegateForFunctionPointer<Dispatch>(dispatch.Address);
        long* storage = stackalloc long[5]; long* arguments = stackalloc long[5];
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var assembly = R.Assembly.Load(bytes); var type = assembly.GetType("Tests.Derived")!;
            foreach (var values in new object?[][] { [null, null, null], [new object(), "text", new object()], ["same", "same", "same"] })
            {
                var handles = values.Select(value => value == null ? default : GCHandle.Alloc(value)).ToArray();
                try
                {
                    for (var index = 0; index < 5; index++) storage[index] = 0;
                    arguments[0] = (long)storage;
                    for (var index = 0; index < 3; index++) arguments[index + 1] = handles[index].IsAllocated ? GCHandle.ToIntPtr(handles[index]).ToInt64() : 0;
                    arguments[4] = (long)cpu.CodeAddress;
                    native(arguments);
                    var recovered = Activator.CreateInstance(type, values.Take(arity).ToArray())!;
                    for (var index = 0; index < arity; index++)
                    {
                        Assert.That(storage[index + 2], Is.EqualTo(arguments[index + 1]));
                        Assert.That(ReferenceEquals(type.GetField("Value" + index)!.GetValue(recovered), values[index]), Is.True);
                    }
                }
                finally { foreach (var handle in handles) if (handle.IsAllocated) handle.Free(); }
            }
        }
    }

    [Test]
    public void MixedFloatingAndIntegerInputsKeepOverflowAndReferenceEffectsThroughRecompilation()
    {
        RequireNative(); const string hex = "f2480f2cc24801d0488941104c894918c3";
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(hex));
        using var dispatch = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("4989ca498b0a498b5208f2410f1052104d8b4a18498b4220ffe0"));
        var fixture = Fixture(3, (ulong)cpu.CodeAddress); var app = fixture.App;
        var target = new NativeMethod(fixture.Base, fixture.Target.UnderlyingPointer, "Apply", app.SystemTypes.SystemInt64Type,
            [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemDoubleType, app.SystemTypes.SystemObjectType]);
        var caller = new InjectedMethodAnalysisContext(fixture.Base, "Run", app.SystemTypes.SystemInt64Type, R.MethodAttributes.Public | R.MethodAttributes.Static,
            [fixture.Base, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemDoubleType, app.SystemTypes.SystemObjectType]);
        var parameters = caller.Parameters.Select((parameter, index) => new LocalVariable("value" + index,
            new Register(null, new[] { "rcx", "rdx", "xmm2", "r9" }[index]), parameter.ParameterType) { ParameterIndex = index }).ToArray();
        var result = new LocalVariable("result", new Register(null, "rax"), caller.ReturnType);
        var call = new Instruction(0, OpCode.Call, new Immediate(unchecked((long)target.UnderlyingPointer)), result);
        call.AddOperands([parameters[0], parameters[1], new Immediate(99), parameters[3], new DoubleLiteral(77), new DoubleLiteral(88), parameters[2], new DoubleLiteral(99)]);
        call.NativeArgumentRegisters = Raw.ToList(); caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]);
        Assert.That(NativeOrdinarySharedCallRecovery.TryResolve(caller, call, [fixture.Generic, target], Inputs(hex, target.UnderlyingPointer), StackProof(hex)), Is.True);
        Assert.That(call.Operands.Skip(2), Is.EqualTo(parameters)); CallArgumentTrimmer.Run(caller);
        var image = EmitCounter(fixture.Base, caller, target); var native = Marshal.GetDelegateForFunctionPointer<Dispatch>(dispatch.Address);
        long* storage = stackalloc long[4]; long* arguments = stackalloc long[5];
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var type = R.Assembly.Load(bytes).GetType("Tests.Base")!; var run = type.GetMethod("Run")!;
            foreach (var integer in new[] { long.MinValue, -1L, 0, long.MaxValue })
            foreach (var number in new[] { -7.9, 0, 13.1 })
            foreach (var value in new object?[] { null, new object(), "identity" })
            {
                var receiver = Activator.CreateInstance(type)!; var handle = value == null ? default : GCHandle.Alloc(value);
                try
                {
                    arguments[0] = (long)storage; arguments[1] = integer; arguments[2] = BitConverter.DoubleToInt64Bits(number);
                    arguments[3] = handle.IsAllocated ? GCHandle.ToIntPtr(handle).ToInt64() : 0; arguments[4] = (long)cpu.CodeAddress;
                    var expected = native(arguments);
                    Assert.That(run.Invoke(null, [receiver, integer, number, value]), Is.EqualTo(expected));
                    Assert.That(type.GetField("Count")!.GetValue(receiver), Is.EqualTo(storage[2]));
                    Assert.That(ReferenceEquals(type.GetField("Value")!.GetValue(receiver), value), Is.True);
                    Assert.That(storage[3], Is.EqualTo(arguments[3]));
                }
                finally { if (handle.IsAllocated) handle.Free(); }
            }
            var failure = Assert.Throws<R.TargetInvocationException>(() => run.Invoke(null, [null, 1L, 0.0, null]));
            Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
        }
    }

    [TestCase("unknown receiver")]
    [TestCase("unrelated receiver")]
    [TestCase("related generic")]
    [TestCase("ambiguous ordinary")]
    [TestCase("wrong argument")]
    [TestCase("wrong metadata")]
    [TestCase("unproven metadata copy")]
    [TestCase("metadata read")]
    [TestCase("stack metadata read")]
    [TestCase("missing ordinary stack input")]
    [TestCase("wrong identity")]
    [TestCase("incomplete raw layout")]
    [TestCase("virtual call")]
    [TestCase("return buffer")]
    [TestCase("nonreturning")]
    public void UnprovenOrdinaryCallsKeepTheirCompleteRawOperands(string mismatch)
    {
        var arity = mismatch is "stack metadata read" or "missing ordinary stack input" ? mismatch == "stack metadata read" ? 3 : 4 : 1;
        var fixture = Fixture(arity, 0x1000); const string normal = "48895110c3";
        var hex = mismatch == "metadata read" ? "4c89c0c3" : mismatch == "stack metadata read" ? "488b442428c3" : normal;
        switch (mismatch)
        {
            case "unknown receiver": ((LocalVariable)fixture.Call.Operands[1]).Type = null; break;
            case "unrelated receiver": ((LocalVariable)fixture.Call.Operands[1]).Type = fixture.App.SystemTypes.SystemObjectType; break;
            case "related generic":
                fixture.Generic.BaseMethodContext.OverrideAttributes = R.MethodAttributes.Public;
                ((LocalVariable)fixture.Call.Operands[1]).Type = fixture.Generic.DeclaringType;
                fixture.Candidates.Add(new NativeMethod(fixture.Generic.DeclaringType!, 0x1000, "Other", fixture.App.SystemTypes.SystemVoidType, [fixture.App.SystemTypes.SystemObjectType])); break;
            case "ambiguous ordinary": fixture.Candidates.Add(new NativeMethod(fixture.Base, 0x1000, ".ctor", fixture.App.SystemTypes.SystemVoidType, [fixture.App.SystemTypes.SystemStringType])); break;
            case "wrong argument": fixture.Call.SetOperand(2, new Immediate(17)); break;
            case "wrong metadata": fixture.Call.SetOperand(3, new RuntimeMethodInfoAnalysisContext(fixture.Generic, fixture.Generic.CustomAttributeAssembly)); break;
            case "unproven metadata copy": fixture.Call.SetOperand(3, new LocalVariable("metadata", new Register(null, "r8"), new RuntimeMethodInfoAnalysisContext(fixture.Generic, fixture.Generic.CustomAttributeAssembly))); break;
            case "wrong identity": fixture.Call.NativeArgumentRegisters![2] = "xmm2"; break;
            case "incomplete raw layout": fixture.Call.RemoveOperandAt(8); break;
            case "virtual call": fixture.Call.IsVirtualCall = true; break;
            case "return buffer": fixture.Call.HasNativeReturnBuffer = true; break;
            case "nonreturning": fixture.Call.IsNonReturning = true; break;
        }
        var operands = fixture.Call.Operands.ToArray(); var identities = fixture.Call.NativeArgumentRegisters!.ToArray();
        Assert.That(NativeOrdinarySharedCallRecovery.TryResolve(fixture.Caller, fixture.Call, fixture.Candidates, Inputs(hex, 0x1000), StackProof(hex)), Is.False);
        Assert.That(fixture.Call.Operands, Is.EqualTo(operands)); Assert.That(fixture.Call.NativeArgumentRegisters, Is.EqualTo(identities));
        Assert.That(fixture.Call.NativeStackArgumentOffsets, Is.Null);
    }

    [Test]
    public void AnExactOrdinaryMethodInfoCanKeepItsIncomingMetadataUse()
    {
        var fixture = Fixture(1, 0x1000); var info = new RuntimeMethodInfoAnalysisContext(fixture.Target, fixture.Target.CustomAttributeAssembly);
        fixture.Call.SetOperand(3, info);
        Assert.That(NativeOrdinarySharedCallRecovery.TryResolve(fixture.Caller, fixture.Call, fixture.Candidates, Inputs("4c89c0c3", 0x1000)), Is.True);
        Assert.That(fixture.Call.Operands[^1], Is.SameAs(info));
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void AnOrdinaryMetadataPhiRequiresAnIndependentNonReadProof(bool read, bool expected)
    {
        var fixture = Fixture(1, 0x1000);
        fixture.Call.SetOperand(3, new LocalVariable("metadataPhi", new Register(null, "r8"),
            new RuntimeMethodInfoAnalysisContext(fixture.Caller, fixture.Caller.CustomAttributeAssembly)));
        Assert.That(NativeOrdinarySharedCallRecovery.TryResolve(fixture.Caller, fixture.Call, fixture.Candidates,
            Inputs(read ? "4c89c0c3" : "48895110c3", 0x1000)), Is.EqualTo(expected));
    }

    [Test]
    public void LateResolutionUsesSimplifiedNullInputsBeforeRawArgumentCleanup()
    {
        var fixture = Fixture(3, 0x1000); const string hex = "488951104c8941184c894920c3";
        var empty = new LocalVariable("empty", new Register(null, "r8"), fixture.App.SystemTypes.SystemInt64Type);
        fixture.Call.SetOperand(3, empty); fixture.Call.SetOperand(4, new Immediate(0));
        fixture.Caller.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(-1, OpCode.Move, empty, new Immediate(0)), fixture.Call, new Instruction(1, OpCode.Return)]);
        Assert.That(NativeOrdinarySharedCallRecovery.Run(fixture.Caller, Inputs(hex, 0x1000), StackProof(hex)), Is.False);
        SsaSimplifier.Run(fixture.Caller);
        Assert.That(NativeOrdinarySharedCallRecovery.Run(fixture.Caller, Inputs(hex, 0x1000), StackProof(hex)), Is.True);
        Assert.That(fixture.Call.Operands[0], Is.SameAs(fixture.Target));
        Assert.That(fixture.Call.Operands[3], Is.TypeOf<Immediate>());
        CallArgumentTrimmer.Run(fixture.Caller);
        Assert.That(fixture.Call.Operands.Count, Is.EqualTo(5));
    }

    private sealed record Model(ApplicationAnalysisContext App, TypeAnalysisContext Base, TypeAnalysisContext Derived, NativeMethod Target,
        ConcreteGenericMethodAnalysisContext Generic, List<MethodAnalysisContext> Candidates, InjectedMethodAnalysisContext Caller, Instruction Call);

    private static Model Fixture(int arity, ulong address)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var generic = app.ConcreteGenericMethodsByRef.Values.First(method => method.Name == "UnsafeCast" && method.IsStatic
            && method.DeclaringType!.FullName == "System.Runtime.CompilerServices.JitHelpers" && method.MethodGenericParameters.Count == 1
            && ReferenceEquals(method.MethodGenericParameters[0], app.SystemTypes.SystemObjectType));
        generic.MethodRef!.GenericVariantPtr = address;
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Base", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        var derived = new InjectedTypeAnalysisContext(owner.DeclaringAssembly, "Tests", "Derived", owner, R.TypeAttributes.Public);
        var parameters = Enumerable.Repeat(app.SystemTypes.SystemObjectType, arity).ToArray();
        var target = new NativeMethod(owner, address, ".ctor", app.SystemTypes.SystemVoidType, parameters);
        var candidates = new List<MethodAnalysisContext> { generic, target }; app.MethodsByAddress[address] = candidates;
        var caller = new InjectedMethodAnalysisContext(derived, ".ctor", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.SpecialName | R.MethodAttributes.RTSpecialName, parameters);
        var arguments = Raw.Select(_ => (IOperand)new Immediate(0)).ToArray();
        arguments[0] = new LocalVariable("this", new Register(null, "rcx"), derived) { IsThis = true };
        for (var index = 0; index < Math.Min(arity, 3); index++)
            arguments[index + 1] = new LocalVariable("value" + index, new Register(null, Raw[index + 1]), parameters[index]) { ParameterIndex = index };
        var call = new Instruction(0, OpCode.CallVoid, new Immediate(unchecked((long)address))); call.AddOperands(arguments); call.NativeArgumentRegisters = Raw.ToList();
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]);
        return new(app, owner, derived, target, generic, candidates, caller, call);
    }

    private static byte[] EmitConstructor(Model fixture, int arity)
    {
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(fixture.App);
        var assembly = new AssemblyDefinition("OrdinaryCtor" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Ordinary.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Base", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var derived = new TypeDefinition("Tests", "Derived", A.TypeAttributes.Public, owner); module.TopLevelTypes.Add(derived);
        fixture.Base.PutExtraData("AsmResolverType", owner); fixture.Derived.PutExtraData("AsmResolverType", derived);
        var fields = Enumerable.Range(0, arity).Select(index => new FieldDefinition("Value" + index, A.FieldAttributes.Public, module.CorLibTypeFactory.Object)).ToArray();
        foreach (var field in fields) owner.Fields.Add(field);
        var signature = MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, Enumerable.Repeat<TypeSignature>(module.CorLibTypeFactory.Object, arity).ToArray());
        var target = Constructor(owner, signature); fixture.Target.PutExtraData("AsmResolverMethod", target);
        var body = target.CilMethodBody!.Instructions;
        body.Add(CilOpCodes.Ldarg_0); body.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        for (var index = 0; index < arity; index++) { body.Add(CilOpCodes.Ldarg_0); body.Add(index switch { 0 => CilOpCodes.Ldarg_1, 1 => CilOpCodes.Ldarg_2, _ => CilOpCodes.Ldarg_3 }); body.Add(CilOpCodes.Stfld, fields[index]); }
        body.Add(CilOpCodes.Ret);
        var recovered = Constructor(derived, signature); IlGenerator.GenerateIl(fixture.Caller, recovered);
        Assert.That(fixture.Caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var output = new MemoryStream(); assembly.WriteManifest(output); return output.ToArray();
    }

    private static byte[] EmitCounter(TypeAnalysisContext context, MethodAnalysisContext caller, NativeMethod targetContext)
    {
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(caller.AppContext);
        var assembly = new AssemblyDefinition("OrdinaryCounter" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Ordinary.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Base", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner); context.PutExtraData("AsmResolverType", owner);
        var constructor = Constructor(owner, MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        constructor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0); constructor.CilMethodBody.Instructions.Add(CilOpCodes.Call,
            module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))); constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public, module.CorLibTypeFactory.Int64); var value = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Object);
        owner.Fields.Add(count); owner.Fields.Add(value);
        var target = new MethodDefinition("Apply", A.MethodAttributes.Public, MethodSignature.CreateInstance(module.CorLibTypeFactory.Int64,
            [module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Double, module.CorLibTypeFactory.Object])); owner.Methods.Add(target); targetContext.PutExtraData("AsmResolverMethod", target);
        target.CilMethodBody = new CilMethodBody(); var local = new CilLocalVariable(module.CorLibTypeFactory.Int64); target.CilMethodBody.LocalVariables.Add(local);
        var il = target.CilMethodBody.Instructions; il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Conv_I8); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, local);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldloc, local); il.Add(CilOpCodes.Stfld, count); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Stfld, value); il.Add(CilOpCodes.Ldloc, local); il.Add(CilOpCodes.Ret);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
            [owner.ToTypeSignature(), module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Double, module.CorLibTypeFactory.Object])); owner.Methods.Add(run); IlGenerator.GenerateIl(caller, run);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var output = new MemoryStream(); assembly.WriteManifest(output); return output.ToArray();
    }

    private static MethodDefinition Constructor(TypeDefinition owner, MethodSignature signature)
    {
        var method = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName, signature);
        owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody(); return method;
    }
    private static X86RegisterInputs Inputs(string hex, ulong address)
    {
        var native = X86LeafStackInputTests.Decode(hex, address).ToDictionary(instruction => instruction.IP);
        return new X86RegisterInputs(current => native.TryGetValue(current, out var instruction) ? instruction : null);
    }
    private static Func<ulong, long, bool> StackProof(string hex) => (address, offset) =>
    {
        var native = X86LeafStackInputTests.Decode(hex, address).ToDictionary(instruction => instruction.IP);
        return new X86LeafStackInputs(current => native.TryGetValue(current, out var instruction) ? instruction : null, (_, _) => false).DoesNotRead(address, offset);
    };
    private sealed class NativeMethod(TypeAnalysisContext owner, ulong address, string name, TypeAnalysisContext returned, TypeAnalysisContext[] parameters)
        : InjectedMethodAnalysisContext(owner, name, returned, R.MethodAttributes.Public, parameters) { public override ulong UnderlyingPointer => address; }
    private static void RequireNative() { if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution."); }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Dispatch(long* arguments);
}
