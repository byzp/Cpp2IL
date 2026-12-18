using System;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using LibCpp2IL;
using Reflection = System.Reflection;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class RuntimeGenericMethodResolutionTests
{
    [TestCase(0)]
    [TestCase(8)]
    public void ReferenceSharedCodeKeepsTheActualGenericContextInNativeIlAndUnchangedCSharp(int offset)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var (definition, registrations) = Constructor(app);
        using var body = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("8B42108901C3"));
        using var dispatch = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("4C89C2")
            .Concat(offset == 0 ? Convert.FromHexString("4C8B12") : Convert.FromHexString("4C8B5208"))
            .Concat(Convert.FromHexString("41FFE2")).ToArray());
        foreach (var registered in registrations) registered.MethodRef!.GenericVariantPtr = (ulong)body.CodeAddress;
        var markerA = Marker(app, "MarkerA"); var markerB = Marker(app, "MarkerB");
        var first = (ConcreteGenericMethodAnalysisContext)RuntimeGenericMethodResolution.Resolve(definition, [markerA], [])!;
        var second = (ConcreteGenericMethodAnalysisContext)RuntimeGenericMethodResolution.Resolve(definition, [markerB], [])!;
        Assert.That(first, Is.Not.Null); Assert.That(second, Is.Not.Null);
        Assert.That(first, Is.Not.SameAs(second));
        Assert.That(first.TypeGenericParameters[0], Is.SameAs(markerA));
        Assert.That(second.TypeGenericParameters[0], Is.SameAs(markerB));
        Assert.That(first.MethodRef, Is.Null, "the actual specialization has no independent registration");
        Assert.That(first.NativeBodyRegistration, Is.Not.Null);
        Assert.That(first.UnderlyingPointer, Is.EqualTo((ulong)body.CodeAddress));
        Assert.That(RuntimeGenericMethodResolution.Resolve(definition, [markerA], []), Is.SameAs(first));

        var assembly = new AssemblyDefinition("RuntimeGenericCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("RuntimeGenericCalls.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Box`1", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); owner.GenericParameters.Add(new GenericParameter("T"));
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var markerADef = new TypeDefinition("Tests", "MarkerA", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var markerBDef = new TypeDefinition("Tests", "MarkerB", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner); module.TopLevelTypes.Add(calls); module.TopLevelTypes.Add(markerADef); module.TopLevelTypes.Add(markerBDef);
        definition.DeclaringType!.PutExtraData("AsmResolverType", owner); markerA.PutExtraData("AsmResolverType", markerADef); markerB.PutExtraData("AsmResolverType", markerBDef);
        var valueField = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); owner.Fields.Add(valueField);
        var ctor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)); owner.Methods.Add(ctor); ctor.CilMethodBody = new CilMethodBody();
        var il = ctor.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        il.Add(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Ldtoken, new GenericParameterSignature(GenericParameterType.Type, 0).ToTypeDefOrRef());
        var type = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type");
        var handle = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle");
        var fromHandle = type.CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(type.ToTypeSignature(false), [handle.ToTypeSignature(true)]));
        il.Add(CilOpCodes.Call, fromHandle); il.Add(CilOpCodes.Ldtoken, markerADef); il.Add(CilOpCodes.Call, fromHandle);
        var openOwner = new GenericInstanceTypeSignature(owner, false, [new GenericParameterSignature(GenericParameterType.Type, 0)]);
        var openField = new MemberReference(openOwner.ToTypeDefOrRef(), "Value", new FieldSignature(module.CorLibTypeFactory.Int32));
        il.Add(CilOpCodes.Ceq); var alternate = new CilInstruction(CilOpCodes.Ldc_I4_2); var store = new CilInstruction(CilOpCodes.Stfld, openField);
        il.Add(CilOpCodes.Brfalse, alternate.CreateLabel()); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Br, store.CreateLabel()); il.Add(alternate); il.Add(store); il.Add(CilOpCodes.Ret);
        definition.PutExtraData("AsmResolverMethod", ctor);
        var targets = new[] { first, second };
        for (var index = 0; index < targets.Length; index++)
        {
            var target = targets[index];
            var info = new RuntimeMethodInfoAnalysisContext(target, target.CustomAttributeAssembly);
            var receiver = new LocalVariable("created", new Register(null, "rcx"), target.DeclaringType);
            var nativeResult = new LocalVariable("result", new Register(null, "rax"));
            var baseField = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemInt32Type, Reflection.FieldAttributes.Public, definition.DeclaringType!);
            baseField.PutExtraData("AsmResolverField", valueField);
            var field = new ConcreteGenericFieldAnalysisContext(baseField, (GenericInstanceTypeAnalysisContext)target.DeclaringType!);
            var call = new Instruction(1, OpCode.IndirectCall, new MemoryOperand(info, addend: offset) { WidthBits = 64 }, nativeResult,
                receiver, info, new Immediate(0), new Immediate(0), new FloatLiteral(1), new FloatLiteral(2), new FloatLiteral(3), new FloatLiteral(4))
                { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] };
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
                Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [])
            {
                Locals = [receiver, nativeResult],
                ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Newobj, receiver, target.DeclaringType!) { NativeAllocatorInitializesClass = true },
                    call, new Instruction(2, OpCode.Return, new FieldReference(field, receiver, 0))]),
            };
            Assert.That(NativeMethodInfoDispatchRecovery.Run(context), Is.True);
            Assert.That(call.Operands[0], Is.SameAs(target));
            CallResultRecovery.Run(context); CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context);
            var method = new MethodDefinition("Run" + index, A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32)); calls.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            Assert.That(method.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode == CilOpCodes.Newobj), Is.EqualTo(1));
        }
        using var binary = new MemoryStream(); assembly.WriteManifest(binary); var image = binary.ToArray();
        var native = Marshal.GetDelegateForFunctionPointer<ConstructorDispatch>(dispatch.Address);
        long* metadata = stackalloc long[3]; int* data = stackalloc int[1]; metadata[0] = body.CodeAddress.ToInt64(); metadata[1] = metadata[0];
        foreach (var recovered in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Reflection.Assembly.Load(recovered).GetType("Tests.Calls")!;
            for (var index = 0; index < targets.Length; index++)
            {
                metadata[2] = index + 1; data[0] = 0; native(data, 0, metadata);
                Assert.That(loaded.GetMethod("Run" + index)!.Invoke(null, null), Is.EqualTo(data[0]), "actual generic types select different constructor effects");
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExactRegistrationsRetainTheirCanonicalContextEvenWithoutCode(bool zero)
    {
        var app = TestGameLoader.LoadSimple2022Game(); var (definition, registered) = Constructor(app);
        if (zero) foreach (var method in registered) method.MethodRef!.GenericVariantPtr = 0;
        var target = (ConcreteGenericMethodAnalysisContext)RuntimeGenericMethodResolution.Resolve(definition, [app.SystemTypes.SystemObjectType], [])!;
        Assert.That(registered.Contains(target), Is.True);
        Assert.That(target.NativeBodyRegistration, Is.Null);
        Assert.That(target.MethodRef, Is.Not.Null);
        Assert.That(target.UnderlyingPointer, Is.EqualTo(registered[0].UnderlyingPointer));
    }

    [TestCase("entry conflict")]
    [TestCase("adjustor conflict")]
    [TestCase("adjustor")]
    [TestCase("incomplete")]
    [TestCase("value argument")]
    [TestCase("pointer")]
    [TestCase("byref")]
    [TestCase("open argument")]
    [TestCase("wrong arity")]
    [TestCase("wrong app")]
    [TestCase("legacy sharing")]
    public void UnprovenNativeSharingDoesNotManufactureAnEntry(string mismatch)
    {
        var app = mismatch == "legacy sharing" ? TestGameLoader.LoadSimple2019Game() : TestGameLoader.LoadSimple2022Game();
        var (definition, registered) = Constructor(app); TypeAnalysisContext argument = Marker(app, "Actual");
        if (mismatch is "entry conflict" or "adjustor conflict")
        {
            var entry = registered[0]; var index = app.Metadata.genericMethodTables.First(table => ReferenceEquals(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), entry.MethodRef)).GenericMethodIndex;
            var extra = new Cpp2IlMethodRef(app.Metadata.GetMethodSpec(index)) { GenericVariantPtr = entry.UnderlyingPointer + (mismatch == "entry conflict" ? 16UL : 0),
                AdjustorThunkPtr = mismatch == "adjustor conflict" ? 1UL : entry.MethodRef!.AdjustorThunkPtr };
            app.Binary.ConcreteGenericMethods[definition.Definition!].Add(extra);
            app.ConcreteGenericMethodsByRef.Add(extra, new ConcreteGenericMethodAnalysisContext(extra, app));
        }
        if (mismatch == "adjustor") foreach (var method in registered) method.MethodRef!.AdjustorThunkPtr = 1;
        if (mismatch == "incomplete") app.ConcreteGenericMethodsByRef.Remove(registered[0].MethodRef!);
        if (mismatch == "value argument") argument = new InjectedTypeAnalysisContext(argument.DeclaringAssembly, "Tests", "Value", app.SystemTypes.SystemInt32Type.BaseType, Reflection.TypeAttributes.Public | Reflection.TypeAttributes.SequentialLayout);
        if (mismatch == "pointer") argument = new PointerTypeAnalysisContext(argument);
        if (mismatch == "byref") argument = new ByRefTypeAnalysisContext(argument);
        if (mismatch == "open argument") argument = definition.DeclaringType!.GenericParameters[0];
        if (mismatch == "wrong app") argument = TestGameLoader.LoadSimple2019Game().SystemTypes.SystemStringType;
        var result = RuntimeGenericMethodResolution.Resolve(definition, mismatch == "wrong arity" ? [] : [argument], []);
        Assert.That(result, Is.Null);
    }

    private static (MethodAnalysisContext Definition, ConcreteGenericMethodAnalysisContext[] Registrations) Constructor(ApplicationAnalysisContext app)
    {
        var method = app.ConcreteGenericMethodsByRef.Values.First(candidate => candidate.Name == ".ctor" && candidate.Parameters.Count == 0
            && candidate.BaseMethodContext.DeclaringType is { IsAbstract: false, IsValueType: false, GenericParameters.Count: 1 }
            && candidate.TypeGenericParameters.Count == 1 && ReferenceEquals(candidate.TypeGenericParameters[0], app.SystemTypes.SystemObjectType)
            && candidate.UnderlyingPointer != 0).BaseMethodContext;
        var entries = app.ConcreteGenericMethodsByRef.Values.Where(candidate => ReferenceEquals(candidate.BaseMethodContext.Definition, method.Definition)
            && candidate.TypeGenericParameters.Count == 1 && ReferenceEquals(candidate.TypeGenericParameters[0], app.SystemTypes.SystemObjectType)).ToArray();
        Assert.That(entries, Is.Not.Empty);
        Assert.That(entries.All(entry => entry.UnderlyingPointer != 0), Is.True);
        return (method, entries);
    }

    private static InjectedTypeAnalysisContext Marker(ApplicationAnalysisContext app, string name)
        => app.SystemTypes.SystemObjectType.DeclaringAssembly.InjectType("Tests", name, app.SystemTypes.SystemObjectType, Reflection.TypeAttributes.Public);

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void ConstructorDispatch(int* receiver, long unused, long* metadata);
}
