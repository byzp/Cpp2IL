using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class PrivateMethodAccessorTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void PrivateInstanceCallPreservesRefOutValuesAndNullFailuresAcrossAssemblies(bool virtualCall)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owners = app.InjectAssembly("PrivateMethodOwner", new Version(1, 0, 0, 0));
        var owner = owners.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var seed = owner.InjectFieldContext("Seed", app.SystemTypes.SystemInt32Type, FieldAttributes.Private);
        var referenceType = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var target = owner.InjectMethodContext("Update", app.SystemTypes.SystemInt32Type, MethodAttributes.Private, referenceType, referenceType);
        var callers = app.InjectAssembly("PrivateMethodCalls", new Version(1, 0, 0, 0));
        var calls = callers.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var context = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, owner, referenceType, referenceType);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        original.ParameterDefinitions.Single(parameter => parameter.Sequence == 2).Attributes |= A.ParameterAttributes.Out;
        original.CilMethodBody = new CilMethodBody();
        var il = original.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, seed.GetExtraData<FieldDefinition>("AsmResolverField")!); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ret);
        RecoveredMethodAccessors.Prepare(app);
        var method = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        method.ParameterDefinitions.Single(parameter => parameter.Sequence == 3).Attributes |= A.ParameterAttributes.Out;
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var input = new LocalVariable("input", new Register(null, "rdx"), referenceType) { ParameterIndex = 1 };
        var output = new LocalVariable("output", new Register(null, "r8"), referenceType) { ParameterIndex = 2 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(1, OpCode.Call, target, result, receiver, input, output) { IsVirtualCall = virtualCall };
        context.ControlFlowGraph = new ISILControlFlowGraph(virtualCall ? [call, new Instruction(2, OpCode.Return, result)]
            : [new Instruction(0, OpCode.NullCheck, receiver), call, new Instruction(2, OpCode.Return, result)]);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IMethodDescriptor descriptor && descriptor.Name!.ToString().StartsWith("Cpp2IL_Invoke")), Is.True);
        var directory = Path.Combine(Path.GetTempPath(), "PrivateMethod" + Guid.NewGuid().ToString("N"));
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([owners.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!, callers.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!], directory,
                releaseMethodBodies: true);
            var ownerImage = File.ReadAllBytes(Path.Combine(directory, "PrivateMethodOwner.dll"));
            var callsImage = File.ReadAllBytes(Path.Combine(directory, "PrivateMethodCalls.dll"));
            var rebuiltOwner = PrivateFieldStorageTests.Recompile(directory, "PrivateMethodOwner", []);
            File.WriteAllBytes(Path.Combine(directory, "PrivateMethodOwner.dll"), rebuiltOwner);
            var rebuiltCalls = PrivateFieldStorageTests.Recompile(directory, "PrivateMethodCalls", [rebuiltOwner]);
            foreach (var pair in new[] { (ownerImage, callsImage), (rebuiltOwner, rebuiltCalls) })
            {
                var loader = new AssemblyLoadContext("PrivateMethod" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedOwner = loader.LoadFromStream(new MemoryStream(pair.Item1));
                    loader.Resolving += (_, name) => name.Name == "PrivateMethodOwner" ? loadedOwner : null;
                    var loadedCalls = loader.LoadFromStream(new MemoryStream(pair.Item2));
                    var ownerType = loadedOwner.GetType("Tests.Owner")!;
                    Assert.That(ownerType.GetMethod("Update", BindingFlags.NonPublic | BindingFlags.Instance)!.IsPrivate, Is.True);
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(ownerType);
                    ownerType.GetField("Seed", BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(instance, 19);
                    var run = loadedCalls.GetType("Tests.Calls")!.GetMethod("Run")!;
                    Assert.That(run.GetParameters()[2].IsOut, Is.True);
                    foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue, 0x12345678 })
                    {
                        object[] arguments = [instance, value, 0x76543210];
                        var expected = unchecked(value + 1 + 19);
                        Assert.That(run.Invoke(null, arguments), Is.EqualTo(expected));
                        Assert.That(arguments[1], Is.EqualTo(unchecked(value + 1))); Assert.That(arguments[2], Is.EqualTo(expected));
                    }
                    var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null, 7, 11]));
                    Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                }
                finally { loader.Unload(); }
            }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [TestCase("unchecked", false)]
    [TestCase("branch", true)]
    [TestCase("read", true)]
    [TestCase("reassigned", false)]
    [TestCase("escaped", false)]
    public void DirectReceiverProofRequiresAnUnchangedNonNullValue(string kind, bool valid)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("UncheckedMethod", new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = assembly.InjectType("Tests", "Caller", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var target = owner.InjectMethodContext("NoRead", app.SystemTypes.SystemVoidType, MethodAttributes.Private);
        var field = owner.InjectFieldContext("Seed", app.SystemTypes.SystemInt32Type, FieldAttributes.Private);
        var context = caller.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, owner);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); RecoveredMethodAccessors.Prepare(app);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var call = new Instruction(4, OpCode.CallVoid, target, receiver);
        var end = new Instruction(5, OpCode.Return);
        var condition = new LocalVariable("null", new Register(null, "ZF"), app.SystemTypes.SystemBooleanType);
        var body = new System.Collections.Generic.List<Instruction>();
        if (kind is not ("unchecked" or "read"))
        {
            body.Add(new Instruction(0, OpCode.CheckEqual, condition, receiver, new Immediate(0)));
            body.Add(new Instruction(1, OpCode.ConditionalJump, end, condition));
        }
        if (kind == "read") body.Add(new Instruction(2, OpCode.Move, new LocalVariable("value", new Register(null, "rax"), app.SystemTypes.SystemInt32Type), new FieldReference(field, receiver, 0)));
        if (kind == "reassigned") body.Add(new Instruction(2, OpCode.Move, receiver, new Immediate(0)));
        if (kind == "escaped") body.Add(new Instruction(2, OpCode.Move, new LocalVariable("address", new Register(null, "rdx"), new ByRefTypeAnalysisContext(owner)), new AddressOf(receiver)));
        body.Add(call); body.Add(end); context.ControlFlowGraph = new ISILControlFlowGraph(body);
        var callerMethod = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        if (valid) Assert.That(RecoveredMethodAccessors.GetDescriptor(target, callerMethod, false, context, call).Name!.ToString(), Does.StartWith("Cpp2IL_Invoke"));
        else Assert.That(() => RecoveredMethodAccessors.GetDescriptor(target, callerMethod, false, context, call),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("non-null receiver timing"));
    }

    [Test]
    public void VirtualAccessorKeepsOverrideDispatchAndRejectsUnrepresentableDirectDispatch()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("VirtualAccessor", new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var target = owner.InjectMethodContext("Number", app.SystemTypes.SystemInt32Type, MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.NewSlot);
        var derived = assembly.InjectType("Tests", "Derived", owner, TypeAttributes.Public);
        var replacement = derived.InjectMethodContext("Number", app.SystemTypes.SystemInt32Type, MethodAttributes.Family | MethodAttributes.Virtual);
        var calls = assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var context = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, owner);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        foreach (var pair in new[] { (target, 7), (replacement, 29) })
        {
            var method = pair.Item1.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            method.CilMethodBody = new CilMethodBody(); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, pair.Item2); method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        RecoveredMethodAccessors.Prepare(app);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(1, OpCode.Call, target, result, receiver) { IsVirtualCall = true };
        context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.NullCheck, receiver), call, new Instruction(2, OpCode.Return, result)]);
        var caller = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        Assert.That(() => RecoveredMethodAccessors.GetDescriptor(target, caller, false, context, call),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("prepared owner-side accessor"));
        IlGenerator.GenerateIl(context, caller);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Assembly.Load(bytes); var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var pair in new[] { ("Tests.Owner", 7), ("Tests.Derived", 29) })
                Assert.That(run.Invoke(null, [System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loaded.GetType(pair.Item1)!)]), Is.EqualTo(pair.Item2));
            Assert.That(loaded.GetType("Tests.Owner")!.GetMethod("Number", BindingFlags.NonPublic | BindingFlags.Instance)!.IsFamily, Is.True);
        }
    }

    [Test]
    public void ClosedGenericOwnerAndMethodArgumentsKeepTheirSignaturesAndConstraints()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("GenericAccessor", new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Owner`1", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var typeParameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(typeParameter);
        var target = owner.InjectMethodContext("Identity", typeParameter, MethodAttributes.Private | MethodAttributes.Static, new ByRefTypeAnalysisContext(typeParameter), app.SystemTypes.SystemObjectType);
        var methodParameter = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.ReferenceTypeConstraint, target);
        target.GenericParameters.Add(methodParameter);
        target.Parameters[1].ParameterType = methodParameter;
        var calls = assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var context = calls.InjectMethodContext("Run", app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(app.SystemTypes.SystemStringType), app.SystemTypes.SystemObjectType);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        original.CilMethodBody = new CilMethodBody(); original.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        original.CilMethodBody.Instructions.Add(CilOpCodes.Ldobj, original.Signature!.ReturnType.ToTypeDefOrRef()); original.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        RecoveredMethodAccessors.Prepare(app);
        var closed = new ConcreteGenericMethodAnalysisContext(target, [app.SystemTypes.SystemStringType], [app.SystemTypes.SystemObjectType]);
        var input = new LocalVariable("input", new Register(null, "rcx"), new ByRefTypeAnalysisContext(app.SystemTypes.SystemStringType)) { ParameterIndex = 0 };
        var argument = new LocalVariable("argument", new Register(null, "rdx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 1 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemStringType);
        context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, closed, result, input, argument), new Instruction(1, OpCode.Return, result)]);
        IlGenerator.GenerateIl(context, context.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Assembly.Load(bytes); var ownerType = loaded.GetType("Tests.Owner`1")!;
            Assert.That(ownerType.GetMethod("Identity", BindingFlags.NonPublic | BindingFlags.Static)!.IsPrivate, Is.True);
            var accessor = ownerType.GetMethods().Single(method => method.Name.StartsWith("Cpp2IL_Invoke"));
            Assert.That(accessor.GetGenericArguments()[0].GenericParameterAttributes, Is.EqualTo(GenericParameterAttributes.ReferenceTypeConstraint));
            var opaque = new object(); object[] arguments = ["original", opaque];
            Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, arguments), Is.EqualTo("original"));
            Assert.That(arguments[0], Is.EqualTo("original")); Assert.That(arguments[1], Is.SameAs(opaque));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void SealedExplicitInterfaceAccessorsKeepTheMappedTargetAndReferenceEffects(bool genericMethod)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("ExplicitAccessor", new Version(1, 0, 0, 0));
        var contract = assembly.InjectType("Tests", "IUpdate", null, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var declaration = contract.InjectMethodContext("Update", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot, reference);
        var owner = assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Sealed);
        owner.InterfaceContexts.Add(contract);
        var target = owner.InjectMethodContext("alias::Tests.IUpdate.Update", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot, reference);
        target.Overrides.Add(declaration);
        if (genericMethod)
        {
            foreach (var method in new[] { declaration, target })
                method.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
                    GenericParameterAttributes.None, method));
        }
        var calls = assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var context = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, owner, reference);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        original.CilMethodBody = new CilMethodBody();
        var il = original.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4);
        il.Add(CilOpCodes.Ldc_I4, 17); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ret);
        RecoveredMethodAccessors.Prepare(app);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var input = new LocalVariable("input", new Register(null, "rdx"), reference) { ParameterIndex = 1 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        MethodAnalysisContext called = genericMethod ? new ConcreteGenericMethodAnalysisContext(target, [], [app.SystemTypes.SystemStringType]) : target;
        context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, called, result, receiver, input) { IsVirtualCall = true }, new Instruction(1, OpCode.Return, result)]);
        IlGenerator.GenerateIl(context, context.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver("ExplicitAccessor.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile("ExplicitAccessor.dll", new MemoryStream(image));
        var decompiler = new ICSharpCode.Decompiler.CSharp.CSharpDecompiler(pe, resolver, new ICSharpCode.Decompiler.DecompilerSettings { ThrowOnAssemblyResolveErrors = false });
        decompiler.AstTransforms.Add(new ICSharpCode.Decompiler.CSharp.Transforms.EscapeInvalidIdentifiers());
        var source = decompiler.DecompileWholeModuleAsString();
        var compilation = Microsoft.CodeAnalysis.CSharp.CSharpCompilation.Create("ExplicitAccessorSource" + Guid.NewGuid().ToString("N"),
            [Microsoft.CodeAnalysis.CSharp.CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => Microsoft.CodeAnalysis.MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new Microsoft.CodeAnalysis.CSharp.CSharpCompilationOptions(Microsoft.CodeAnalysis.OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream();
        var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + Environment.NewLine + source);
        foreach (var bytes in new[] { image, output.ToArray() })
        {
            var loaded = Assembly.Load(bytes);
            var ownerType = loaded.GetType("Tests.Owner")!;
            var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(ownerType);
            var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue })
            {
                object[] arguments = [instance, value];
                Assert.That(run.Invoke(null, arguments), Is.EqualTo(unchecked(value + 17)));
                Assert.That(arguments[1], Is.EqualTo(unchecked(value + 17)));
            }
            var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null, 5]));
            Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
            var mapping = ownerType.GetInterfaceMap(loaded.GetType("Tests.IUpdate")!);
            Assert.That(mapping.TargetMethods.Single().IsPrivate, Is.True);
            Assert.That(mapping.TargetMethods.Single().IsFinal, Is.True);
        }
    }

    [Test]
    public void UnsealedOwnersRetainTheOriginalFinalBodyWhenADerivedTypeReimplementsTheInterface()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("UnsealedExplicitAccessor", new Version(1, 0, 0, 0));
        var contract = assembly.InjectType("Tests", "IValue", null, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var declaration = contract.InjectMethodContext("Value", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot);
        var owner = assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        owner.InterfaceContexts.Add(contract);
        var target = owner.InjectMethodContext("Tests.IValue.Value", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot);
        target.Overrides.Add(declaration);
        var derived = assembly.InjectType("Tests", "Derived", owner, TypeAttributes.Public | TypeAttributes.Sealed);
        derived.InterfaceContexts.Add(contract);
        var replacement = derived.InjectMethodContext("Tests.IValue.Value", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot);
        replacement.Overrides.Add(declaration);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        foreach (var pair in new[] { (target, 17), (replacement, 99) })
        {
            var method = pair.Item1.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, pair.Item2); method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        RecoveredMethodAccessors.Prepare(app);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var loaded = Assembly.Load(image);
        var ownerType = loaded.GetType("Tests.Owner")!;
        var derivedType = loaded.GetType("Tests.Derived")!;
        var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(derivedType);
        var accessor = ownerType.GetMethods().Single(method => method.Name.StartsWith("Cpp2IL_InvokeVirtual"));
        Assert.That(accessor.Invoke(instance, []), Is.EqualTo(17), "the original callvirt selects the final base implementation");
        Assert.That(loaded.GetType("Tests.IValue")!.GetMethod("Value")!.Invoke(instance, []), Is.EqualTo(99), "interface dispatch would change the selected body");
    }

    [Test]
    public void SealedExplicitPropertyAccessorsCompileAndKeepTheOriginalInterfaceMapping()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("ExplicitPropertyAccessor", new Version(1, 0, 0, 0));
        var contract = assembly.InjectType("Tests", "IValue", null, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var declaration = contract.InjectMethodContext("get_Value", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot | MethodAttributes.SpecialName);
        contract.InjectPropertyContext("Value", app.SystemTypes.SystemInt32Type, declaration, null, PropertyAttributes.None);
        var owner = assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Sealed);
        owner.InterfaceContexts.Add(contract);
        var target = owner.InjectMethodContext("alias::Tests.IValue.get_Value", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot | MethodAttributes.SpecialName);
        target.Overrides.Add(declaration);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        original.CilMethodBody = new CilMethodBody();
        original.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 31); original.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        RecoveredMethodAccessors.Prepare(app);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Assembly.Load(bytes);
            var ownerType = loaded.GetType("Tests.Owner")!;
            var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(ownerType);
            foreach (var method in ownerType.GetMethods().Where(method => method.Name.StartsWith("Cpp2IL_Invoke")))
                Assert.That(method.Invoke(instance, []), Is.EqualTo(31));
            Assert.That(loaded.GetType("Tests.IValue")!.GetProperty("Value")!.GetValue(instance), Is.EqualTo(31));
            Assert.That(ownerType.GetInterfaceMap(loaded.GetType("Tests.IValue")!).TargetMethods.Single().IsPrivate, Is.True);
        }
    }
}
