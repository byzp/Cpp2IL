using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameworkFieldAccessorTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void InternalValueStorageInSourceAssembliesUsesReferenceBridges(bool isStatic)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var framework = app.InjectAssembly("StorageFixture" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var payload = framework.InjectType("Tests", "Payload", app.SystemTypes.SystemValueTypeType,
            TypeAttributes.NotPublic | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var value = payload.InjectFieldContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var owner = framework.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Storage", payload, FieldAttributes.Private | (isStatic ? FieldAttributes.Static : 0));
        var callers = app.InjectAssembly("StorageCaller" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var calls = callers.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var run = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, owner);
        FrameworkMethodAccessors.PrepareAssembly(app);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var originalFramework = FrameworkMethodAccessorTests.Image(framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        RecoveredMethodAccessors.Prepare(app);
        var helper = NativePropertyFieldReads.StorageHelper(field, false)!;
        Assert.That(helper, Is.Not.Null);
        Assert.That(((MethodDefinition)helper).DeclaringModule!.Assembly!.Name!.ToString(), Is.EqualTo(FrameworkMethodAccessors.AssemblyName));
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var stored = new LocalVariable("stored", new Register(null, "stored"), payload);
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        run.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(1, OpCode.Move, stored, new FieldReference(field, receiver, field.Offset)),
            new Instruction(2, OpCode.Move, result, new FieldReference(value, stored, value.Offset)), new Instruction(3, OpCode.Return, result)]);
        IlGenerator.GenerateIl(run, run.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        Assert.That(run.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(FrameworkMethodAccessorTests.Image(framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!), Is.EqualTo(originalFramework));
        var bridge = FrameworkMethodAccessorTests.Image(app.AssembliesByName[FrameworkMethodAccessors.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var caller = FrameworkMethodAccessorTests.Image(callers.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var referenceModule = ModuleDefinition.FromBytes(originalFramework);
        referenceModule.GetAllTypes().Single(type => type.FullName == "Tests.Payload").IsPublic = true;
        var reference = FrameworkMethodAccessorTests.Image(referenceModule.Assembly!);
        var directory = Path.Combine(Path.GetTempPath(), "InternalStorage" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, framework.Name + ".dll"), reference);
            File.WriteAllBytes(Path.Combine(directory, FrameworkMethodAccessors.AssemblyName + ".dll"), bridge);
            File.WriteAllBytes(Path.Combine(directory, callers.Name + ".dll"), caller);
            var rebuilt = FrameworkMethodAccessorTests.Recompile(directory, callers.Name!, [reference, bridge]);
            foreach (var image in new[] { caller, rebuilt })
            {
                var loader = new AssemblyLoadContext("InternalStorage" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var fa = loader.LoadFromStream(new MemoryStream(originalFramework)); var ba = loader.LoadFromStream(new MemoryStream(bridge));
                    loader.Resolving += (_, name) => name.Name == framework.Name ? fa : name.Name == FrameworkMethodAccessors.AssemblyName ? ba : null;
                    var ca = loader.LoadFromStream(new MemoryStream(image)); var type = fa.GetType("Tests.Payload")!;
                    Assert.That(type.IsNotPublic, Is.True);
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(fa.GetType("Tests.Owner")!);
                    var data = Activator.CreateInstance(type)!; type.GetField("Value")!.SetValue(data, 91);
                    var storage = instance.GetType().GetField("Storage", BindingFlags.NonPublic | (isStatic ? BindingFlags.Static : BindingFlags.Instance))!;
                    Assert.That(storage.IsPrivate, Is.True); storage.SetValue(isStatic ? null : instance, data);
                    Assert.That(ca.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [instance]), Is.EqualTo(91));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    [Test]
    public void PublicFieldsOfPrivateFrameworkValuesRemainAccessibleThroughSource()
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var name = "System.PrivateFieldFixture" + Guid.NewGuid().ToString("N");
        var compilation = CSharpCompilation.Create(name,
            [CSharpSyntaxTree.ParseText("public class Owner { private struct Hidden { public int Value; } private Hidden data; public Owner(int value) { data.Value=value; } }")],
            new[] { typeof(object).Assembly.Location, Path.Combine(runtime, "System.Runtime.dll") }.Select(path => MetadataReference.CreateFromFile(path)),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics));
        var framework = output.ToArray(); var original = ModuleDefinition.FromBytes(framework);
        var owner = original.GetAllTypes().Single(type => type.Name == "Owner"); var hidden = owner.NestedTypes.Single();
        AssemblyDefinition Make(string assemblyName)
        {
            var assembly = new AssemblyDefinition(assemblyName, new Version(1, 0, 0, 0));
            assembly.Modules.Add(new ModuleDefinition(assemblyName + ".dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))
            { PublicKeyOrToken = Convert.FromHexString("B77A5C561934E089") }));
            return assembly;
        }
        var bridge = Make("PrivateBridge" + Guid.NewGuid().ToString("N")); var bm = bridge.ManifestModule!;
        var bt = new TypeDefinition("", "Bridge", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, bm.CorLibTypeFactory.Object.Type); bm.TopLevelTypes.Add(bt);
        var read = new MethodDefinition("Read", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(bm.DefaultImporter.ImportType(hidden).ToTypeSignature(true), [bm.DefaultImporter.ImportType(owner).ToTypeSignature(false)]));
        bt.Methods.Add(read); read.CilMethodBody = new CilMethodBody();
        read.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); read.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, bm.DefaultImporter.ImportField(owner.Fields.Single())); read.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        FrameworkMethodAccessors.AllowAccess(bm, name);
        var caller = Make("PrivateCaller" + Guid.NewGuid().ToString("N")); var cm = caller.ManifestModule!;
        var ct = new TypeDefinition("", "Calls", A.TypeAttributes.Public, cm.CorLibTypeFactory.Object.Type); cm.TopLevelTypes.Add(ct);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(cm.CorLibTypeFactory.Int32, [cm.DefaultImporter.ImportType(owner).ToTypeSignature(false)]));
        ct.Methods.Add(run); run.CilMethodBody = new CilMethodBody();
        var local = new CilLocalVariable(cm.DefaultImporter.ImportType(hidden).ToTypeSignature(true)); run.CilMethodBody.LocalVariables.Add(local);
        var il = run.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, cm.DefaultImporter.ImportMethod(read)); il.Add(CilOpCodes.Stloc, local);
        il.Add(CilOpCodes.Ldloca, local); il.Add(CilOpCodes.Ldfld, cm.DefaultImporter.ImportField(hidden.Fields.Single())); il.Add(CilOpCodes.Ret);
        FrameworkMethodAccessors.AllowCallerAccess(cm, bm, [name, "System.Private.CoreLib"]);
        var image = FrameworkMethodAccessorTests.Image(caller); var bridgeImage = FrameworkMethodAccessorTests.Image(bridge);
        hidden.IsNestedPublic = true; var reference = FrameworkMethodAccessorTests.Image(original.Assembly!);
        var directory = Path.Combine(Path.GetTempPath(), "PrivateFieldTypes" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, name + ".dll"), reference);
            File.WriteAllBytes(Path.Combine(directory, bridge.Name + ".dll"), bridgeImage);
            File.WriteAllBytes(Path.Combine(directory, caller.Name + ".dll"), image);
            var rebuilt = FrameworkMethodAccessorTests.Recompile(directory, caller.Name!, [reference, bridgeImage]);
            foreach (var bytes in new[] { image, rebuilt })
            {
                var loader = new AssemblyLoadContext("PrivateFields" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var fa = loader.LoadFromStream(new MemoryStream(framework)); var ba = loader.LoadFromStream(new MemoryStream(bridgeImage));
                    loader.Resolving += (_, assembly) => assembly.Name == name ? fa : assembly.Name == bridge.Name ? ba : null;
                    var ca = loader.LoadFromStream(new MemoryStream(bytes));
                    Assert.That(fa.GetType("Owner+Hidden")!.IsNestedPrivate, Is.True);
                    Assert.That(ca.GetType("Calls")!.GetMethod("Run")!.Invoke(null, [Activator.CreateInstance(fa.GetType("Owner")!, [17])]), Is.EqualTo(17));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    [Test]
    public void ReadonlyFrameworkStorageReceiverPreservesReferenceAliases() =>
        FrameworkStorageRetainsAliasesInitializationAndReadonlyFields(true, true, false, false, true);

    [TestCase(false, false, false, false)]
    [TestCase(false, true, false, false)]
    [TestCase(true, false, false, false)]
    [TestCase(true, true, false, false)]
    [TestCase(false, false, true, false)]
    [TestCase(false, true, true, false)]
    [TestCase(true, true, true, false)]
    [TestCase(false, false, false, true)]
    [TestCase(false, true, false, true)]
    [TestCase(true, true, false, true)]
    [TestCase(false, true, true, true)]
    public void FrameworkStorageRetainsAliasesInitializationAndReadonlyFields(bool valueOwner, bool generic, bool isStatic, bool readOnly,
        bool readonlyReceiver = false)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var framework = app.InjectAssembly("System.FieldFixture" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var owner = framework.InjectType("Tests", generic ? "Owner`1" : "Owner",
            valueOwner ? app.SystemTypes.SystemValueTypeType : app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | (valueOwner ? TypeAttributes.Sealed | TypeAttributes.SequentialLayout : 0));
        if (generic) owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, owner));
        var field = owner.InjectFieldContext("Storage", generic ? owner.GenericParameters[0] : app.SystemTypes.SystemInt32Type,
            FieldAttributes.Private | (isStatic ? FieldAttributes.Static : 0) | (readOnly ? FieldAttributes.InitOnly : 0));
        var initializations = isStatic ? owner.InjectFieldContext("Initializations", app.SystemTypes.SystemInt32Type,
            FieldAttributes.Public | FieldAttributes.Static) : null;
        var initializer = isStatic ? owner.InjectMethodContext(".cctor", app.SystemTypes.SystemVoidType,
            MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName) : null;
        TypeAnalysisContext closedOwner = generic ? new GenericInstanceTypeAnalysisContext(owner, [app.SystemTypes.SystemStringType]) : owner;
        FieldAnalysisContext closedField = generic ? new ConcreteGenericFieldAnalysisContext(field, (GenericInstanceTypeAnalysisContext)closedOwner) : field;
        var valueType = closedField.FieldType;
        var receiverType = valueOwner ? new ByRefTypeAnalysisContext(closedOwner) : closedOwner;
        var callers = app.InjectAssembly("FieldCaller" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var calls = callers.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var run = calls.InjectMethodContext("Run", valueType, MethodAttributes.Public | MethodAttributes.Static, receiverType, valueType);
        var mutate = calls.InjectMethodContext("CollectAndSet", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(valueType), valueType);
        FrameworkMethodAccessors.PrepareAssembly(app);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        if (readonlyReceiver)
        {
            var definition = run.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            var parameter = definition.ParameterDefinitions.Single(parameter => parameter.Sequence == 1);
            parameter.Attributes |= A.ParameterAttributes.In;
            var parameterTypes = definition.DeclaringModule!.CorLibTypeFactory;
            var marker = parameterTypes.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "IsReadOnlyAttribute");
            parameter.CustomAttributes.Add(new CustomAttribute(marker.CreateMemberReference(".ctor", MethodSignature.CreateInstance(parameterTypes.Void))));
        }
        if (initializer != null)
        {
            var definition = initializer.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            definition.CilMethodBody = new CilMethodBody();
            var il = definition.CilMethodBody.Instructions;
            var initialized = initializations!.GetExtraData<FieldDefinition>("AsmResolverField")!;
            IFieldDescriptor counter = generic ? new MemberReference(new GenericInstanceTypeSignature(
                owner.GetExtraData<TypeDefinition>("AsmResolverType")!, valueOwner,
                owner.GenericParameters.Select(parameter => parameter.ToTypeSignature())).ToTypeDefOrRef(), initialized.Name, initialized.Signature!) : initialized;
            il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Stsfld, counter);
            il.Add(CilOpCodes.Ret);
        }
        var originalFramework = FrameworkMethodAccessorTests.Image(framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        RecoveredMethodAccessors.Prepare(app);
        Assert.That(FrameworkMethodAccessorTests.Image(framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!), Is.EqualTo(originalFramework));
        Assert.That(NativePropertyFieldReads.StorageHelper(closedField, true), readOnly ? Is.Null : Is.Not.Null);
        var setter = mutate.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        setter.CilMethodBody = new CilMethodBody();
        var code = setter.CilMethodBody.Instructions; var factory = setter.DeclaringModule!.CorLibTypeFactory;
        code.Add(CilOpCodes.Ldc_I4_2); code.Add(CilOpCodes.Ldc_I4_1); code.Add(CilOpCodes.Ldc_I4_1); code.Add(CilOpCodes.Ldc_I4_1);
        code.Add(CilOpCodes.Call, factory.CorLibScope.CreateTypeReference("System", "GC").CreateMemberReference("Collect",
            MethodSignature.CreateStatic(factory.Void, [factory.Int32,
                factory.CorLibScope.CreateTypeReference("System", "GCCollectionMode").ToTypeSignature(true), factory.Boolean, factory.Boolean])));
        code.Add(CilOpCodes.Ldarg_0); code.Add(CilOpCodes.Ldarg_1); code.Add(CilOpCodes.Stobj, valueType.ToTypeSignature().ToTypeDefOrRef()); code.Add(CilOpCodes.Ret);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), receiverType) { ParameterIndex = 0 };
        var input = new LocalVariable("input", new Register(null, "rdx"), valueType) { ParameterIndex = 1 };
        var previous = new LocalVariable("previous", new Register(null, "rax"), valueType);
        var address = new LocalVariable("address", new Register(null, "address"), new ByRefTypeAnalysisContext(valueType));
        var reference = new FieldReference(closedField, receiver, closedField.Offset);
        var instructions = new System.Collections.Generic.List<Instruction> { new(1, OpCode.Move, previous, reference) };
        if (!readOnly)
        {
            instructions.Add(new Instruction(2, OpCode.Move, address, new AddressOf(reference)));
            instructions.Add(new Instruction(3, OpCode.CallVoid, mutate, address, input));
            instructions.Add(new Instruction(3, OpCode.Move, reference, previous));
            instructions.Add(new Instruction(3, OpCode.CallVoid, mutate, address, input));
        }
        instructions.Add(new Instruction(4, OpCode.Return, previous));
        run.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        IlGenerator.GenerateIl(run, run.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        Assert.That(run.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bridge = FrameworkMethodAccessorTests.Image(app.AssembliesByName[FrameworkMethodAccessors.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var caller = FrameworkMethodAccessorTests.Image(callers.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var directory = Path.Combine(Path.GetTempPath(), "FrameworkFields" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, framework.Name + ".dll"), originalFramework);
            File.WriteAllBytes(Path.Combine(directory, FrameworkMethodAccessors.AssemblyName + ".dll"), bridge);
            File.WriteAllBytes(Path.Combine(directory, callers.Name + ".dll"), caller);
            var rebuilt = FrameworkMethodAccessorTests.Recompile(directory, callers.Name!, [originalFramework, bridge]);
            foreach (var image in new[] { caller, rebuilt })
            {
                var loader = new AssemblyLoadContext("FrameworkFields" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedFramework = loader.LoadFromStream(new MemoryStream(originalFramework));
                    var loadedBridge = loader.LoadFromStream(new MemoryStream(bridge));
                    loader.Resolving += (_, name) => name.Name == framework.Name ? loadedFramework
                        : name.Name == FrameworkMethodAccessors.AssemblyName ? loadedBridge : null;
                    var loaded = loader.LoadFromStream(new MemoryStream(image));
                    var type = loadedFramework.GetType(generic ? "Tests.Owner`1" : "Tests.Owner")!;
                    if (generic) type = type.MakeGenericType(typeof(string));
                    var storage = type.GetField("Storage", BindingFlags.NonPublic | (isStatic ? BindingFlags.Static : BindingFlags.Instance))!;
                    Assert.That(storage.IsPrivate, Is.True); Assert.That(storage.IsInitOnly, Is.EqualTo(readOnly));
                    var execute = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                    object? before = generic ? (isStatic ? null : "before") : (isStatic ? 0 : 73);
                    object after = generic ? "after" : 91;
                    if (!isStatic) storage.SetValue(instance, before);
                    object?[] arguments = [instance, after];
                    Assert.That(execute.Invoke(null, arguments), Is.EqualTo(before));
                    Assert.That(storage.GetValue(isStatic ? null : arguments[0]), Is.EqualTo(readOnly ? before : after));
                    if (isStatic) Assert.That(type.GetField("Initializations")!.GetValue(null), Is.EqualTo(1));
                    if (!isStatic && !valueOwner)
                        Assert.That(Assert.Throws<TargetInvocationException>(() => execute.Invoke(null, [null, after]))!.InnerException, Is.TypeOf<NullReferenceException>());
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }
}
