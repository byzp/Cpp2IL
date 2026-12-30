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
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using LibCpp2IL.BinaryStructures;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameworkMethodAccessorTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void FrameworkDispatchPreservesExactBodiesAndNullReceiverTiming(bool virtualCall)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var framework = app.InjectAssembly("System.DispatchFixture" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var owner = framework.InjectType("Tests", "Base", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var derived = framework.InjectType("Tests", "Derived", owner, TypeAttributes.Public);
        var target = owner.InjectMethodContext("Compute", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.NewSlot);
        var overridden = derived.InjectMethodContext("Compute", app.SystemTypes.SystemInt32Type, MethodAttributes.Family | MethodAttributes.Virtual);
        var callers = app.InjectAssembly("DispatchCaller" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var calls = callers.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var run = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, owner);
        FrameworkMethodAccessors.PrepareAssembly(app);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        foreach (var (context, value) in new[] { (target, 42), (overridden, 99) })
        {
            var definition = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            definition.CilMethodBody = new CilMethodBody();
            definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, value);
            definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var before = Image(framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        RecoveredMethodAccessors.Prepare(app);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        run.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(1, OpCode.Call, target, result, receiver) { IsVirtualCall = virtualCall },
            new Instruction(2, OpCode.Return, result)]);
        IlGenerator.GenerateIl(run, run.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        Assert.That(run.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bridge = Image(app.AssembliesByName[FrameworkMethodAccessors.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var original = Image(callers.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var directory = Path.Combine(Path.GetTempPath(), "FrameworkDispatch" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, framework.Name + ".dll"), before);
            File.WriteAllBytes(Path.Combine(directory, FrameworkMethodAccessors.AssemblyName + ".dll"), bridge);
            File.WriteAllBytes(Path.Combine(directory, callers.Name + ".dll"), original);
            var rebuilt = Recompile(directory, callers.Name!, [before, bridge]);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext("FrameworkDispatch" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedFramework = loader.LoadFromStream(new MemoryStream(before));
                    var loadedBridge = loader.LoadFromStream(new MemoryStream(bridge));
                    loader.Resolving += (_, name) => name.Name == framework.Name ? loadedFramework : name.Name == FrameworkMethodAccessors.AssemblyName ? loadedBridge : null;
                    var loaded = loader.LoadFromStream(new MemoryStream(image));
                    var execute = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loadedFramework.GetType("Tests.Derived")!);
                    Assert.That(execute.Invoke(null, [instance]), Is.EqualTo(virtualCall ? 99 : 42));
                    if (virtualCall)
                        Assert.That(Assert.Throws<TargetInvocationException>(() => execute.Invoke(null, [null]))!.InnerException, Is.TypeOf<NullReferenceException>());
                    else Assert.That(execute.Invoke(null, [null]), Is.EqualTo(42));
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    [TestCase(false, false, false, false)]
    [TestCase(false, false, true, false)]
    [TestCase(false, true, false, false)]
    [TestCase(true, false, false, false)]
    [TestCase(true, true, false, false)]
    [TestCase(false, false, false, true)]
    [TestCase(false, true, false, true)]
    [TestCase(true, true, false, true)]
    public void FrameworkCallsPreserveGenericOwnersMutableReceiversAndOutAliases(bool valueOwner, bool generic, bool virtualCall, bool genericMethod)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var frameworkName = "System.BridgeFixture" + Guid.NewGuid().ToString("N");
        var framework = app.InjectAssembly(frameworkName, new Version(1, 0, 0, 0));
        var owner = framework.InjectType("Tests", generic ? "Owner`1" : "Owner",
            valueOwner ? app.SystemTypes.SystemValueTypeType : app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | (valueOwner ? TypeAttributes.Sealed | TypeAttributes.SequentialLayout : 0));
        if (generic) owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner));
        var seed = owner.InjectFieldContext("Seed", app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var target = owner.InjectMethodContext("Update", app.SystemTypes.SystemInt32Type, MethodAttributes.Private, reference, reference);
        if (genericMethod)
        {
            var parameter = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
                GenericParameterAttributes.NotNullableValueTypeConstraint, target);
            target.GenericParameters.Add(parameter);
            target.Parameters.Add(new InjectedParameterAnalysisContext("input", new ByRefTypeAnalysisContext(parameter), 0, 2, target));
        }
        MethodAnalysisContext closed = generic || genericMethod ? new ConcreteGenericMethodAnalysisContext(target,
            generic ? [app.SystemTypes.SystemStringType] : [], genericMethod ? [app.SystemTypes.SystemInt32Type] : []) : target;
        var callers = app.InjectAssembly("BridgeCaller" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var calls = callers.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var receiverType = valueOwner ? new ByRefTypeAnalysisContext(closed.DeclaringType!) : closed.DeclaringType!;
        var run = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, receiverType, reference);
        FrameworkMethodAccessors.PrepareAssembly(app);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        original.ParameterDefinitions.Single(parameter => parameter.Sequence == 2).Attributes |= A.ParameterAttributes.Out;
        original.CilMethodBody = new CilMethodBody();
        var il = original.CilMethodBody.Instructions;
        var field = seed.GetExtraData<FieldDefinition>("AsmResolverField")!;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, field); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, field);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ret);
        var before = Image(framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        RecoveredMethodAccessors.Prepare(app);
        Assert.That(Image(framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!), Is.EqualTo(before));
        var method = run.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), receiverType) { ParameterIndex = 0 };
        var input = new LocalVariable("value", new Register(null, "rdx"), reference) { ParameterIndex = 1 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(1, OpCode.Call, closed, result, receiver, input, input) { IsVirtualCall = virtualCall };
        if (genericMethod) call.SetOperands(closed, result, receiver, input, input, input);
        run.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(2, OpCode.Return, result)]);
        IlGenerator.GenerateIl(run, method);
        Assert.That(run.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IMethodDescriptor descriptor
            && descriptor.DeclaringType?.FullName.StartsWith("Cpp2ILInjected.FrameworkMethods", StringComparison.Ordinal) == true), Is.True,
            string.Join(Environment.NewLine, method.CilMethodBody.Instructions));
        var bridge = app.AssembliesByName[FrameworkMethodAccessors.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        Assert.That(bridge.ManifestModule!.GetAllTypes().SelectMany(type => type.Methods)
            .Count(candidate => candidate.IsPublic && (candidate.Name == "Invoke" || candidate.Name == "InvokeVirtual")), Is.EqualTo(1));
        var bridgeImage = Image(bridge);
        var originalCaller = Image(callers.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var directory = Path.Combine(Path.GetTempPath(), "FrameworkBridge" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, frameworkName + ".dll"), before);
            File.WriteAllBytes(Path.Combine(directory, bridge.Name + ".dll"), bridgeImage);
            File.WriteAllBytes(Path.Combine(directory, callers.Name + ".dll"), originalCaller);
            var rebuilt = Recompile(directory, callers.Name!, [before, bridgeImage]);
            foreach (var bytes in new[] { originalCaller, rebuilt })
            {
                var loader = new AssemblyLoadContext("FrameworkBridge" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    var loadedFramework = loader.LoadFromStream(new MemoryStream(before));
                    var loadedBridge = loader.LoadFromStream(new MemoryStream(bridgeImage));
                    loader.Resolving += (_, name) => name.Name == frameworkName ? loadedFramework : name.Name == FrameworkMethodAccessors.AssemblyName ? loadedBridge : null;
                    var loaded = loader.LoadFromStream(new MemoryStream(bytes));
                    var type = loadedFramework.GetType(generic ? "Tests.Owner`1" : "Tests.Owner")!;
                    if (generic) type = type.MakeGenericType(typeof(string));
                    Assert.That(type.GetMethod("Update", BindingFlags.NonPublic | BindingFlags.Instance)!.IsPrivate, Is.True);
                    var execute = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    var storage = type.GetField("Seed")!;
                    foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue, 0x12345678 })
                    {
                        var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                        storage.SetValue(instance, 19);
                        object[] arguments = [instance, value];
                        Assert.That(execute.Invoke(null, arguments), Is.EqualTo(unchecked(2 * (value + 11))));
                        Assert.That(arguments[1], Is.EqualTo(unchecked(value + 11)));
                        Assert.That(storage.GetValue(arguments[0]), Is.EqualTo(20));
                    }
                    if (!valueOwner)
                    {
                        object?[] arguments = [null, 7];
                        Assert.That(Assert.Throws<TargetInvocationException>(() => execute.Invoke(null, arguments))!.InnerException, Is.TypeOf<NullReferenceException>());
                        Assert.That(arguments[1], Is.EqualTo(7));
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    internal static byte[] Image(AssemblyDefinition assembly)
    {
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); return stream.ToArray();
    }

    internal static byte[] Recompile(string directory, string name, byte[][] dependencies)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var path = Path.Combine(directory, name + ".dll");
        var resolver = new UniversalAssemblyResolver(path, false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime); resolver.AddSearchDirectory(directory);
        using var pe = new PEFile(path);
        var source = new CSharpDecompiler(pe, resolver, new ICSharpCode.Decompiler.DecompilerSettings { AlwaysUseGlobal = true }).DecompileWholeModuleAsString();
        // The unchanged framework reference image uses Unity's mscorlib scope.
        // Its host facade forwards those same CLR types to System.Private.CoreLib.
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "mscorlib.dll" }
            .Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)))
            .Concat(dependencies.Select(bytes => MetadataReference.CreateFromImage(bytes)));
        var compilation = CSharpCompilation.Create(name + "Source", [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var image = new MemoryStream(); var result = compilation.Emit(image);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + Environment.NewLine + source);
        return image.ToArray();
    }
}
