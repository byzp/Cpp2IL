using System;
using System.IO;
using System.Linq;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Tests;

public class StreamedAssemblyOutputTests
{
    [Test]
    public void PreparedExistingConstructorKeepsItsCatchHandlerAndTargetInStreamedOutput()
    {
        var assembly = Assembly("StreamConstructor" + Guid.NewGuid().ToString("N")); var module = assembly.ManifestModule!;
        ExistingObjectConstructorEmitter.Prepare(module); var helper = ExistingObjectConstructorEmitter.GetPrepared(module)!;
        var owner = new TypeDefinition("Tests", "Target", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var value = new FieldDefinition("Value", FieldAttributes.Public, module.CorLibTypeFactory.Int32); owner.Fields.Add(value);
        var constructor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32])); owner.Methods.Add(constructor);
        constructor.CilMethodBody = new CilMethodBody(); var ctorIl = constructor.CilMethodBody.Instructions;
        ctorIl.Add(CilOpCodes.Ldarg_0); ctorIl.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        ctorIl.Add(CilOpCodes.Ldarg_0); ctorIl.Add(CilOpCodes.Ldarg_1); ctorIl.Add(CilOpCodes.Stfld, value); ctorIl.Add(CilOpCodes.Ret);
        var run = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static, helper.Signature); owner.Methods.Add(run);
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2IL-StreamConstructor-" + Guid.NewGuid().ToString("N"));
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], directory, releaseMethodBodies: true, fillOneMethod: method =>
            {
                if (!ReferenceEquals(method, run)) return;
                run.CilMethodBody = new CilMethodBody(); var il = run.CilMethodBody.Instructions;
                il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldarg_3);
                il.Add(CilOpCodes.Call, helper); il.Add(CilOpCodes.Ret);
            });
            var image = File.ReadAllBytes(Path.Combine(directory, module.Name!));
            var read = ModuleDefinition.FromBytes(image).GetAllTypes().Single(type => type.FullName == "Cpp2ILInjected.ExistingObjectConstructor").Methods.Single();
            Assert.That(read.CilMethodBody!.ExceptionHandlers, Has.Count.EqualTo(1));
            var loaded = System.Reflection.Assembly.Load(image); var target = loaded.GetType("Tests.Target")!;
            var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(target);
            target.GetMethod("Run")!.Invoke(null, [instance, target, new[] { typeof(int) }, new object[] { -71 }]);
            Assert.That(target.GetField("Value")!.GetValue(instance), Is.EqualTo(-71));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [Test]
    public void PreparedNativeFillRemainsCallableWhenItsCallerIsGeneratedAfterMetadataCollection()
    {
        var assembly = Assembly("StreamFill" + Guid.NewGuid().ToString("N")); var module = assembly.ManifestModule!;
        NativeMemoryFillEmitter.Prepare(module); var helper = NativeMemoryFillEmitter.GetPrepared(module);
        var owner = new TypeDefinition("Tests", "Fill", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var run = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                [module.CorLibTypeFactory.Byte.MakeByReferenceType(), module.CorLibTypeFactory.Byte, module.CorLibTypeFactory.UInt64])); owner.Methods.Add(run);
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2IL-StreamFill-" + Guid.NewGuid().ToString("N"));
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], directory, releaseMethodBodies: true, fillOneMethod: method =>
            {
                if (!ReferenceEquals(method, run)) return;
                run.CilMethodBody = new CilMethodBody(); var il = run.CilMethodBody.Instructions;
                il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Call, helper); il.Add(CilOpCodes.Ret);
            });
            var image = File.ReadAllBytes(Path.Combine(directory, module.Name!));
            var read = ModuleDefinition.FromBytes(image).GetAllTypes().Single(type => type.FullName == "Tests.Fill").Methods.Single();
            Assert.That(read.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call).Operand,
                Is.AssignableTo<IMethodDescriptor>(), "the prepared helper must resolve to a member, not a zero metadata token");
            var fill = (StreamFill)System.Reflection.Assembly.Load(image).GetType("Tests.Fill")!.GetMethod("Run")!.CreateDelegate(typeof(StreamFill));
            byte[] bytes = [17, 18, 19, 20, 21, 22]; fill(ref bytes[1], 0xa5, 4);
            Assert.That(bytes, Is.EqualTo(new byte[] { 17, 0xa5, 0xa5, 0xa5, 0xa5, 22 }));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    private delegate void StreamFill(ref byte destination, byte value, ulong count);

    [Test]
    public void StreamingReleasesBodiesAndKeepsCrossAssemblyCallsAndOriginalStrings()
    {
        var first = Assembly("StreamFirst" + Guid.NewGuid().ToString("N"));
        var second = Assembly("StreamSecond" + Guid.NewGuid().ToString("N"));
        var firstModule = first.ManifestModule!;
        var secondModule = second.ManifestModule!;
        var firstType = new TypeDefinition("Tests", "First", TypeAttributes.Public, firstModule.CorLibTypeFactory.Object.Type);
        var secondType = new TypeDefinition("Tests", "Second", TypeAttributes.Public, secondModule.CorLibTypeFactory.Object.Type);
        firstModule.TopLevelTypes.Add(firstType); secondModule.TopLevelTypes.Add(secondType);
        var getter = new MethodDefinition("Get", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(firstModule.CorLibTypeFactory.String));
        var identity = new MethodDefinition("Identity", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(secondModule.CorLibTypeFactory.String, [secondModule.CorLibTypeFactory.String]));
        firstType.Methods.Add(getter); secondType.Methods.Add(identity);
        const string original = "真实文本 🧩\noriginal second line";
        var outputRoot = Path.Combine(Path.GetTempPath(), "Cpp2IL-Stream-" + Guid.NewGuid().ToString("N"));
        var fills = 0;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([first, second], outputRoot, assembly =>
            {
                fills++;
                if (ReferenceEquals(assembly, first))
                {
                    Assert.That(identity.CilMethodBody, Is.Null, "later method bodies are not allocated before this image is written");
                    getter.CilMethodBody = new CilMethodBody();
                    getter.CilMethodBody.Instructions.Add(CilOpCodes.Ldstr, original);
                    getter.CilMethodBody.Instructions.Add(CilOpCodes.Call, identity);
                    getter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                }
                else
                {
                    Assert.That(getter.CilMethodBody, Is.Null, "earlier IL has been released while signatures stay available");
                    Assert.That(File.Exists(Path.Combine(outputRoot, firstModule.Name!)), Is.True);
                    identity.CilMethodBody = new CilMethodBody();
                    identity.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                    identity.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                }
            }, releaseMethodBodies: true);
            Assert.That(fills, Is.EqualTo(2));
            Assert.That(getter.CilMethodBody, Is.Null);
            Assert.That(identity.CilMethodBody, Is.Null);
            var loadContext = new AssemblyLoadContext("stream-test", isCollectible: true);
            try
            {
                loadContext.LoadFromAssemblyPath(Path.Combine(outputRoot, secondModule.Name!));
                var loaded = loadContext.LoadFromAssemblyPath(Path.Combine(outputRoot, firstModule.Name!));
                Assert.That(loaded.GetType("Tests.First")!.GetMethod("Get")!.Invoke(null, null), Is.EqualTo(original));
            }
            finally { loadContext.Unload(); }
        }
        finally
        {
            if (Directory.Exists(outputRoot)) Directory.Delete(outputRoot, true);
        }
    }

    [Test]
    public void MethodsAreReleasedBeforeNextFillWithForwardGenericCallsAndExceptionHandlersIntact()
    {
        var first = Assembly("MethodStreamFirst" + Guid.NewGuid().ToString("N"));
        var second = Assembly("MethodStreamSecond" + Guid.NewGuid().ToString("N"));
        var module = first.ManifestModule!;
        var otherModule = second.ManifestModule!;
        var type = new TypeDefinition("Tests", "Caller", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var otherType = new TypeDefinition("Tests", "GenericIdentity", TypeAttributes.Public, otherModule.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type); otherModule.TopLevelTypes.Add(otherType);
        var get = new MethodDefinition("Get", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.String));
        var caught = new MethodDefinition("Catch", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.String, [module.CorLibTypeFactory.Int32]));
        var argument = new GenericParameterSignature(GenericParameterType.Method, 0);
        var identity = new MethodDefinition("Identity", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(argument, 1, [argument]));
        identity.GenericParameters.Add(new GenericParameter("T"));
        type.Methods.Add(get); type.Methods.Add(caught); otherType.Methods.Add(identity);
        var methods = new[] { get, caught, identity };
        var outputRoot = Path.Combine(Path.GetTempPath(), "Cpp2IL-Method-Stream-" + Guid.NewGuid().ToString("N"));
        const string original = "原始行为 🧩\nforward generic call";
        const string handled = "原异常处理";
        var fills = 0;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([first, second], outputRoot, releaseMethodBodies: true, fillOneMethod: method =>
            {
                Assert.That(methods.All(m => m.CilMethodBody == null), Is.True, "the prior method's CIL must be gone before this method is recovered");
                fills++;
                method.CilMethodBody = new CilMethodBody();
                var il = method.CilMethodBody.Instructions;
                if (ReferenceEquals(method, get))
                {
                    Assert.That(caught.Signature!.ParameterTypes.Count, Is.EqualTo(1));
                    Assert.That(identity.GenericParameters, Has.Count.EqualTo(1));
                    il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Call, caught);
                    il.Add(CilOpCodes.Call, new MethodSpecification(identity, new GenericInstanceMethodSignature([module.CorLibTypeFactory.String])));
                    il.Add(CilOpCodes.Ret);
                }
                else if (ReferenceEquals(method, caught))
                {
                    var result = new CilLocalVariable(module.CorLibTypeFactory.String); method.CilMethodBody.LocalVariables.Add(result);
                    var success = new CilInstruction(CilOpCodes.Ldstr, original);
                    var handler = new CilInstruction(CilOpCodes.Pop);
                    var finish = new CilInstruction(CilOpCodes.Ldloc, result);
                    var exceptionType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException");
                    var constructor = exceptionType.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
                    il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Brtrue, success.CreateLabel());
                    il.Add(CilOpCodes.Newobj, constructor); il.Add(CilOpCodes.Throw);
                    il.Add(success); il.Add(CilOpCodes.Stloc, result); il.Add(CilOpCodes.Leave, finish.CreateLabel());
                    il.Add(handler); il.Add(CilOpCodes.Ldstr, handled); il.Add(CilOpCodes.Stloc, result); il.Add(CilOpCodes.Leave, finish.CreateLabel());
                    il.Add(finish); il.Add(CilOpCodes.Ret);
                    method.CilMethodBody.ExceptionHandlers.Add(new CilExceptionHandler
                    {
                        HandlerType = CilExceptionHandlerType.Exception,
                        ExceptionType = exceptionType,
                        TryStart = il[0].CreateLabel(), TryEnd = handler.CreateLabel(),
                        HandlerStart = handler.CreateLabel(), HandlerEnd = finish.CreateLabel(),
                    });
                }
                else
                {
                    Assert.That(File.Exists(Path.Combine(outputRoot, module.Name!)), Is.True);
                    il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ret);
                }
            });
            Assert.That(fills, Is.EqualTo(3));
            Assert.That(methods.All(m => m.CilMethodBody == null), Is.True);
            var loadedModule = ModuleDefinition.FromFile(Path.Combine(outputRoot, module.Name!));
            var loadedMethods = loadedModule.GetAllTypes().SelectMany(t => t.Methods).ToList();
            Assert.That(loadedMethods.Single(m => m.Name == "Catch").CilMethodBody!.ExceptionHandlers, Has.Count.EqualTo(1));
            Assert.That(loadedMethods.Single(m => m.Name == "Get").CilMethodBody!.Instructions.Any(i => i.Operand is MethodSpecification), Is.True);
            var loadContext = new AssemblyLoadContext("method-stream-test", isCollectible: true);
            try
            {
                loadContext.LoadFromAssemblyPath(Path.Combine(outputRoot, otherModule.Name!));
                var loaded = loadContext.LoadFromAssemblyPath(Path.Combine(outputRoot, module.Name!)).GetType("Tests.Caller")!;
                Assert.That(loaded.GetMethod("Get")!.Invoke(null, null), Is.EqualTo(original));
                Assert.That(loaded.GetMethod("Catch")!.Invoke(null, [0]), Is.EqualTo(handled));
                Assert.That(loaded.GetMethod("Catch")!.Invoke(null, [1]), Is.EqualTo(original));
            }
            finally { loadContext.Unload(); }
        }
        finally
        {
            if (Directory.Exists(outputRoot)) Directory.Delete(outputRoot, true);
        }
    }

    [Test]
    public void FailedLazyRecoveryReleasesBodiesAndDoesNotPublishAnInvalidAssembly()
    {
        var assembly = Assembly("FailedMethodStream" + Guid.NewGuid().ToString("N"));
        var module = assembly.ManifestModule!;
        var type = new TypeDefinition("Tests", "Failure", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Get", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); type.Methods.Add(method);
        var outputRoot = Path.Combine(Path.GetTempPath(), "Cpp2IL-Method-Failure-" + Guid.NewGuid().ToString("N"));
        try
        {
            var failure = Assert.Catch(() => AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], outputRoot,
                releaseMethodBodies: true, fillOneMethod: target =>
                {
                    target.CilMethodBody = new CilMethodBody(); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                    throw new InvalidOperationException("original recovery failure");
                }));
            Assert.That(failure!.ToString(), Does.Contain("original recovery failure"));
            Assert.That(method.CilMethodBody, Is.Null);
            Assert.That(Directory.GetFiles(outputRoot, "*.dll"), Is.Empty);
        }
        finally
        {
            if (Directory.Exists(outputRoot)) Directory.Delete(outputRoot, true);
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void StreamedRecoveryOutputStillWritesEveryAssemblyAndFullReports(bool lowMemory)
    {
        var savedOptions = Cpp2IlApi.RuntimeOptions;
        Cpp2IlApi.RuntimeOptions = new Cpp2IlRuntimeArgs { LowMemoryMode = lowMemory };
        var app = TestGameLoader.LoadSimple2019Game();
        var outputRoot = Path.Combine(Path.GetTempPath(), "Cpp2IL-Recovery-Stream-" + Guid.NewGuid().ToString("N"));
        try
        {
            new AsmResolverDllOutputFormatIlRecovery().DoOutput(app, outputRoot);
            Assert.That(Directory.GetFiles(outputRoot, "*.dll"), Has.Length.EqualTo(app.Assemblies.Count));
            Assert.That(File.Exists(Path.Combine(outputRoot, "il-generation.tsv")), Is.True);
            Assert.That(app.Assemblies.SelectMany(a => a.Types).SelectMany(t => t.Methods)
                .Select(m => m.GetExtraData<MethodDefinition>("AsmResolverMethod"))
                .Where(m => m != null).All(m => m!.CilMethodBody == null), Is.True);
        }
        finally
        {
            Cpp2IlApi.RuntimeOptions = savedOptions;
            if (Directory.Exists(outputRoot)) Directory.Delete(outputRoot, true);
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AMethodAddedDuringBodyRecoveryCannotBecomeAZeroTokenCall(bool generic)
    {
        var assembly = Assembly("LateMethod" + Guid.NewGuid().ToString("N"));
        var module = assembly.ManifestModule!;
        var type = new TypeDefinition("Tests", "LateMethods", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var run = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        type.Methods.Add(run);
        var outputRoot = Path.Combine(Path.GetTempPath(), "Cpp2IL-Late-Method-" + Guid.NewGuid().ToString("N"));
        try
        {
            var failure = Assert.Catch(() => AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], outputRoot,
                releaseMethodBodies: true, fillOneMethod: method =>
                {
                    var target = new MethodDefinition("Late", MethodAttributes.Public | MethodAttributes.Static,
                        generic ? MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, 1, []) : MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
                    if (generic) target.GenericParameters.Add(new GenericParameter("T"));
                    type.Methods.Add(target);
                    target.CilMethodBody = new CilMethodBody(); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                    method.CilMethodBody = new CilMethodBody();
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Call, generic
                        ? (IMethodDescriptor)target.MakeGenericInstanceMethod([module.CorLibTypeFactory.Int32]) : target);
                    method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
                }));
            Assert.That(failure!.ToString(), Does.Contain("was not prepared before collecting metadata"));
            Assert.That(run.CilMethodBody, Is.Null);
            Assert.That(Directory.GetFiles(outputRoot, "*.dll"), Is.Empty);
        }
        finally { if (Directory.Exists(outputRoot)) Directory.Delete(outputRoot, true); }
    }

    private static AssemblyDefinition Assembly(string name)
    {
        var assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
        assembly.Modules.Add(new ModuleDefinition(name + ".dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))));
        return assembly;
    }
}
