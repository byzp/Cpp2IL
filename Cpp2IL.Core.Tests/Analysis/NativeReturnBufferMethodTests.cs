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
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReturnBufferMethodTests
{
    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void NativeEntryKeepsUnwrittenFieldsAndReturnsTheOriginalBufferAlias(bool complete, bool generic)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        var assembly = new AssemblyDefinition("NativeReturnBuffer" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("NativeReturnBuffer.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType")); module.TopLevelTypes.Add(value);
        vector.PutExtraData("AsmResolverType", value);
        foreach (var field in fields)
        {
            var member = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", vector,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, []);
        if (generic) target.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            Reflection.GenericParameterAttributes.ReferenceTypeConstraint, target));
        var targetDefinition = new MethodDefinition("Target", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(value.ToTypeSignature(), generic ? 1 : 0, []));
        if (generic) targetDefinition.GenericParameters.Add(new GenericParameter("T", IlAttributes.GenericParameterAttributes.ReferenceTypeConstraint));
        owner.Methods.Add(targetDefinition); target.PutExtraData("AsmResolverMethod", targetDefinition);
        var targetBytes = Convert.FromHexString("c7010000803f" + (complete ? "c7410400000040c7410800004040" : "") + "4889c8c3");
        Lift(target, targetBytes); IlGenerator.GenerateIl(target, targetDefinition);
        if (complete) Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        else Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Has.Some.Contains("unproven buffer initialization"));
        Assert.That(target.AnalysisWarnings, Is.Empty);
        var helper = NativeReturnBufferMethods.GetDefinition(target);
        var alias = new MethodDefinition("Alias", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(value.ToTypeSignature(), [value.ToTypeSignature().MakeByReferenceType()])); owner.Methods.Add(alias);
        alias.CilMethodBody = new CilMethodBody();
        alias.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        alias.CilMethodBody.Instructions.Add(CilOpCodes.Call, generic ? helper.MakeGenericInstanceMethod([module.CorLibTypeFactory.String]) : helper);
        alias.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_R4, -4.5f); alias.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, value.Fields[1]);
        alias.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); alias.CilMethodBody.Instructions.Add(CilOpCodes.Ldobj, value);
        alias.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var callerBytes = Convert.FromHexString("534883ec304889cbf30f1003f30f11442420f30f104304f30f11442424f30f104308f30f11442428488d4c2420e84e000000c74004000090c0f30f10442420f30f1103f30f10442424f30f114304f30f10442428f30f1143084883c4305bc3");
        var plainCallerBytes = callerBytes.Take(50).Concat(callerBytes.Skip(57)).ToArray();
        app.MethodsByAddress[128] = [generic ? target.MakeGenericInstanceMethod(app.SystemTypes.SystemStringType) : target];
        try
        {
            foreach (var useAlias in new[] { false, true })
            {
                var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, useAlias ? "RunAlias" : "Run", app.SystemTypes.SystemVoidType,
                    Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [new ByRefTypeAnalysisContext(vector)]);
                var callerDefinition = new MethodDefinition(caller.Name, IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                    MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [value.ToTypeSignature().MakeByReferenceType()])); owner.Methods.Add(callerDefinition);
                Lift(caller, useAlias ? callerBytes : plainCallerBytes); IlGenerator.GenerateIl(caller, callerDefinition);
                Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(caller.AnalysisWarnings, Is.Empty);
            }
        }
        finally { app.MethodsByAddress.Remove(128); }
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var rebuilt = Recompile(image);
        var originalBodies = module.GetAllTypes().SelectMany(type => type.Methods).ToDictionary(method => method, method => method.CilMethodBody);
        foreach (var method in originalBodies.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2ILReturnBufferStream" + Guid.NewGuid().ToString("N"));
        byte[] streamed;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], directory, releaseMethodBodies: true, fillOneMethod: method =>
            {
                if (ReferenceEquals(method, targetDefinition)) IlGenerator.GenerateIl(target, targetDefinition);
                else if (!ReferenceEquals(method, helper)) method.CilMethodBody = originalBodies[method];
            });
            Assert.That(originalBodies.Keys.All(method => method.CilMethodBody == null), Is.True);
            streamed = File.ReadAllBytes(Path.Combine(directory, module.Name!));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
        var streamedSource = Recompile(streamed);
        var aliasBytes = Convert.FromHexString("4883ec28e837000000c74004000090c04883c428c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(targetBytes);
        using var aliasCpu = new X86PointerMemoryTests.NativeProgram(aliasBytes.Concat(Enumerable.Repeat((byte)0x90, 64 - aliasBytes.Length)).Concat(targetBytes).ToArray());
        using var callerCpu = new X86PointerMemoryTests.NativeProgram(plainCallerBytes.Concat(Enumerable.Repeat((byte)0x90, 128 - plainCallerBytes.Length)).Concat(targetBytes).ToArray());
        using var aliasCallerCpu = new X86PointerMemoryTests.NativeProgram(callerBytes.Concat(Enumerable.Repeat((byte)0x90, 128 - callerBytes.Length)).Concat(targetBytes).ToArray());
        var nativeCaller = Marshal.GetDelegateForFunctionPointer<NativeEntry>(callerCpu.Address);
        var nativeAliasCaller = Marshal.GetDelegateForFunctionPointer<NativeEntry>(aliasCallerCpu.Address);
        var native = Marshal.GetDelegateForFunctionPointer<NativeEntry>(cpu.Address);
        var nativeAlias = Marshal.GetDelegateForFunctionPointer<NativeEntry>(aliasCpu.Address);
        foreach (var binary in new[] { image, rebuilt, streamed, streamedSource })
        {
            var loaded = Reflection.Assembly.Load(binary); var type = loaded.GetType("Tests.Value")!; var calls = loaded.GetType("Tests.Calls")!;
            foreach (var seed in new[] { new[] { 0, 0, 0 }, new[] { -1, int.MinValue, 0x7fc01234 }, new[] { 0x3f800000, 0x7f800000, 1 } })
            foreach (var useAlias in new[] { false, true })
            {
                var buffer = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type); var storage = Marshal.AllocHGlobal(12);
                try
                {
                    for (var index = 0; index < fields.Length; index++)
                    {
                        type.GetField(fields[index].Name)!.SetValue(buffer, BitConverter.Int32BitsToSingle(seed[index]));
                        Marshal.WriteInt32(storage, index * 4, seed[index]);
                    }
                    Assert.That((useAlias ? nativeAlias : native)(storage), Is.EqualTo(storage));
                    object[] arguments = [buffer];
                    var entry = calls.GetMethod(useAlias ? "Alias" : helper.Name!.ToString())!;
                    if (generic && !useAlias) entry = entry.MakeGenericMethod(typeof(string));
                    var result = entry.Invoke(null, arguments)!;
                    foreach (var field in fields)
                    {
                        var expected = Marshal.ReadInt32(storage, field.Offset);
                        Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(field.Name)!.GetValue(arguments[0])!), Is.EqualTo(expected));
                        Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(field.Name)!.GetValue(result)!), Is.EqualTo(expected));
                    }
                    for (var index = 0; index < fields.Length; index++)
                    {
                        type.GetField(fields[index].Name)!.SetValue(buffer, BitConverter.Int32BitsToSingle(seed[index]));
                        Marshal.WriteInt32(storage, index * 4, seed[index]);
                    }
                    _ = (useAlias ? nativeAliasCaller : nativeCaller)(storage);
                    arguments = [buffer]; calls.GetMethod(useAlias ? "RunAlias" : "Run")!.Invoke(null, arguments);
                    foreach (var field in fields)
                        Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(field.Name)!.GetValue(arguments[0])!),
                            Is.EqualTo(Marshal.ReadInt32(storage, field.Offset)), "native caller stack field " + field.Name);
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
            if (!complete) continue; // Only the seeded native entry has defined untouched fields.
            var publicEntry = calls.GetMethod("Target")!;
            if (generic) publicEntry = publicEntry.MakeGenericMethod(typeof(string));
            var publicValue = publicEntry.Invoke(null, null)!;
            Assert.That((float)type.GetField("x")!.GetValue(publicValue)!, Is.EqualTo(1f));
            Assert.That((float)type.GetField("y")!.GetValue(publicValue)!, Is.EqualTo(complete ? 2f : 0f));
            Assert.That((float)type.GetField("z")!.GetValue(publicValue)!, Is.EqualTo(complete ? 3f : 0f));
        }
    }

    [TestCase(0, false)]
    [TestCase(0, true)]
    [TestCase(4, false)]
    [TestCase(4, true)]
    public void AnUnseededCallerMayOnlyReadBytesActuallyWrittenByTheNativeCallee(int offset, bool complete)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("UnseededReturn" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("UnseededReturn.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType")); module.TopLevelTypes.Add(value); vector.PutExtraData("AsmResolverType", value);
        foreach (var field in vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset))
        {
            var definition = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", vector, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, []);
        var targetDefinition = new MethodDefinition("Target", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(value.ToTypeSignature()));
        owner.Methods.Add(targetDefinition); target.PutExtraData("AsmResolverMethod", targetDefinition);
        var targetBytes = Convert.FromHexString("c7010000803f" + (complete ? "c7410400000040c7410800004040" : "") + "4889c8c3");
        Lift(target, targetBytes); IlGenerator.GenerateIl(target, targetDefinition); app.MethodsByAddress[128] = [target];
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, []);
        var callerBytes = Convert.FromHexString("4883ec38488d4c2420e872000000f30f104424" + (0x20 + offset).ToString("X2") + "4883c438c3");
        try
        {
            if (!complete && offset != 0)
            {
                Assert.That(() => Lift(caller, callerBytes), Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized stack byte"));
                return;
            }
            Lift(caller, callerBytes);
        }
        finally { app.MethodsByAddress.Remove(128); }
        var definitionRun = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Single));
        owner.Methods.Add(definitionRun); IlGenerator.GenerateIl(caller, definitionRun);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(caller.AnalysisWarnings, Is.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var source = Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(callerBytes.Concat(Enumerable.Repeat((byte)0x90, 128 - callerBytes.Length)).Concat(targetBytes).ToArray());
        var expected = Marshal.GetDelegateForFunctionPointer<NativeScalar>(cpu.Address)();
        foreach (var binary in new[] { image, source })
            Assert.That(Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, null), Is.EqualTo(expected));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NativeBufferCallsKeepVirtualAndExplicitInterfaceDispatch(bool explicitImplementation)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        var assembly = new AssemblyDefinition("BufferDispatch" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("BufferDispatch.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType")); module.TopLevelTypes.Add(value); vector.PutExtraData("AsmResolverType", value);
        foreach (var field in fields)
        {
            var definition = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var declaringAssembly = app.AssembliesByName["Assembly-CSharp"];
        var baseContext = declaringAssembly.InjectType("Tests", "Base", app.SystemTypes.SystemObjectType,
            Reflection.TypeAttributes.Public | (explicitImplementation ? Reflection.TypeAttributes.Interface | Reflection.TypeAttributes.Abstract : 0));
        var derivedContext = declaringAssembly.InjectType("Tests", "Derived", explicitImplementation ? app.SystemTypes.SystemObjectType : baseContext, Reflection.TypeAttributes.Public);
        var declaration = baseContext.InjectMethodContext("Get", vector, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Virtual | Reflection.MethodAttributes.NewSlot
            | (explicitImplementation ? Reflection.MethodAttributes.Abstract : 0));
        var implementation = derivedContext.InjectMethodContext(explicitImplementation ? "Tests.Base.Get" : "Get", vector,
            (explicitImplementation ? Reflection.MethodAttributes.Private | Reflection.MethodAttributes.Final | Reflection.MethodAttributes.NewSlot : Reflection.MethodAttributes.Public)
            | Reflection.MethodAttributes.Virtual);
        implementation.Overrides.Add(declaration);
        var baseType = new TypeDefinition("Tests", "Base", IlAttributes.TypeAttributes.Public
            | (explicitImplementation ? IlAttributes.TypeAttributes.Interface | IlAttributes.TypeAttributes.Abstract : 0), explicitImplementation ? null : module.CorLibTypeFactory.Object.Type);
        var derivedType = new TypeDefinition("Tests", "Derived", IlAttributes.TypeAttributes.Public, explicitImplementation ? module.CorLibTypeFactory.Object.Type : baseType);
        module.TopLevelTypes.Add(baseType); module.TopLevelTypes.Add(derivedType); baseContext.PutExtraData("AsmResolverType", baseType); derivedContext.PutExtraData("AsmResolverType", derivedType);
        var baseMethod = new MethodDefinition("Get", (IlAttributes.MethodAttributes)declaration.Attributes, MethodSignature.CreateInstance(value.ToTypeSignature())); baseType.Methods.Add(baseMethod);
        var derivedMethod = new MethodDefinition(implementation.Name, (IlAttributes.MethodAttributes)implementation.Attributes, MethodSignature.CreateInstance(value.ToTypeSignature())); derivedType.Methods.Add(derivedMethod);
        declaration.PutExtraData("AsmResolverMethod", baseMethod); implementation.PutExtraData("AsmResolverMethod", derivedMethod);
        if (explicitImplementation)
        {
            derivedType.Interfaces.Add(new InterfaceImplementation(baseType));
            derivedType.MethodImplementations.Add(new MethodImplementation(baseMethod, derivedMethod));
        }
        NativeReturnBufferMethods.Prepare(app, method => ReferenceEquals(method.DeclaringModule, module));
        var baseBytes = Convert.FromHexString("c7010000803f4889c8c3");
        var derivedBytes = Convert.FromHexString("c70100000040c74108000040404889c8c3");
        if (!explicitImplementation) { Lift(declaration, baseBytes); IlGenerator.GenerateIl(declaration, baseMethod); }
        Lift(implementation, derivedBytes); IlGenerator.GenerateIl(implementation, derivedMethod);
        var callerType = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(callerType);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Invoke", app.SystemTypes.SystemVoidType, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static,
            [baseContext, new ByRefTypeAnalysisContext(vector)]);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), baseContext) { ParameterIndex = 0 };
        var buffer = new LocalVariable("buffer", new Register(null, "rdx"), new ByRefTypeAnalysisContext(vector)) { ParameterIndex = 1 };
        caller.Locals = [receiver, buffer]; caller.ParameterLocals = [receiver, buffer];
        caller.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.CallVoid, declaration, receiver, buffer) { IsVirtualCall = true, HasNativeReturnBuffer = true }, new Instruction(1, OpCode.Return)]);
        var invoke = new MethodDefinition("Invoke", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [baseType.ToTypeSignature(), value.ToTypeSignature().MakeByReferenceType()])); callerType.Methods.Add(invoke);
        IlGenerator.GenerateIl(caller, invoke);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var rebuilt = Recompile(binary);
        using var baseCpu = new X86PointerMemoryTests.NativeProgram(baseBytes); using var derivedCpu = new X86PointerMemoryTests.NativeProgram(derivedBytes);
        foreach (var image in new[] { binary, rebuilt })
        {
            var loaded = Reflection.Assembly.Load(image); var valueType = loaded.GetType("Tests.Value")!;
            foreach (var derived in explicitImplementation ? new[] { true } : new[] { false, true })
            {
                var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loaded.GetType(derived ? "Tests.Derived" : "Tests.Base")!);
                var seed = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(valueType); var storage = Marshal.AllocHGlobal(12);
                try
                {
                    for (var index = 0; index < fields.Length; index++)
                    {
                        valueType.GetField(fields[index].Name)!.SetValue(seed, BitConverter.Int32BitsToSingle(-index - 1)); Marshal.WriteInt32(storage, index * 4, -index - 1);
                    }
                    _ = Marshal.GetDelegateForFunctionPointer<NativeEntry>((derived ? derivedCpu : baseCpu).Address)(storage);
                    object[] arguments = [instance, seed]; loaded.GetType("Tests.Calls")!.GetMethod("Invoke")!.Invoke(null, arguments);
                    foreach (var field in fields)
                        Assert.That(BitConverter.SingleToInt32Bits((float)valueType.GetField(field.Name)!.GetValue(arguments[1])!), Is.EqualTo(Marshal.ReadInt32(storage, field.Offset)));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [Test]
    public void FailedNativeEntryGenerationDiscardsUnboundBranchLabelsAndKeepsTheFailureStatus()
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("FailedBuffer" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FailedBuffer.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType")); module.TopLevelTypes.Add(value); vector.PutExtraData("AsmResolverType", value);
        var field = vector.Fields.Single(candidate => candidate.Name == "x");
        var member = new FieldDefinition("x", IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single); value.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", vector, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemBooleanType]);
        var definition = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(value.ToTypeSignature(), [module.CorLibTypeFactory.Boolean])); owner.Methods.Add(definition); method.PutExtraData("AsmResolverMethod", definition);
        var buffer = new LocalVariable("returnBuffer", new Register(null, "rcx"), vector);
        var condition = new LocalVariable("condition", new Register(null, "rdx"), app.SystemTypes.SystemBooleanType) { ParameterIndex = 0 };
        method.Locals = [buffer, condition]; method.ParameterLocals = [condition];
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.ConditionalJump, new Immediate(3), condition),
            new Instruction(1, OpCode.Move, new FieldReference(field, buffer, 0), new FloatLiteral(1f)),
            new Instruction(2, OpCode.Jump, new Immediate(4)), new Instruction(3, OpCode.Throw, new StringLiteral("unrecovered exception")),
            new Instruction(4, OpCode.Return, buffer),
        ]);
        method.ConvertedIsil = method.ControlFlowGraph.Instructions;
        new RecoveryOutput().Fill(definition, method);
        Assert.That(method.GetExtraData<string>("IlRecoveryStatus"), Does.StartWith("Failed:").And.Contains("Cannot recover throwing"));
        Assert.That(NativeReturnBufferMethods.GetDefinition(method).CilMethodBody, Is.Null, "Incomplete CIL is not a recovered helper implementation");
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var restored = ModuleDefinition.FromBytes(image).GetAllTypes().SelectMany(type => type.Methods).Single(candidate => candidate.Name == NativeReturnBufferMethods.GetDefinition(method).Name);
        Assert.That(restored.CilMethodBody, Is.Null);
    }

    private sealed class RecoveryOutput : AsmResolverDllOutputFormatIlRecovery
    {
        internal void Fill(MethodDefinition definition, MethodAnalysisContext method) => base.FillMethodBody(definition, method);
    }

    internal static void Lift(MethodAnalysisContext method, byte[] bytes)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); var native = new List<Native.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet(); method.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(method, native));
        method.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(method); StackAnalyzer.Analyze(method);
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph); SsaForm.Build(method); LocalVariables.CreateAll(method);
        FlagConditionRecovery.Run(method); DeadCodeEliminator.Run(method); MetadataResolver.ResolveAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); FloatLiteralRecovery.Run(method);
        CallArgumentTrimmer.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
    }

    internal static byte[] Recompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("NativeReturnBuffer.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("NativeReturnBuffer.dll", new MemoryStream(image));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("NativeReturnSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source); return output.ToArray();
    }
    private delegate IntPtr NativeEntry(IntPtr buffer);
    private delegate float NativeScalar();
}
