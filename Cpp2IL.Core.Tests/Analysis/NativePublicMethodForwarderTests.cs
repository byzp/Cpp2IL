using System;
using System.Collections.Generic;
using System.Linq;
using System.IO;
using System.Reflection;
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
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using R = Iced.Intel.Register;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativePublicMethodForwarderTests
{
    private const string Dispatcher = "498b40204c8b80c00000004d8b8080000000498b4008ffe0";

    [Test]
    public void SeparatelyResolvedGenericOwnersPreserveAnUnfusedFrameworkConstructor()
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var owner = new GenericInstanceTypeAnalysisContext(definition, [app.SystemTypes.SystemInt32Type]);
        var declaration = definition.Methods.Single(method => method.Name == ".ctor" && method.Parameters is [{ ParameterType.FullName: "System.Int32" }]);
        var constructor = new ConcreteGenericMethodAnalysisContext(declaration, [app.SystemTypes.SystemInt32Type], []);
        Assert.That(constructor.DeclaringType, Is.Not.SameAs(owner));
        var value = new LocalVariable("value", new Register(null, "rcx"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 0 };
        var instance = new LocalVariable("instance", new Register(null, "rax"), owner);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Create", owner, MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt32Type])
        {
            Locals = [value, instance], ParameterLocals = [value], ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.RunClassConstructor, owner), new Instruction(1, OpCode.Newobj, instance, owner),
                new Instruction(2, OpCode.MemoryBarrier), new Instruction(3, OpCode.CallVoid, constructor, instance, value), new Instruction(4, OpCode.Return, instance)]),
        };
        var assembly = new AssemblyDefinition("GenericConstructor" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("GenericConstructor.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        ExistingObjectConstructorEmitter.Prepare(module);
        var type = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Create", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(owner.ToTypeSignature(), [module.CorLibTypeFactory.Int32])); type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IMethodDescriptor descriptor
            && descriptor.DeclaringType!.FullName == "Cpp2ILInjected.ExistingObjectConstructor"), Is.True);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("GenericConstructor.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("GenericConstructor.dll", new MemoryStream(image));
        var source = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("GenericConstructorSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Runtime.Serialization.Formatters.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var rebuilt = new MemoryStream(); var emitted = compilation.Emit(rebuilt);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source);
        foreach (var bytes in new[] { image, rebuilt.ToArray() })
        {
            var create = System.Reflection.Assembly.Load(bytes).GetType("Tests.Calls")!.GetMethod("Create")!;
            foreach (var capacity in new[] { 0, 1, 17, 1024 })
            {
                var list = (List<int>)create.Invoke(null, [capacity])!; Assert.That(list.Capacity, Is.EqualTo(capacity)); Assert.That(list.Count, Is.Zero);
                list.Add(41); Assert.That(list[0], Is.EqualTo(41));
            }
            var failure = Assert.Throws<TargetInvocationException>(() => create.Invoke(null, [-1]));
            Assert.That(failure!.InnerException, Is.TypeOf<ArgumentOutOfRangeException>());
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CompleteDispatcherAndPublicEntryPreserveNativeStateAndReferenceArguments(bool byReference)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var contextOwner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameterType = byReference ? new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type) : app.SystemTypes.SystemInt32Type;
        var targetContext = new Method(contextOwner, "Update", parameterType, MethodAttributes.Private, 0x5000);
        var publicContext = new Method(contextOwner, "Forward", parameterType, MethodAttributes.Public, 0x6000);
        var receiver = new LocalVariable("this", new Register(null, "rcx"), contextOwner) { IsThis = true };
        var parameter = new LocalVariable("value", new Register(null, "rdx"), parameterType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        publicContext.ParameterLocals = [receiver, parameter];
        publicContext.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, targetContext, result, receiver, parameter), new Instruction(1, OpCode.Return, result)]);
        Assert.That(NativePublicMethodForwarders.IsForwardingGraph(publicContext, targetContext), Is.True);
        Assert.That(NativePublicMethodForwarders.IsMethodInfoDispatcher(Decode(Dispatcher), [R.RCX, R.RDX], R.R8), Is.True);
        var assembly = new AssemblyDefinition("PublicForwarder" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PublicForwarder.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Owner", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner); contextOwner.PutExtraData("AsmResolverType", owner);
        var counter = new FieldDefinition("Counter", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); owner.Fields.Add(counter);
        var signature = MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32,
            [byReference ? module.CorLibTypeFactory.Int32.MakeByReferenceType() : module.CorLibTypeFactory.Int32]);
        var target = new MethodDefinition("Update", A.MethodAttributes.Private, signature); owner.Methods.Add(target); targetContext.PutExtraData("AsmResolverMethod", target);
        target.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        var value = new CilLocalVariable(module.CorLibTypeFactory.Int32); target.CilMethodBody.LocalVariables.Add(value);
        var il = target.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, counter); il.Add(CilOpCodes.Ldarg_1); if (byReference) il.Add(CilOpCodes.Ldind_I4);
        il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, value); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Stfld, counter);
        if (byReference) { il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Stind_I4); }
        il.Add(CilOpCodes.Ldloc, value); il.Add(CilOpCodes.Ret);
        var publicEntry = new MethodDefinition("Forward", A.MethodAttributes.Public, signature); owner.Methods.Add(publicEntry); publicContext.PutExtraData("AsmResolverMethod", publicEntry);
        publicEntry.CilMethodBody = new CilMethodBody(); publicEntry.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); publicEntry.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        publicEntry.CilMethodBody.Instructions.Add(CilOpCodes.Call, target); publicEntry.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var callerContext = new InjectedMethodAnalysisContext(contextOwner, "Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, [contextOwner, parameterType]);
        var instance = new LocalVariable("instance", new Register(null, "rcx"), contextOwner) { ParameterIndex = 0 };
        var input = new LocalVariable("input", new Register(null, "rdx"), parameterType) { ParameterIndex = 1 };
        callerContext.Locals = [instance, input, result]; callerContext.ParameterLocals = [instance, input];
        callerContext.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, publicContext, result, instance, input), new Instruction(1, OpCode.Return, result)]);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [owner.ToTypeSignature(), signature.ParameterTypes[0]])); calls.Methods.Add(run);
        IlGenerator.GenerateIl(callerContext, run);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var targetCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(byReference ? "8b020341108902894110c3" : "8b411001d0894110c3"));
        using var publicCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(Dispatcher));
        var privateCall = Marshal.GetDelegateForFunctionPointer<NativeRun>(targetCpu.Address);
        var publicCall = Marshal.GetDelegateForFunctionPointer<NativeRun>(publicCpu.Address);
        var nativeInfo = Marshal.AllocHGlobal(64); var klass = Marshal.AllocHGlobal(256); var rgctx = Marshal.AllocHGlobal(256); var callee = Marshal.AllocHGlobal(64); var storage = Marshal.AllocHGlobal(64);
        try
        {
            Marshal.WriteIntPtr(nativeInfo, 0x20, klass); Marshal.WriteIntPtr(klass, 0xc0, rgctx); Marshal.WriteIntPtr(rgctx, 0x80, callee); Marshal.WriteIntPtr(callee, 8, targetCpu.CodeAddress);
            foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(bytes); var type = loaded.GetType("Tests.Owner")!; var method = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                Assert.That(type.GetMethod("Update", BindingFlags.Instance | BindingFlags.NonPublic)!.IsPrivate, Is.True);
                foreach (var initial in new[] { 0, -1, int.MinValue, int.MaxValue, 0x12345678 })
                foreach (var argument in new[] { 0, -1, int.MinValue, int.MaxValue, 0x76543210 })
                {
                    var before = Enumerable.Range(0, 64).Select(i => (byte)(i * 17 + 7)).ToArray(); BitConverter.GetBytes(initial).CopyTo(before, 16); BitConverter.GetBytes(argument).CopyTo(before, 40);
                    Marshal.Copy(before, 0, storage, 64); var nativeArgument = byReference ? (storage + 40).ToInt64() : argument;
                    var expected = privateCall(storage, nativeArgument, nativeInfo); var privateAfter = new byte[64]; Marshal.Copy(storage, privateAfter, 0, 64);
                    Marshal.Copy(before, 0, storage, 64); Assert.That(publicCall(storage, nativeArgument, nativeInfo), Is.EqualTo(expected));
                    var publicAfter = new byte[64]; Marshal.Copy(storage, publicAfter, 0, 64); Assert.That(publicAfter, Is.EqualTo(privateAfter));
                    var expectedBytes = before.ToArray(); BitConverter.GetBytes(unchecked(initial + argument)).CopyTo(expectedBytes, 16);
                    if (byReference) BitConverter.GetBytes(unchecked(initial + argument)).CopyTo(expectedBytes, 40);
                    Assert.That(publicAfter, Is.EqualTo(expectedBytes));
                    var managed = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type); type.GetField("Counter")!.SetValue(managed, initial);
                    object[] arguments = [managed, argument]; Assert.That(method.Invoke(null, arguments), Is.EqualTo(expected));
                    Assert.That(type.GetField("Counter")!.GetValue(managed), Is.EqualTo(Marshal.ReadInt32(storage, 16)));
                    if (byReference) Assert.That(arguments[1], Is.EqualTo(Marshal.ReadInt32(storage, 40)));
                }
            }
        }
        finally { foreach (var pointer in new[] { nativeInfo, klass, rgctx, callee, storage }) Marshal.FreeHGlobal(pointer); }
    }

    [TestCase("extra read")]
    [TestCase("argument overwrite")]
    [TestCase("callee saved overwrite")]
    [TestCase("wrong metadata")]
    [TestCase("scaled metadata")]
    [TestCase("segment")]
    [TestCase("extra return")]
    public void ADispatcherCannotHideExtraEffectsOrAnAlteredArgument(string kind)
    {
        var bytes = Convert.FromHexString(Dispatcher);
        if (kind == "extra read") bytes = Convert.FromHexString("8b09").Concat(bytes).ToArray();
        if (kind == "argument overwrite") bytes[1] = 0x88;
        if (kind == "callee saved overwrite") { bytes[2] = 0x58; bytes[6] = 0x83; }
        if (kind == "wrong metadata") bytes[3] = 0x28;
        if (kind == "scaled metadata") bytes = Convert.FromHexString("498b40204c8b80c00000004f8b849080000000498b4008ffe0");
        if (kind == "segment") bytes = new byte[] { 0x65 }.Concat(bytes).ToArray();
        if (kind == "extra return") bytes = bytes.Concat(new byte[] { 0xc3 }).ToArray();
        var body = Decode(Convert.ToHexString(bytes));
        Assert.That(NativePublicMethodForwarders.IsMethodInfoDispatcher(body, [R.RCX, R.RDX], R.R8), Is.False);
    }

    [TestCase("constant")]
    [TestCase("truncated")]
    [TestCase("wrong return")]
    [TestCase("wrong target")]
    [TestCase("extra effect")]
    public void ForwardingRequiresTheExactTargetArgumentBitsAndReturnedValue(string kind)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var owner = app.SystemTypes.SystemObjectType;
        var target = new Method(owner, "Update", app.SystemTypes.SystemInt32Type, MethodAttributes.Private, 0x5000);
        var method = new Method(owner, "Forward", app.SystemTypes.SystemInt32Type, MethodAttributes.Public, 0x6000);
        var receiver = new LocalVariable("this", new Register(null, "rcx"), owner) { IsThis = true };
        var input = new LocalVariable("input", new Register(null, "rdx"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type); method.ParameterLocals = [receiver, input];
        var argument = new LocalVariable("argument", new Register(null, "temp"), app.SystemTypes.SystemInt64Type);
        var call = new Instruction(1, OpCode.Call, kind == "wrong target" ? new Method(owner, "Other", input.Type!, MethodAttributes.Private, 0x7000) : target,
            result, receiver, kind == "constant" ? new Immediate(17) : kind == "truncated" ? argument : input);
        var body = new List<Instruction>();
        if (kind == "truncated") body.Add(new Instruction(0, OpCode.IntegerExtract, argument, input, new Immediate(16), new Immediate(0), new Immediate(0)));
        if (kind == "extra effect") body.Add(new Instruction(0, OpCode.NullCheck, receiver));
        body.Add(call); body.Add(new Instruction(2, OpCode.Return, kind == "wrong return" ? input : result)); method.ControlFlowGraph = new ISILControlFlowGraph(body);
        Assert.That(NativePublicMethodForwarders.IsForwardingGraph(method, target), Is.False);
    }

    private static Iced.Intel.Instruction[] Decode(string hex)
    {
        var bytes = Convert.FromHexString(hex); var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var body = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode()); return body.ToArray();
    }

    private sealed class Method(TypeAnalysisContext owner, string name, TypeAnalysisContext parameter, MethodAttributes access, ulong address)
        : InjectedMethodAnalysisContext(owner, name, owner.AppContext.SystemTypes.SystemInt32Type, access, [parameter])
    { public override ulong UnderlyingPointer => address; }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeRun(IntPtr receiver, long value, IntPtr methodInfo);
}
