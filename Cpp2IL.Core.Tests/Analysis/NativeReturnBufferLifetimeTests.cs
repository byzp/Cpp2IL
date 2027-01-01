using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReturnBufferLifetimeTests
{
    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void OnlyAProvenWin64IndirectResultAliasesItsHiddenBuffer(bool proven, bool windows)
    {
        var input = new Register(null, "rcx");
        var result = new Register(null, "rax");
        var call = new Instruction(1, OpCode.IndirectCall, new Register(null, "r8"), result, input);
        var read = new Instruction(2, OpCode.Move, new Register(null, "rdx"), new MemoryOperand(result) { WidthBits = 64 });
        var graph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, input, new AddressOf(new StackOffset(-48))),
            call, read, new Instruction(3, OpCode.Return)]);
        var buffers = new System.Collections.Generic.Dictionary<Instruction, IOperand>();
        if (proven) buffers.Add(call, input);
        var states = NativeStackReturnBuffers.StackAddresses(graph, windows, buffers);
        Assert.That(states[read].ContainsKey(result.Number), Is.EqualTo(proven && windows));
        Assert.That(states[read].ContainsKey(input.Number), Is.False);
        Assert.That(call.HasNativeReturnBuffer, Is.False);
        if (proven && windows) Assert.That(states[read][result.Number], Is.EqualTo(-48));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void TheResultAliasUsesTheInputAddressBeforeItsDestinationIsKilled(bool indirect)
    {
        var register = new Register(null, "rax");
        var call = new Instruction(1, indirect ? OpCode.IndirectCall : OpCode.Call, new Immediate(128), register, register)
        { HasNativeReturnBuffer = !indirect };
        var read = new Instruction(2, OpCode.Move, new Register(null, "rcx"), new MemoryOperand(register) { WidthBits = 64 });
        var graph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, register, new AddressOf(new StackOffset(-48))),
            call, read, new Instruction(3, OpCode.Return)]);
        var buffers = new System.Collections.Generic.Dictionary<Instruction, IOperand>();
        if (indirect) buffers.Add(call, register);
        var states = NativeStackReturnBuffers.StackAddresses(graph, true, buffers);
        Assert.That(states[read][register.Number], Is.EqualTo(-48));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void IndirectResultAddressesMustAgreeAtEveryIncomingEdge(bool sameAddress)
    {
        var input = new Register(null, "rcx"); var result = new Register(null, "rax");
        var right = new Instruction(4, OpCode.Move, input, new AddressOf(new StackOffset(sameAddress ? -48 : -64)));
        var leftCall = new Instruction(2, OpCode.IndirectCall, new Register(null, "r8"), result, input);
        var rightCall = new Instruction(5, OpCode.IndirectCall, new Register(null, "r8"), result, input);
        var read = new Instruction(6, OpCode.Move, new Register(null, "rdx"), new MemoryOperand(result) { WidthBits = 64 });
        var graph = new ISILControlFlowGraph([new Instruction(0, OpCode.ConditionalJump, right, new Register(null, "ZF")),
            new Instruction(1, OpCode.Move, input, new AddressOf(new StackOffset(-48))), leftCall,
            new Instruction(3, OpCode.Jump, read), right, rightCall, read, new Instruction(7, OpCode.Return)]);
        var states = NativeStackReturnBuffers.StackAddresses(graph, true,
            new System.Collections.Generic.Dictionary<Instruction, IOperand> { [leftCall] = input, [rightCall] = input });
        Assert.That(states[read].ContainsKey(result.Number), Is.EqualTo(sameAddress));
        if (sameAddress) Assert.That(states[read][result.Number], Is.EqualTo(-48));
    }

    [Test]
    public void AnUnprovenLaterCallKillsTheVolatileResultAlias()
    {
        var input = new Register(null, "rcx"); var result = new Register(null, "rax");
        var first = new Instruction(1, OpCode.IndirectCall, new Register(null, "r8"), result, input);
        var read = new Instruction(3, OpCode.Move, new Register(null, "rdx"), new MemoryOperand(result) { WidthBits = 64 });
        var graph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, input, new AddressOf(new StackOffset(-48))), first,
            new Instruction(2, OpCode.IndirectCall, new Register(null, "r9"), result), read, new Instruction(4, OpCode.Return)]);
        var states = NativeStackReturnBuffers.StackAddresses(graph, true,
            new System.Collections.Generic.Dictionary<Instruction, IOperand> { [first] = input });
        Assert.That(states[read].ContainsKey(result.Number), Is.False);
    }

    [TestCase(true, true, false, true)]
    [TestCase(false, true, false, false)]
    [TestCase(true, false, false, true)]
    [TestCase(true, false, true, false)]
    public void IndirectOutputProofTracksOnlyTheBytesActuallyWritten(bool proven, bool complete, bool tail, bool accepted)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var target = new NativeMethod(app.SystemTypes.SystemObjectType, value,
            Convert.FromHexString("c7010000803f" + (complete ? "c7410400000040c7410800004040" : "") + "4889c8c3"));
        PrepareSummaryBody(target, value, complete, false);
        var storage = new Register(null, "native_stack_buffer_30") { IsStorage = true };
        var call = new Instruction(0, OpCode.IndirectCall, new Register(null, "r8"), new Register(null, "rax"), new AddressOf(storage));
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Read", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Move, new Register(null, "eax"),
            new MemoryOperand(storage, addend: tail ? 8 : 0) { WidthBits = 32 }), new Instruction(2, OpCode.Return)]) };
        var targets = new System.Collections.Generic.Dictionary<Instruction, MethodAnalysisContext>();
        if (proven) targets.Add(call, target);
        var types = new System.Collections.Generic.Dictionary<string, TypeAnalysisContext> { [storage.Name] = value };
        if (accepted) Assert.DoesNotThrow(() => NativeReturnBufferInitialization.Verify(caller, types, targets));
        else Assert.Throws<DecompilerException>(() => NativeReturnBufferInitialization.Verify(caller, types, targets));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AnIndirectCalleeRetainsItsRequiredInputBytes(bool seeded)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var target = new NativeMethod(app.SystemTypes.SystemObjectType, value, Convert.FromHexString("8b4108c7010000803f4889c8c3"));
        PrepareSummaryBody(target, value, false, true);
        var storage = new Register(null, "native_stack_buffer_30") { IsStorage = true };
        var call = new Instruction(1, OpCode.IndirectCall, new Register(null, "r8"), new Register(null, "rax"), new AddressOf(storage));
        var instructions = new System.Collections.Generic.List<Instruction>();
        if (seeded) instructions.Add(new Instruction(0, OpCode.Move, new MemoryOperand(storage, addend: 8) { WidthBits = 32 }, new Immediate(42)));
        instructions.Add(call);
        instructions.Add(new Instruction(2, OpCode.Move, new Register(null, "eax"), new MemoryOperand(storage) { WidthBits = 32 }));
        instructions.Add(new Instruction(3, OpCode.Return));
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Read", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        var targets = new System.Collections.Generic.Dictionary<Instruction, MethodAnalysisContext> { [call] = target };
        var types = new System.Collections.Generic.Dictionary<string, TypeAnalysisContext> { [storage.Name] = value };
        if (seeded) Assert.DoesNotThrow(() => NativeReturnBufferInitialization.Verify(caller, types, targets));
        else Assert.Throws<DecompilerException>(() => NativeReturnBufferInitialization.Verify(caller, types, targets));
    }

    private static void PrepareSummaryBody(MethodAnalysisContext target, TypeAnalysisContext value, bool complete, bool readTail)
    {
        var buffer = new LocalVariable("returnBuffer", new Register(null, "rcx", -1), new ByRefTypeAnalysisContext(value));
        var fields = value.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        var body = new System.Collections.Generic.List<Instruction>();
        if (readTail) body.Add(new Instruction(0, OpCode.Move, new LocalVariable("read", new Register(null, "eax"), fields[2].FieldType),
            new FieldReference(fields[2], buffer, fields[2].Offset)));
        for (var index = 0; index < (complete ? fields.Length : 1); index++)
            body.Add(new Instruction(body.Count, OpCode.Move, new FieldReference(fields[index], buffer, fields[index].Offset), new FloatLiteral(index + 1)));
        body.Add(new Instruction(body.Count, OpCode.Return, buffer));
        target.ControlFlowGraph = new ISILControlFlowGraph(body);
        target.ParameterLocals = [buffer]; target.Locals = [buffer];
    }

    [Test]
    public void DeadBufferReuseKeepsTheCopiedResultAcrossAnIndependentCallAndRecompiledCSharp()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("PrivateBufferReuse" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PrivateBufferReuse.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(value);
        vector.PutExtraData("AsmResolverType", value);
        foreach (var field in vector.Fields.Where(field => !field.IsStatic))
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var targetBytes = Convert.FromHexString("c7010000803fc7410400000040c74108000040404889c8c3");
        var target = new NativeMethod(app.SystemTypes.SystemObjectType, vector, targetBytes);
        var targetDefinition = new MethodDefinition("Target", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(value.ToTypeSignature()));
        owner.Methods.Add(targetDefinition); target.PutExtraData("AsmResolverMethod", targetDefinition);
        NativeReturnBufferMethodTests.Lift(target, targetBytes); IlGenerator.GenerateIl(target, targetDefinition);
        var observer = new NativeObserver(app.SystemTypes.SystemObjectType, app.SystemTypes.SystemVoidType);
        var observerDefinition = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); owner.Methods.Add(observerDefinition);
        observer.PutExtraData("AsmResolverMethod", observerDefinition);
        NativeReturnBufferMethodTests.Lift(observer, [0xc3]); IlGenerator.GenerateIl(observer, observerDefinition);
        var bytes = Convert.FromHexString("4883ec38488d4c2420e872000000f30f1000f30f584004f30f584008f30f1144241048c744242000000000c74424280000000033c9e8c6000000f30f104424104883c438c3");
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []);
        var definition = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Single));
        owner.Methods.Add(definition);
        app.MethodsByAddress[128] = [target]; app.MethodsByAddress[256] = [observer];
        try { NativeReturnBufferMethodTests.Lift(caller, bytes); IlGenerator.GenerateIl(caller, definition); }
        finally { app.MethodsByAddress.Remove(128); app.MethodsByAddress.Remove(256); }
        Assert.That(caller.AnalysisWarnings, Is.Empty);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(caller.ControlFlowGraph!.Instructions.Any(instruction => instruction is { OpCode: OpCode.Move,
            Operands: [MemoryOperand { Base: LocalVariable local }, _] } && local.Register.Name.StartsWith("native_stack_buffer_")), Is.False);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var program = bytes.Concat(Enumerable.Repeat((byte)0x90, 128 - bytes.Length)).Concat(targetBytes)
            .Concat(Enumerable.Repeat((byte)0x90, 256 - 128 - targetBytes.Length)).Append((byte)0xc3).ToArray();
        var original = (byte[])program.Clone();
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<ReadSingle>(cpu.Address);
        Assert.That(native(), Is.EqualTo(6f));
        foreach (var binary in new[] { image, NativeReturnBufferMethodTests.Recompile(image) })
        {
            var run = (Func<float>)R.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Func<float>));
            for (var iteration = 0; iteration < 10; iteration++) Assert.That(run(), Is.EqualTo(native()));
        }
        Assert.That(program, Is.EqualTo(original));
    }

    private sealed class NativeObserver(TypeAnalysisContext owner, TypeAnalysisContext result)
        : InjectedMethodAnalysisContext(owner, "Observe", result, R.MethodAttributes.Public | R.MethodAttributes.Static, [])
    {
        public override ulong UnderlyingPointer => 256;
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float ReadSingle();

    [TestCase("value copy", true)]
    [TestCase("missing producer", false)]
    [TestCase("stale producer", false)]
    [TestCase("ordinary storage", false)]
    [TestCase("parameter", false)]
    [TestCase("live result alias", false)]
    [TestCase("copied address", false)]
    [TestCase("field address", false)]
    [TestCase("observer", false)]
    [TestCase("memory index", false)]
    [TestCase("scalar overwrite", false)]
    [TestCase("different buffer", false)]
    [TestCase("different return type", false)]
    [TestCase("same name in another scope", false)]
    public void PrivateBufferProofRejectsEverySurvivingAddressObserver(string reason, bool accepted)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var storage = new LocalVariable("buffer", new Register(null, reason == "ordinary storage" ? "scratch" : "native_stack_buffer_30")
            { IsStorage = true }, value) { ParameterIndex = reason == "parameter" ? 0 : null };
        var alias = new LocalVariable("alias", new Register(null, "rax"), new ByRefTypeAnalysisContext(value));
        var copy = new LocalVariable("copy", new Register(null, "copy"), value);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", value,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []);
        if (reason == "different return type") target.ReturnType = app.SystemTypes.SystemDoubleType;
        if (reason == "same name in another scope")
        {
            var scope = new InjectedAssemblyAnalysisContext("DifferentScope", app);
            target.ReturnType = new InjectedTypeAnalysisContext(scope, value.Namespace, value.Name, value.BaseType, R.TypeAttributes.Public);
            Assert.That(target.ReturnType.FullName, Is.EqualTo(value.FullName));
        }
        var producer = new Instruction(0, OpCode.Call, target, alias, new AddressOf(storage)) { HasNativeReturnBuffer = true };
        var body = new System.Collections.Generic.List<Instruction> { producer, new(1, OpCode.Move, copy, storage) };
        if (reason == "live result alias") body.Add(new(2, OpCode.Move, new LocalVariable("saved", new Register(null, "saved"), alias.Type!), alias));
        if (reason == "copied address") body.Add(new(2, OpCode.Move, alias, new AddressOf(storage)));
        if (reason == "field address") body.Add(new(2, OpCode.Move, alias, new AddressOf(new FieldReference(value.Fields.First(field => !field.IsStatic), storage, 0))));
        if (reason == "observer") body.Add(new(2, OpCode.CallVoid, target, new AddressOf(storage)));
        if (reason == "memory index") body.Add(new(2, OpCode.Move, copy, new MemoryOperand(storage, new LocalVariable("index", new Register(null, "index")), 1) { WidthBits = 32 }));
        if (reason == "scalar overwrite") body.Add(new(2, OpCode.Move, storage, new VectorZeroLiteral()));
        if (reason == "different buffer") producer.SetOperand(2, new AddressOf(copy));
        if (reason == "stale producer") body.Remove(producer);
        body.Add(new(3, OpCode.Return));
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(body) };
        if (reason != "missing producer") method.PutExtraData("NativeStackReturnBufferProducers",
            new System.Collections.Generic.Dictionary<Instruction, string> { [producer] = storage.Register.Name });
        Assert.That(NativeStackReturnBuffers.IsUnescapedPrivateBuffer(method, storage), Is.EqualTo(accepted));
    }

    [TestCase("unchanged", true)]
    [TestCase("rebound", false)]
    [TestCase("cleared", false)]
    [TestCase("missing entry", false)]
    public void StackAddressFactsRequireTheSameAddressOnEveryReachableIncomingEdge(string kind, bool known)
    {
        var pointer = new Register(null, "rcx");
        var loop = new Instruction(2, OpCode.Move, new Register(null, "rax"), new MemoryOperand(pointer) { WidthBits = 64 });
        var end = new Instruction(6, OpCode.Return);
        var instructions = new System.Collections.Generic.List<Instruction>();
        if (kind == "missing entry") instructions.Add(new Instruction(0, OpCode.ConditionalJump, loop, new Register(null, "ZF")));
        instructions.Add(new Instruction(1, OpCode.Move, pointer, new AddressOf(new StackOffset(-48))));
        instructions.Add(loop);
        instructions.Add(new Instruction(3, OpCode.ConditionalJump, end, new Register(null, "ZF")));
        if (kind == "rebound") instructions.Add(new Instruction(4, OpCode.Move, pointer, new AddressOf(new StackOffset(-64))));
        if (kind == "cleared") instructions.Add(new Instruction(4, OpCode.Move, pointer, new Immediate(0)));
        instructions.Add(new Instruction(5, OpCode.Jump, loop)); instructions.Add(end);
        var graph = new ISILControlFlowGraph(instructions);
        var states = NativeStackReturnBuffers.StackAddresses(graph, windows: true);
        Assert.That(states[loop].ContainsKey(pointer.Number), Is.EqualTo(known));
        if (known) Assert.That(states[loop][pointer.Number], Is.EqualTo(-48));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ABackwardReadKeepsTheReturnBufferStoreLiveInNativeCilAndRecompiledCSharp(bool readAddress)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("ReturnBufferLifetime" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReturnBufferLifetime.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(value); vector.PutExtraData("AsmResolverType", value);
        foreach (var field in vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset))
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var targetBytes = Convert.FromHexString("c7010000803fc7410400000040c74108000040404889c8c3");
        var target = new NativeMethod(app.SystemTypes.SystemObjectType, vector, targetBytes);
        var targetDefinition = new MethodDefinition("Target", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(value.ToTypeSignature()));
        owner.Methods.Add(targetDefinition); target.PutExtraData("AsmResolverMethod", targetDefinition);
        NativeReturnBufferMethodTests.Lift(target, targetBytes); IlGenerator.GenerateIl(target, targetDefinition);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        // Call Target at 0x80, read the result, overwrite the first word, then
        // branch backwards to the already processed read block exactly once.
        var bytes = Convert.FromHexString(readAddress
            ? "4883ec38488d4c2420e87200000033d24889c18b0185d2750fc744242078563412ba01000000ebeb4883c438c3"
            : "4883ec38488d4c2420e87200000033d28b44242085d2750fc744242078563412ba01000000ebe94883c438c3");
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []) { RawBytes = new BinarySlice(bytes) };
        var definition = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32));
        owner.Methods.Add(definition);
        app.MethodsByAddress[128] = [target];
        try
        {
            NativeReturnBufferMethodTests.Lift(caller, bytes);
            IlGenerator.GenerateIl(caller, definition);
        }
        finally { app.MethodsByAddress.Remove(128); }
        Assert.That(caller.AnalysisWarnings, Is.Empty);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var nativeBytes = bytes.Concat(Enumerable.Repeat((byte)0x90, 128 - bytes.Length)).Concat(targetBytes).ToArray();
        var before = (byte[])nativeBytes.Clone();
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<ReadWord>(cpu.Address);
        Assert.That(native(), Is.EqualTo(0x12345678));
        foreach (var binary in new[] { image, NativeReturnBufferMethodTests.Recompile(image) })
        {
            var loaded = R.Assembly.Load(binary);
            var recovered = (Func<int>)loaded.GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Func<int>));
            for (var iteration = 0; iteration < 10; iteration++)
                Assert.That(recovered(), Is.EqualTo(native()), "a loop store must update the same physical return buffer");
        }
        Assert.That(nativeBytes, Is.EqualTo(before));
    }

    private sealed class NativeMethod : InjectedMethodAnalysisContext
    {
        public NativeMethod(TypeAnalysisContext owner, TypeAnalysisContext result, byte[] bytes)
            : base(owner, "Target", result, R.MethodAttributes.Public | R.MethodAttributes.Static, [])
            => RawBytes = new BinarySlice(bytes);
        public override ulong UnderlyingPointer => 128;
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int ReadWord();
}
