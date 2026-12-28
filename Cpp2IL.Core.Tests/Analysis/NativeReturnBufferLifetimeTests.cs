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
