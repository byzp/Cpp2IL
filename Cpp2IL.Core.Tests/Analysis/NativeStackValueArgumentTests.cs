using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeStackValueArgumentTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext vector = null!;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
    }

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(false, false, true)]
    [TestCase(true, false, true)]
    [TestCase(false, true, true)]
    public void ACompletePrivateCopyKeepsEveryBitAndTheOriginalSource(bool mutate, bool dwords, bool reuseResultRegister)
    {
        RequireNative();
        var assembly = new AssemblyDefinition("ValueArgument" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ValueArgument.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var definition = new TypeDefinition("Tests", "Vector", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(definition); vector.PutExtraData("AsmResolverType", definition);
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        Assert.That(fields.Select(field => field.Offset), Is.EqualTo(new[] { 0, 4, 8 }));
        foreach (var field in fields)
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            definition.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var callee = Target();
        var calleeDefinition = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [definition.ToTypeSignature()]));
        owner.Methods.Add(calleeDefinition); callee.PutExtraData("AsmResolverMethod", calleeDefinition);
        var calleeBytes = Convert.FromHexString("488b018b51084831d0" + (mutate ? "c7010100803f" : "") + "c3");
        Lift(callee, calleeBytes, 128); IlGenerator.GenerateIl(callee, calleeDefinition);
        Assert.That(callee.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        app.MethodsByAddress[128] = [callee];
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [vector]);
        var callerDefinition = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [definition.ToTypeSignature()]));
        owner.Methods.Add(callerDefinition);
        var head = Convert.FromHexString("534883ec404889cb" + (dwords
            ? "8b03488d4c2420894424208b4304894424248b43088944242831d2"
            : "8b4b08488d542420f20f10034531c0894c24284889d1f20f1144242031d2")
            + (reuseResultRegister ? "4889c8" : ""));
        var program = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5))
            .Concat(Convert.FromHexString("4883c4405bc3")).ToArray();
        try { Lift(caller, program); }
        finally { app.MethodsByAddress.Remove(128); }
        IlGenerator.GenerateIl(caller, callerDefinition);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(caller.AnalysisWarnings, Is.Empty);
        Assert.That(caller.ControlFlowGraph!.Instructions.Where(instruction => instruction.IsCall).Single().Operands[2], Is.TypeOf<LocalVariable>());
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(binary);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Length)).Concat(calleeBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
        var bits = new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, 0x7f812345 };
        foreach (var image in new[] { binary, rebuilt })
        {
            var loaded = Reflection.Assembly.Load(image); var type = loaded.GetType("Tests.Vector")!; var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            var storage = Marshal.AllocHGlobal(16);
            try
            {
                foreach (var x in bits) foreach (var y in bits) foreach (var z in bits)
                {
                    int[] values = [x, y, z];
                    var value = Activator.CreateInstance(type)!;
                    for (var index = 0; index < 3; index++)
                    {
                        Marshal.WriteInt32(storage, index * 4, values[index]);
                        type.GetField(fields[index].Name)!.SetValue(value, BitConverter.Int32BitsToSingle(values[index]));
                    }
                    var expected = native(storage);
                    Assert.That(expected, Is.EqualTo(((uint)x | (ulong)(uint)y << 32) ^ (uint)z));
                    Assert.That(run.Invoke(null, [value]), Is.EqualTo(expected));
                    for (var index = 0; index < 3; index++)
                    {
                        Assert.That(Marshal.ReadInt32(storage, index * 4), Is.EqualTo(values[index]), "callee writes belong to the copy");
                        Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(fields[index].Name)!.GetValue(value)!), Is.EqualTo(values[index]));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(storage); }
        }
    }

    [Test]
    public void TheOriginalCopyInstructionsKeepInstanceArgumentsAndOneCallbackEffect()
    {
        RequireNative();
        var assembly = new AssemblyDefinition("InstanceValueCopy" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("InstanceValueCopy.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var definition = new TypeDefinition("Tests", "Vector", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(definition);
        vector.PutExtraData("AsmResolverType", definition);
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        foreach (var field in fields)
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            definition.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var receiver = new InjectedTypeAnalysisContext(app.AssembliesByName["Assembly-CSharp"], "Tests", "Receiver", app.SystemTypes.SystemObjectType,
            Reflection.TypeAttributes.Public);
        var counter = receiver.InjectFieldContext("Counter", app.SystemTypes.SystemInt32Type, Reflection.FieldAttributes.Public); counter.Offset = 16;
        var owner = new TypeDefinition("Tests", "Receiver", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        receiver.PutExtraData("AsmResolverType", owner);
        var memberCounter = new FieldDefinition("Counter", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); owner.Fields.Add(memberCounter);
        counter.PutExtraData("AsmResolverField", memberCounter);
        var target = new InjectedMethodAnalysisContext(receiver, "Observe", app.SystemTypes.SystemInt32Type, Reflection.MethodAttributes.Public, [vector]);
        var emittedTarget = new MethodDefinition("Observe", A.MethodAttributes.Public,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32, [definition.ToTypeSignature()])); owner.Methods.Add(emittedTarget);
        target.PutExtraData("AsmResolverMethod", emittedTarget);
        var targetBytes = Convert.FromHexString("8b411083c0018941108b02334204334208c3");
        Lift(target, targetBytes, 128); IlGenerator.GenerateIl(target, emittedTarget);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [vector, receiver]);
        var emittedCaller = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [definition.ToTypeSignature(), owner.ToTypeSignature()])); owner.Methods.Add(emittedCaller);
        // Original native prologue and all eight copy/call instructions. Only
        // the relative call address is relocated into this controlled cluster.
        var head = Convert.FromHexString("40534883ec40488bd9488bc2" + "8b4b08488d542420f20f10034533c0894c2428488bc8f20f11442420");
        var program = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5))
            .Concat(Convert.FromHexString("4883c4405bc3")).ToArray();
        app.MethodsByAddress[128] = [target];
        try { Lift(caller, program); }
        finally { app.MethodsByAddress.Remove(128); }
        IlGenerator.GenerateIl(caller, emittedCaller);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(caller.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Length)).Concat(targetBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<InstanceCompute>(cpu.Address);
        foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
        {
            var loaded = Reflection.Assembly.Load(image); var valueType = loaded.GetType("Tests.Vector")!; var receiverType = loaded.GetType("Tests.Receiver")!;
            var run = receiverType.GetMethod("Run")!; var storage = Marshal.AllocHGlobal(16); var nativeReceiver = Marshal.AllocHGlobal(24);
            try
            {
                int[] values = [0, 1, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, 0x7f812345];
                foreach (var x in values) foreach (var y in values) foreach (var z in values)
                {
                    int[] bits = [x, y, z]; var value = Activator.CreateInstance(valueType)!;
                    for (var index = 0; index < 3; index++)
                    {
                        Marshal.WriteInt32(storage, index * 4, bits[index]);
                        valueType.GetField(fields[index].Name)!.SetValue(value, BitConverter.Int32BitsToSingle(bits[index]));
                    }
                    Marshal.WriteInt32(nativeReceiver, 16, 0);
                    var actualReceiver = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(receiverType);
                    var expected = native(storage, nativeReceiver);
                    Assert.That(expected, Is.EqualTo(x ^ y ^ z)); Assert.That(Marshal.ReadInt32(nativeReceiver, 16), Is.EqualTo(1));
                    Assert.That(run.Invoke(null, [value, actualReceiver]), Is.EqualTo(expected));
                    Assert.That(receiverType.GetField("Counter")!.GetValue(actualReceiver), Is.EqualTo(1));
                }
            }
            finally { Marshal.FreeHGlobal(storage); Marshal.FreeHGlobal(nativeReceiver); }
        }
    }

    [TestCase("missing dword")]
    [TestCase("conditional dword")]
    [TestCase("read after call")]
    [TestCase("second call")]
    [TestCase("escaping address")]
    [TestCase("crossing store")]
    public void IncompleteOrObservedNativeStorageCannotUseManagedDefaults(string mismatch)
    {
        var target = Target(); var pointer = new Register(null, "rcx"); var result = new Register(null, "rax");
        var call = new Instruction(4, OpCode.Call, target, result, pointer);
        var first = new Instruction(2, OpCode.Move, new StackOffset(0x20) { WidthBits = mismatch == "crossing store" ? 128 : 64 }, new Immediate(1));
        var last = new Instruction(3, OpCode.Move, new StackOffset(0x28) { WidthBits = 32 }, new Immediate(2));
        var instructions = new List<Instruction> { new(0, OpCode.ShiftStack, new Immediate(-0x40)),
            new(1, OpCode.Move, pointer, new AddressOf(new StackOffset(0x20))), first, last, call,
            new(5, OpCode.ShiftStack, new Immediate(0x40)), new(6, OpCode.Return, result) };
        if (mismatch == "missing dword") instructions.Remove(last);
        if (mismatch == "conditional dword") instructions.Insert(3, new Instruction(3, OpCode.ConditionalJump, call, new Register(null, "condition")));
        if (mismatch == "read after call") instructions.Insert(5, new Instruction(5, OpCode.Move, result, new StackOffset(0x20) { WidthBits = 64 }));
        if (mismatch == "second call") instructions.Insert(5, new Instruction(5, OpCode.Call, target, result, new AddressOf(new StackOffset(0x20))));
        if (mismatch == "escaping address") instructions.Insert(4, new Instruction(4, OpCode.Move, new StackOffset(0x30) { WidthBits = 64 }, pointer));
        for (var index = 0; index < instructions.Count; index++) instructions[index].Index = index;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        Assert.That(() => StackAnalyzer.Analyze(context), Throws.TypeOf<DecompilerException>());
    }

    [TestCase(OpCode.Call, 2)]
    [TestCase(OpCode.CallVoid, 1)]
    [TestCase(OpCode.IndirectCall, 0)]
    public void CallSourcesStillObserveTheAddressEvenWhenTheSameRegisterIsDefined(OpCode opCode, int sourceIndex)
    {
        var pointer = new Register(null, "rax");
        var observer = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "ObserveAddress",
            opCode == OpCode.CallVoid ? app.SystemTypes.SystemVoidType : app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemUInt64Type]);
        var observation = opCode switch
        {
            OpCode.Call => new Instruction(3, opCode, observer, pointer, pointer),
            OpCode.CallVoid => new Instruction(3, opCode, observer, pointer) { ImplicitDefinition = pointer },
            _ => new Instruction(3, opCode, pointer, pointer),
        };
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, new StackOffset(-0x20) { WidthBits = 64 }, new Immediate(1)),
                new Instruction(1, OpCode.Move, new StackOffset(-0x18) { WidthBits = 32 }, new Immediate(2)),
                new Instruction(2, OpCode.Move, pointer, new AddressOf(new StackOffset(-0x20))),
                observation,
                new Instruction(4, OpCode.Call, Target(), pointer, new AddressOf(new StackOffset(-0x20))),
                new Instruction(5, OpCode.Return, pointer),
            ])
        };
        Assert.That(() => NativeStackValueArguments.Bind(context), Throws.TypeOf<DecompilerException>()
            .With.Message.Contains("observed or escaped address").And.Message.Contains("operand " + sourceIndex));
    }

    [Test]
    public void TwoValueArgumentsCannotPublishChangesThroughOneNativeCopy()
    {
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [vector, vector]);
        var result = new Register(null, "rax");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.ShiftStack, new Immediate(-0x40)),
                new Instruction(1, OpCode.Move, new StackOffset(0x20) { WidthBits = 64 }, new Immediate(1)),
                new Instruction(2, OpCode.Move, new StackOffset(0x28) { WidthBits = 32 }, new Immediate(2)),
                new Instruction(3, OpCode.Call, target, result, new AddressOf(new StackOffset(0x20)), new AddressOf(new StackOffset(0x20))),
                new Instruction(4, OpCode.ShiftStack, new Immediate(0x40)), new Instruction(5, OpCode.Return, result),
            ])
        };
        Assert.That(() => StackAnalyzer.Analyze(context), Throws.TypeOf<DecompilerException>().With.Message.Contains("share observable"));
    }

    [TestCase("auto layout")]
    [TestCase("size")]
    [TestCase("field order")]
    public void EmittedLayoutsMustStillMatchTheCopiedNativeBytes(string mismatch)
    {
        var definition = vector.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var attributes = definition.Attributes; var layout = definition.ClassLayout; var first = definition.Fields[0];
        try
        {
            if (mismatch == "auto layout") definition.Attributes &= ~A.TypeAttributes.LayoutMask;
            if (mismatch == "size") definition.ClassLayout = new ClassLayout(0, 16);
            if (mismatch == "field order") { definition.Fields.RemoveAt(0); definition.Fields.Insert(1, first); }
            Assert.That(() => NativeStackValueArguments.RequireLayout(vector, true), Throws.TypeOf<DecompilerException>());
        }
        finally
        {
            definition.Attributes = attributes; definition.ClassLayout = layout;
            if (mismatch == "field order") { definition.Fields.Remove(first); definition.Fields.Insert(0, first); }
        }
    }

    private InjectedMethodAnalysisContext Target() => new(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
        Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [vector]);

    private static void Lift(MethodAnalysisContext context, byte[] bytes, ulong address = 0)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var instructions = new List<Native.Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) instructions.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, instructions));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        CallResultRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        FloatLiteralRecovery.Run(context); CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
    }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Compute(IntPtr vector);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int InstanceCompute(IntPtr vector, IntPtr receiver);
}
