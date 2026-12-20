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
using Native = Iced.Intel;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeInterfaceCallRecoveryTests
{
    [Test]
    public void CompleteInvokerRequiresAnIndependentExportedRuntimeLookupIdentity()
        => Assert.That(Protocol(InterfaceInvokerProtocolFixture.Bodies()).IsInvoker(0x1800033E0), Is.True);

    [TestCase("missing export")]
    [TestCase("wrong export")]
    [TestCase("unavailable API")]
    [TestCase("wrong API slot")]
    [TestCase("different lookup")]
    [TestCase("unknown slow path")]
    [TestCase("wrong receiver")]
    [TestCase("wrong slot width")]
    [TestCase("wrong metadata forwarding")]
    [TestCase("wrong interface offset")]
    [TestCase("wrong branch")]
    public void UnprovenOrChangedNativeProtocolsDoNotSupplyAnInterfaceCall(string kind)
    {
        var bodies = InterfaceInvokerProtocolFixture.Bodies();
        var export = 0x18040AB00UL;
        void Change(ulong address, string before, string after)
        {
            var hex = Convert.ToHexString(bodies[address]);
            Assert.That(hex.Contains(before, StringComparison.Ordinal), Is.True);
            bodies[address] = Convert.FromHexString(hex.Replace(before, after, StringComparison.Ordinal));
        }
        switch (kind)
        {
            case "missing export": export = 0; break;
            case "wrong export": bodies[export] = Convert.FromHexString("488B01C390"); break;
            case "unavailable API": bodies.Remove(0x180421EB0); break;
            case "wrong API slot": Change(0x180421EB0, "440FB74350", "440FB74351"); break;
            case "different lookup": Change(0x1800033E0, "E8B3CF4600", "E8B4CF4600"); break;
            case "unknown slow path": bodies.Remove(0x1804703E0); break;
            case "wrong receiver": Change(0x1800033E0, "498BD8", "498BD9"); break;
            case "wrong slot width": Change(0x1800033E0, "440FB7C1", "440FB6C1"); break;
            case "wrong metadata forwarding": Change(0x1800033E0, "488B5008", "488B5010"); break;
            case "wrong interface offset": Change(0x1800033E0, "4D8B8BB0000000", "4D8B8BB8000000"); break;
            case "wrong branch": Change(0x1800033E0, "72EB", "73EB"); break;
        }
        Assert.That(Protocol(bodies, export).IsInvoker(0x1800033E0), Is.False);
    }

    [TestCase(false, 1)]
    [TestCase(false, 2)]
    [TestCase(true, 1)]
    [TestCase(true, 2)]
    public void NativeInterfaceCallsKeepChosenOverridesHiddenMetadataAndReferenceEffects(bool fallback, int interfaces)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var type = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ICloneable")!;
        var target = type.Methods.Single(method => method.Name == "Clone");
        using var implementation = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488B421048014118488B4110C3"));
        // This fixture exercises the complete invoker ABI. Its lookup returns
        // the selected native entry; the original runtime protocol is checked
        // independently above, without claiming native COM/variance execution.
        var code = InterfaceInvokerProtocolFixture.Invoker;
        BitConverter.GetBytes(256 - 77).CopyTo(code, 73);
        using var helper = new X86PointerMemoryTests.NativeProgram(code.Concat(new byte[256 - code.Length])
            .Concat(Convert.FromHexString("488B413048FF4138C3")).ToArray());
        var caller = Caller(app, type, target.ReturnType, (ulong)helper.CodeAddress);
        Assert.That(NativeInterfaceCallRecovery.Run(caller, address => address == (ulong)helper.CodeAddress), Is.True);
        var call = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
        Assert.That(call.IsVirtualCall, Is.True); Assert.That(call.Operands[0], Is.SameAs(target));
        Assert.That(call.Operands[2], Is.SameAs(caller.ParameterLocals[0]));
        var images = Emit(caller, type, target);
        var native = Marshal.GetDelegateForFunctionPointer<Invoke>(helper.Address);
        long* klass = stackalloc long[64]; long* pairs = stackalloc long[4]; long* instance = stackalloc long[8]; long* info = stackalloc long[3];
        long* entry = klass + 0x138 / 8;
        foreach (var image in images)
        {
            var assembly = R.Assembly.Load(image); var run = assembly.GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var name in new[] { "First", "Second" }) foreach (var value in new object?[] { null, "identity", new object() })
            foreach (var seed in new[] { -3L, 0L, 17L }) foreach (var slot in new[] { 0L, 0x10000L, unchecked((long)0xffffffffffff0000UL) })
            {
                var handle = value == null ? default : GCHandle.Alloc(value);
                try
                {
                    for (var index = 0; index < 64; index++) klass[index] = 0;
                    for (var index = 0; index < 8; index++) instance[index] = 0;
                    pairs[0] = interfaces == 1 ? 0x2000 : 0x1234; pairs[1] = 0;
                    pairs[2] = 0x2000; pairs[3] = 0;
                    klass[0xb0 / 8] = (long)pairs; *((ushort*)((byte*)klass + 0x12a)) = (ushort)interfaces;
                    info[0] = (long)implementation.CodeAddress; info[1] = 0; info[2] = name == "First" ? 1 : 3;
                    entry[0] = (long)implementation.CodeAddress; entry[1] = (long)info;
                    instance[0] = (long)klass; instance[2] = handle.IsAllocated ? GCHandle.ToIntPtr(handle).ToInt64() : 0;
                    instance[3] = seed; instance[6] = (long)entry;
                    var expected = native(slot, (long)(fallback ? 0x9999 : 0x2000), instance);
                    Assert.That(expected, Is.EqualTo(instance[2])); Assert.That(instance[3], Is.EqualTo(seed + info[2]));
                    Assert.That(instance[7], Is.EqualTo(fallback ? 1 : 0));
                    var managed = Activator.CreateInstance(assembly.GetType("Tests." + name)!)!;
                    managed.GetType().GetField("Value")!.SetValue(managed, value); managed.GetType().GetField("Count")!.SetValue(managed, seed);
                    Assert.That(run.Invoke(null, [managed]), Is.SameAs(value));
                    Assert.That(managed.GetType().GetField("Count")!.GetValue(managed), Is.EqualTo(instance[3]));
                }
                finally { if (handle.IsAllocated) handle.Free(); }
            }
            var failure = Assert.Throws<R.TargetInvocationException>(() => run.Invoke(null, [null]));
            Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
        }
    }

    [TestCase("unknown slot")]
    [TestCase("partial slot")]
    [TestCase("wrong slot")]
    [TestCase("unknown interface")]
    [TestCase("wrong receiver")]
    [TestCase("wrong result register")]
    [TestCase("unknown value return")]
    [TestCase("wrong physical identities")]
    [TestCase("faulting unused argument")]
    [TestCase("unproven invoker")]
    public void UnprovenInputsPreserveTheOriginalCallAndEveryRawArgument(string kind)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var type = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ICloneable")!;
        var caller = Caller(app, type, app.SystemTypes.SystemObjectType, 0x1000);
        var call = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
        var slot = caller.ControlFlowGraph.Instructions.First();
        switch (kind)
        {
            case "unknown slot": slot.OpCode = OpCode.UnknownValue; slot.SetOperands(slot.Operands[0], new StringLiteral("unknown")); break;
            case "partial slot": slot.SetOperand(3, Imm(8)); break;
            case "wrong slot": slot.SetOperand(2, Imm(65535)); break;
            case "unknown interface": call.SetOperand(3, new LocalVariable("unknown", new Register(null, "rdx"), type)); break;
            case "wrong receiver": caller.ParameterLocals[0].Type = app.SystemTypes.SystemObjectType; break;
            case "wrong result register": ((LocalVariable)call.Operands[1]).Register = new Register(null, "xmm0"); break;
            case "unknown value return":
                type.Methods.Single(method => method.Name == "Clone").OverrideReturnType = new InjectedTypeAnalysisContext(
                    app.AssembliesByName["mscorlib"], "Tests", "UnknownValue", app.SystemTypes.SystemValueTypeType,
                    R.TypeAttributes.Public | R.TypeAttributes.SequentialLayout); break;
            case "wrong physical identities": call.NativeArgumentRegisters![0] = "r8"; break;
            case "faulting unused argument": call.SetOperand(5, new MemoryOperand(caller.ParameterLocals[0]) { WidthBits = 64 }); break;
        }
        var before = call.Operands.ToArray(); var identities = call.NativeArgumentRegisters!.ToArray();
        Assert.That(NativeInterfaceCallRecovery.Run(caller, _ => kind != "unproven invoker"), Is.False);
        Assert.That(call.Operands, Is.EqualTo(before)); Assert.That(call.NativeArgumentRegisters, Is.EqualTo(identities));
        Assert.That(call.IsVirtualCall, Is.False);
    }

    private static MethodAnalysisContext Caller(ApplicationAnalysisContext app, TypeAnalysisContext type, TypeAnalysisContext resultType, ulong address)
    {
        var receiver = new LocalVariable("receiver", new Register(null, "r8"), type) { ParameterIndex = 0 };
        var slot = new LocalVariable("slot", new Register(null, "rcx"), app.SystemTypes.SystemInt64Type);
        var result = new LocalVariable("result", new Register(null, "rax"), resultType);
        var call = new Instruction(1, OpCode.Call, new Immediate(unchecked((long)address)), result, slot, type, receiver, Imm(0), Imm(0), Imm(0), Imm(0), Imm(0))
        { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] };
        return new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", resultType, R.MethodAttributes.Public | R.MethodAttributes.Static, [type])
        {
            ParameterLocals = [receiver], Locals = [receiver, slot, result],
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.IntegerInsert, slot, type, Imm(0), Imm(32), Imm(0)), call, new Instruction(2, OpCode.Return, result)])
        };
    }

    [TestCase(false)]
    [TestCase(true)]
    public void VoidInterfaceMethodsCannotInventAValueInTheNativeReturnRegister(bool observed)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var type = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.IDisposable")!;
        var caller = Caller(app, type, observed ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemVoidType, 0x1000);
        var original = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
        var result = (LocalVariable)original.Operands[1]; result.Type = app.SystemTypes.SystemInt64Type;
        if (!observed) caller.ControlFlowGraph.Instructions.Last(instruction => instruction.OpCode == OpCode.Return).SetOperands();
        Assert.That(NativeInterfaceCallRecovery.Run(caller, _ => true), Is.True);
        Assert.That(original.OpCode, Is.EqualTo(OpCode.CallVoid));
        var unknown = caller.ControlFlowGraph.Instructions.Single(instruction => instruction.OpCode == OpCode.UnknownValue);
        Assert.That(unknown.NativeValueProducer, Is.SameAs(original)); Assert.That(unknown.Operands[0], Is.SameAs(result));
        DeadCodeEliminator.Run(caller);
        var module = new ModuleDefinition("VoidInterface.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(observed ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.Void, [type.ToTypeSignature()])); owner.Methods.Add(run);
        if (observed) Assert.That(() => IlGenerator.GenerateIl(caller, run), Throws.TypeOf<DecompilerException>().With.Message.Contains("return register of a void call"));
        else
        {
            IlGenerator.GenerateIl(caller, run);
            Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            Assert.That(run.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Callvirt), Is.True);
        }
    }

    private static byte[][] Emit(MethodAnalysisContext caller, TypeAnalysisContext type, MethodAnalysisContext target)
    {
        var assembly = new AssemblyDefinition("Interfaces" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Interfaces.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var contract = new TypeDefinition("Tests", "IClone", A.TypeAttributes.Public | A.TypeAttributes.Interface | A.TypeAttributes.Abstract, null);
        module.TopLevelTypes.Add(contract); type.PutExtraData("AsmResolverType", contract);
        var method = new MethodDefinition("Clone", A.MethodAttributes.Public | A.MethodAttributes.Abstract | A.MethodAttributes.Virtual | A.MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Object)); contract.Methods.Add(method); target.PutExtraData("AsmResolverMethod", method);
        foreach (var (name, step) in new[] { ("First", 1), ("Second", 3) })
        {
            var implementation = new TypeDefinition("Tests", name, A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(implementation);
            implementation.Interfaces.Add(new InterfaceImplementation(contract));
            var value = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Object);
            var count = new FieldDefinition("Count", A.FieldAttributes.Public, module.CorLibTypeFactory.Int64); implementation.Fields.Add(value); implementation.Fields.Add(count);
            var constructor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
            implementation.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
            var ctorIl = constructor.CilMethodBody.Instructions; ctorIl.Add(CilOpCodes.Ldarg_0);
            ctorIl.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))); ctorIl.Add(CilOpCodes.Ret);
            var clone = new MethodDefinition("Clone", A.MethodAttributes.Public | A.MethodAttributes.Virtual | A.MethodAttributes.NewSlot, MethodSignature.CreateInstance(module.CorLibTypeFactory.Object));
            implementation.Methods.Add(clone); clone.CilMethodBody = new CilMethodBody(); var il = clone.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, count); il.Add(CilOpCodes.Ldc_I8, (long)step); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, count);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, value); il.Add(CilOpCodes.Ret);
        }
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [contract.ToTypeSignature()])); calls.Methods.Add(run);
        IlGenerator.GenerateIl(caller, run); Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream); var image = stream.ToArray();
        return [image, NativeScalarStackStorageTests.Recompile(image)];
    }

    private static X86InterfaceInvoker Protocol(Dictionary<ulong, byte[]> bodies, ulong export = 0x18040AB00)
    {
        IReadOnlyList<Native.Instruction>? Read(ulong address, int length)
        {
            if (!bodies.TryGetValue(address, out var bytes) || bytes.Length != length) return null;
            var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); decoder.IP = address;
            var result = new List<Native.Instruction>(); while (decoder.IP < address + (ulong)length) result.Add(decoder.Decode()); return result;
        }
        return new(Read, export);
    }
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Invoke(long slot, long type, long* receiver);
}
