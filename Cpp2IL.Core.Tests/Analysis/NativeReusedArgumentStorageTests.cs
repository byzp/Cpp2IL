using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReusedArgumentStorageTests
{
    [TestCase("partial write")]
    [TestCase("read before initialization")]
    [TestCase("escaped address")]
    [TestCase("cycle")]
    [TestCase("incompatible aliases")]
    public void UnprovenIncomingSlotLifetimesRetainEveryOriginalInstruction(string problem)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var small = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector2")!;
        var other = problem == "incompatible aliases" ? app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DateTime")! : small;
        var owner = app.SystemTypes.SystemObjectType;
        var caller = new InjectedMethodAnalysisContext(owner, "Run", app.SystemTypes.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            [app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type,
                app.SystemTypes.SystemUInt64Type, new ByRefTypeAnalysisContext(small)]);
        var target = new InjectedMethodAnalysisContext(owner, "Consume", app.SystemTypes.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            [new ByRefTypeAnalysisContext(small), new ByRefTypeAnalysisContext(other)]);
        caller.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(caller);
        var pointer = new Cpp2IL.Core.ISIL.Register(null, "r12");
        var read = new Cpp2IL.Core.ISIL.Instruction(0, OpCode.Move, new Cpp2IL.Core.ISIL.Register(null, "r10"), new StackOffset(0x28) { WidthBits = 64 });
        var address = new Cpp2IL.Core.ISIL.Instruction(1, OpCode.Move, pointer, new AddressOf(new StackOffset(0x28)));
        var write = new Cpp2IL.Core.ISIL.Instruction(3, OpCode.Move,
            new StackOffset(0x28) { WidthBits = problem == "partial write" ? 32 : 64 }, new Immediate(1));
        var call = new Cpp2IL.Core.ISIL.Instruction(4, OpCode.Call, target, new Cpp2IL.Core.ISIL.Register(null, "rax"), pointer, pointer);
        var instructions = new System.Collections.Generic.List<Cpp2IL.Core.ISIL.Instruction> { read, address };
        if (problem == "escaped address") instructions.Add(new Cpp2IL.Core.ISIL.Instruction(2, OpCode.Move,
            new MemoryOperand(new Cpp2IL.Core.ISIL.Register(null, "rbx")) { WidthBits = 64 }, pointer));
        if (problem == "read before initialization") { instructions.Add(call); instructions.Add(write); }
        else { instructions.Add(write); instructions.Add(call); }
        if (problem == "cycle") instructions.Add(new Cpp2IL.Core.ISIL.Instruction(5, OpCode.Jump, read));
        instructions.Add(new Cpp2IL.Core.ISIL.Instruction(6, OpCode.Return, new Immediate(0)));
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var before = caller.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()).ToArray();
        var states = NativeStackReturnBuffers.StackAddresses(caller.ControlFlowGraph, true);
        NativeReusedArgumentStorage.Bind(caller, [(call, 2, small), (call, 3, other)], states);
        Assert.That(caller.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before),
            "A partial, escaped, cyclic or type-conflicting byte lifetime cannot be replaced by independent initialized storage.");
        Assert.That(caller.GetExtraData<object>(NativeStackReturnBuffers.TypesKey), Is.Null);
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void ShadowAndIncomingArgumentSlotsKeepIndependentValuesAndAliasesInNativeIlAndCSharp(bool earlyAddress, bool privateValue)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var small = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector2")!;
        var big = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector4")!;
        var assembly = new AssemblyDefinition("ReusedArguments" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReusedArguments.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var smallModel = Model(small, "Small", privateValue);
        var bigModel = Model(big, "Big");
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Calls", app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        var ownerModel = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(ownerModel); owner.PutExtraData("AsmResolverType", ownerModel);
        var helperBytes = Convert.FromHexString("488B014803024883310148833202C3");
        var callerBytes = Convert.FromHexString(privateValue ? "4883EC484C8B542470"
            + (earlyAddress ? "4C8D4C24584C8D5C2430" : "")
            + "498B024889442458498B42084889442430"
            + (earlyAddress ? "4C89C94C89DA" : "488D4C2458488D542430")
            + "E8000000004C8B5C24584C31D84C8B5C24304C31D84883C448C3" : "4C8B542428"
            + (earlyAddress ? "4C8D4C24104C8D5C2428" : "")
            + "498B024889442410498B420848894424284883EC28"
            + (earlyAddress ? "4C89C94C89DA" : "488D4C2438488D542450")
            + "E8000000004883C4284C8B5C24104C31D84C8B5C24284C31D8C3");
        var callIndex = callerBytes.Length - 26;
        Assert.That(callerBytes[callIndex], Is.EqualTo(0xe8));
        const int callerOffset = 0x40;
        const int helperOffset = 0xa0;
        BitConverter.GetBytes(helperOffset - callerOffset - callIndex - 5).CopyTo(callerBytes, callIndex + 1);
        var caller = new NativeMethod(owner, "Run", app.SystemTypes.SystemUInt64Type,
            [app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type,
                app.SystemTypes.SystemUInt64Type, new ByRefTypeAnalysisContext(big)], callerBytes, 0x1000);
        var helper = new NativeMethod(small, "Consume", app.SystemTypes.SystemUInt64Type,
            [new ByRefTypeAnalysisContext(small), new ByRefTypeAnalysisContext(small)], helperBytes, 0x1000 + helperOffset - callerOffset);
        owner.Methods.Add(caller); small.Methods.Add(helper);
        app.MethodsByAddress[helper.UnderlyingPointer] = [helper];
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64,
                [module.CorLibTypeFactory.UInt64, module.CorLibTypeFactory.UInt64, module.CorLibTypeFactory.UInt64,
                    module.CorLibTypeFactory.UInt64, bigModel.ToTypeSignature().MakeByReferenceType()]));
        var consume = new MethodDefinition("Consume", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64,
                [smallModel.ToTypeSignature().MakeByReferenceType(), smallModel.ToTypeSignature().MakeByReferenceType()]));
        ownerModel.Methods.Add(run); smallModel.Methods.Add(consume);
        caller.PutExtraData("AsmResolverMethod", run); helper.PutExtraData("AsmResolverMethod", consume);
        foreach (var pair in new[] { (helper, consume), (caller, run) })
        {
            pair.Item1.Analyze(allowLargeMethods: true);
            IlGenerator.GenerateIl(pair.Item1, pair.Item2);
            Assert.That(pair.Item1.AnalysisWarnings, Is.Empty);
            Assert.That(pair.Item1.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        var types = caller.GetExtraData<System.Collections.Generic.Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey)!;
        Assert.That(types.Keys, Does.Contain("native_reused_argument_10").And.Contain(privateValue ? "native_stack_byref_18" : "native_reused_argument_28"));
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(image);
        var wrapper = Convert.FromHexString("4883EC3848894C2420E8000000004883C438C3");
        BitConverter.GetBytes(callerOffset - 14).CopyTo(wrapper, 10);
        var program = new byte[helperOffset + helperBytes.Length];
        wrapper.CopyTo(program, 0); callerBytes.CopyTo(program, callerOffset); helperBytes.CopyTo(program, helperOffset);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        var memory = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var binary in new[] { image, rebuilt })
            {
                var loaded = System.Reflection.Assembly.Load(binary);
                var value = loaded.GetType("Tests.Big")!;
                var invoke = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var first in new ulong[] { 0, 1, ulong.MaxValue, 0x8000000000000000, 0x7fffffff, 0x7fc123457f812345, 0xffffffff00000001 })
                foreach (var second in new ulong[] { 0, 2, ulong.MaxValue, 0xff81234580000000 })
                {
                    var bytes = Enumerable.Repeat((byte)0xa5, 32).ToArray();
                    BitConverter.GetBytes(first).CopyTo(bytes, 0); BitConverter.GetBytes(second).CopyTo(bytes, 8);
                    Marshal.Copy(bytes, 0, memory, bytes.Length);
                    var expected = unchecked(first + second) ^ (first ^ 1) ^ (second ^ 2);
                    Assert.That(native(memory, 0, 0), Is.EqualTo(expected));
                    var instance = Activator.CreateInstance(value)!;
                    foreach (var (name, index) in new[] { ("x", 0), ("y", 4), ("z", 8), ("w", 12) })
                        value.GetField(name)!.SetValue(instance, BitConverter.ToSingle(bytes, index));
                    object[] arguments = [0UL, 0UL, 0UL, 0UL, instance];
                    Assert.That(invoke.Invoke(null, arguments), Is.EqualTo(expected));
                    foreach (var (name, index) in new[] { ("x", 0), ("y", 4), ("z", 8), ("w", 12) })
                        Assert.That(BitConverter.SingleToInt32Bits((float)value.GetField(name)!.GetValue(arguments[4])!), Is.EqualTo(BitConverter.ToInt32(bytes, index)));
                    var after = new byte[32]; Marshal.Copy(memory, after, 0, after.Length);
                    Assert.That(after, Is.EqualTo(bytes), "Only the two copied stack values may be mutated.");
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }

        TypeDefinition Model(TypeAnalysisContext context, string name, bool privateFields = false)
        {
            var model = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            module.TopLevelTypes.Add(model); context.PutExtraData("AsmResolverType", model);
            foreach (var field in context.Fields.Where(field => !field.IsStatic))
            {
                var definition = new FieldDefinition(field.Name, privateFields ? A.FieldAttributes.Private : A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
                model.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
            }
            return model;
        }
    }

    private sealed class NativeMethod : InjectedMethodAnalysisContext
    {
        private readonly ulong address;
        public NativeMethod(TypeAnalysisContext owner, string name, TypeAnalysisContext result,
            TypeAnalysisContext[] parameters, byte[] bytes, ulong address)
            : base(owner, name, result, MethodAttributes.Public | MethodAttributes.Static, parameters)
        {
            this.address = address;
            RawBytes = new BinarySlice(bytes);
        }
        public override ulong UnderlyingPointer => address;
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeCall(IntPtr source, ulong second, ulong third);
}
