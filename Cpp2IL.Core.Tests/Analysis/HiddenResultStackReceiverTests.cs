using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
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

namespace Cpp2IL.Core.Tests.Analysis;

public class HiddenResultStackReceiverTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void HiddenResultDoesNotReplaceThePrivateReceiverOrReferenceArgument(bool raw)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires a native x64 host.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var resultType = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector4")!;
        var assembly = new AssemblyDefinition("HiddenReceiver" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("HiddenReceiver.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var value = Define(vector, "Value"); var resultValue = Define(resultType, "Result");
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var target = new InjectedMethodAnalysisContext(vector, "Target", resultType, MethodAttributes.Public, [new ByRefTypeAnalysisContext(vector)]);
        var targetDefinition = new MethodDefinition("Target", A.MethodAttributes.Public,
            MethodSignature.CreateInstance(resultValue.ToTypeSignature(), [value.ToTypeSignature().MakeByReferenceType()])); value.Methods.Add(targetDefinition);
        target.PutExtraData("AsmResolverMethod", targetDefinition);
        var calleeBytes = Convert.FromHexString("8b0289018b42048941048b4208894108c7410c00002041c7020000803f41c74004000000404889c8c3");
        target.RawBytes = new BinarySlice(calleeBytes);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(calleeBytes)); decoder.IP = 256;
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < 256UL + (ulong)calleeBytes.Length) native.Add(decoder.Decode());
        target.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(target, native));
        target.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(target);
        StackAnalyzer.Analyze(target); target.DominatorInfo = new DominatorInfo(target.ControlFlowGraph); SsaForm.Build(target);
        LocalVariables.CreateAll(target); MetadataResolver.ResolveAll(target); LocalVariables.ResolveTypesAndFields(target); IntegerStorageRecovery.Run(target);
        DeadCodeEliminator.Run(target); SsaForm.Remove(target); Simplifier.Simplify(target); IlGenerator.GenerateIl(target, targetDefinition);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [new ByRefTypeAnalysisContext(vector), new ByRefTypeAnalysisContext(vector), new ByRefTypeAnalysisContext(resultType)]);
        var callerDefinition = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
            [value.ToTypeSignature().MakeByReferenceType(), value.ToTypeSignature().MakeByReferenceType(), resultValue.ToTypeSignature().MakeByReferenceType()])); owner.Methods.Add(callerDefinition);
        caller.PutExtraData("AsmResolverMethod", callerDefinition);
        Register Reg(string name) => new(null, name);
        var rcx = Reg("rcx"); var rdx = Reg("rdx"); var r8 = Reg("r8"); var r9 = Reg("r9"); var rax = Reg("rax");
        var rbx = Reg("rbx"); var rsi = Reg("rsi"); var rdi = Reg("rdi");
        var body = new List<Instruction> { new(0, OpCode.Move, rbx, rcx), new(1, OpCode.Move, rsi, rdx), new(2, OpCode.Move, rdi, r8) };
        CopyInto(-0x40, rbx); CopyInto(-0x30, rsi);
        body.Add(new Instruction(7, OpCode.Move, new StackOffset(-0x20) { WidthBits = 128 }, new MemoryOperand(rdi) { WidthBits = 128 }));
        body.Add(new Instruction(8, OpCode.Move, rdx, new AddressOf(new StackOffset(-0x40))));
        body.Add(new Instruction(9, OpCode.Move, r8, new AddressOf(new StackOffset(-0x30))));
        body.Add(new Instruction(10, OpCode.Move, rcx, new AddressOf(new StackOffset(-0x20))));
        body.Add(new Instruction(11, OpCode.Move, r9, new Immediate(0)));
        var call = raw ? new Instruction(12, OpCode.Call, target, rax, rcx, rdx, r8, r9, Reg("xmm0"), Reg("xmm1"), Reg("xmm2"), Reg("xmm3"))
            { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] }
            : new Instruction(12, OpCode.Call, target, rax, rdx, r8, r9, rcx) { HasNativeReturnBuffer = true };
        body.Add(call); CopyOut(-0x40, rbx); CopyOut(-0x30, rsi);
        body.Add(new Instruction(17, OpCode.Move, Reg("xmm0"), new StackOffset(-0x20) { WidthBits = 128 }));
        body.Add(new Instruction(18, OpCode.Move, new MemoryOperand(rdi) { WidthBits = 128 }, Reg("xmm0")));
        body.Add(new Instruction(19, OpCode.Return));
        for (var index = 0; index < body.Count; index++) body[index].Index = index;
        caller.ControlFlowGraph = new ISILControlFlowGraph(body); caller.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(caller);
        NativeStackByRefLocals.Bind(caller);
        var storage = caller.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey);
        Assert.That(storage?.Values.Count(type => ReferenceEquals(type, vector)), Is.EqualTo(2));
        if (raw) app.InstructionSet.CallingConventionResolver!.RemapRawArgumentsInCaller(call, target, caller);
        NativeStackReturnBuffers.Bind(caller);
        caller.DominatorInfo = new DominatorInfo(caller.ControlFlowGraph); SsaForm.Build(caller); LocalVariables.CreateAll(caller); MetadataResolver.ResolveAll(caller);
        LocalVariables.ResolveTypesAndFields(caller); NativeReferenceValueCopies.Run(caller); IntegerStorageRecovery.Run(caller);
        DeadCodeEliminator.Run(caller); SsaForm.Remove(caller); Simplifier.Simplify(caller); IlGenerator.GenerateIl(caller, callerDefinition);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var head = Convert.FromHexString("5356574883ec604889cb4889d64c89c7488b038b4b084889442420894c2428488b068b4e084889442430894c24380f10070f11442440488d5424204c8d442430488d4c24404531c9");
        var program = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - head.Length - 5)).Concat(Convert.FromHexString(
            "488b4424204889038b442428894308488b4424304889068b4424388946080f104424400f11074883c4605f5e5bc3")).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 256 - program.Length)).Concat(calleeBytes).ToArray());
        var invokeNative = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = System.Reflection.Assembly.Load(binary); var actualValue = loaded.GetType("Tests.Value")!; var actualResult = loaded.GetType("Tests.Result")!;
            var invoke = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            var first = Marshal.AllocHGlobal(16); var second = Marshal.AllocHGlobal(16); var output = Marshal.AllocHGlobal(16);
            try
            {
                foreach (var bits in new[] { 0, -1, int.MinValue, int.MaxValue, 0x7fc12345, 0x7f812345 })
                {
                    var left = Activator.CreateInstance(actualValue)!; var right = Activator.CreateInstance(actualValue)!;
                    for (var index = 0; index < 3; index++)
                    {
                        var field = actualValue.GetFields()[index]; field.SetValue(left, BitConverter.Int32BitsToSingle(bits + index)); field.SetValue(right, BitConverter.Int32BitsToSingle(~bits - index));
                        Marshal.WriteInt32(first, index * 4, bits + index); Marshal.WriteInt32(second, index * 4, ~bits - index);
                    }
                    object?[] args = [left, right, Activator.CreateInstance(actualResult)]; invoke.Invoke(null, args); invokeNative(first, second, output);
                    for (var index = 0; index < 3; index++)
                    {
                        var field = actualValue.GetFields()[index];
                        Assert.That(BitConverter.SingleToInt32Bits((float)field.GetValue(args[0])!), Is.EqualTo(Marshal.ReadInt32(first, index * 4)));
                        Assert.That(BitConverter.SingleToInt32Bits((float)field.GetValue(args[1])!), Is.EqualTo(Marshal.ReadInt32(second, index * 4)));
                    }
                    for (var index = 0; index < 4; index++) Assert.That(BitConverter.SingleToInt32Bits((float)actualResult.GetFields()[index].GetValue(args[2])!), Is.EqualTo(Marshal.ReadInt32(output, index * 4)));
                }
            }
            finally { Marshal.FreeHGlobal(first); Marshal.FreeHGlobal(second); Marshal.FreeHGlobal(output); }
        }

        TypeDefinition Define(TypeAnalysisContext type, string name)
        {
            var definition = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(definition); type.PutExtraData("AsmResolverType", definition);
            foreach (var field in type.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset))
            { var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single); definition.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted); }
            return definition;
        }
        void CopyInto(int offset, Register source)
        {
            body.Add(new Instruction(3, OpCode.Move, new StackOffset(offset) { WidthBits = 64 }, new MemoryOperand(source) { WidthBits = 64 }));
            body.Add(new Instruction(4, OpCode.Move, new StackOffset(offset + 8) { WidthBits = 32 }, new MemoryOperand(source, addend: 8) { WidthBits = 32 }));
        }
        void CopyOut(int offset, Register destination)
        {
            body.Add(new Instruction(13, OpCode.Move, new MemoryOperand(destination) { WidthBits = 64 }, new StackOffset(offset) { WidthBits = 64 }));
            body.Add(new Instruction(14, OpCode.Move, new MemoryOperand(destination, addend: 8) { WidthBits = 32 }, new StackOffset(offset + 8) { WidthBits = 32 }));
        }
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeRun(nint first, nint second, nint output);
}
