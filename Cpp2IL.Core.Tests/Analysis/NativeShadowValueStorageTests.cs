using System;
using System.Collections.Generic;
using System.Linq;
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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeShadowValueStorageTests
{
    [TestCase("partial")]
    [TestCase("missing branch")]
    [TestCase("early read")]
    [TestCase("escaped")]
    [TestCase("indexed")]
    [TestCase("indexed frame base")]
    [TestCase("crossing access")]
    [TestCase("alignment")]
    [TestCase("loop entry read")]
    [TestCase("incompatible")]
    [TestCase("references")]
    [TestCase("layout")]
    [TestCase("raw call")]
    [TestCase("return address")]
    [TestCase("incoming argument")]
    public void UnprovedShadowBytesAndAddressesKeepTheirOriginalStorage(string problem)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector2")!;
        if (problem is "references" or "layout")
        {
            var custom = app.AssembliesByName["Assembly-CSharp"].InjectType("Tests", "Shadow" + problem, app.SystemTypes.SystemValueTypeType,
                TypeAttributes.Public | TypeAttributes.Sealed | (problem == "layout" ? TypeAttributes.AutoLayout : TypeAttributes.SequentialLayout));
            var field = custom.InjectFieldContext("Storage", problem == "references" ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemUInt64Type, FieldAttributes.Public);
            field.Offset = 0; value = custom;
        }
        var reference = new ByRefTypeAnalysisContext(value);
        var other = problem == "incompatible" ? new ByRefTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DateTime")!) : reference;
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, [reference, other]);
        var start = problem == "return address" ? 0 : problem == "incoming argument" ? 0x28 : 8;
        var pointer = new Register(null, "rcx"); var result = new Register(null, "rax");
        var call = new Instruction(6, OpCode.Call, target, result, pointer, pointer);
        if (problem == "raw call") call.NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9"];
        var instructions = new List<Instruction>
        {
            new(0, OpCode.Move, new StackOffset(start) { WidthBits = 32, IsFloatingPoint = true }, new FloatLiteral(1)),
            new(1, OpCode.Move, pointer, new AddressOf(new StackOffset(start))),
        };
        if (problem == "early read") instructions.Add(new Instruction(2, OpCode.Move, result, new StackOffset(start + 4) { WidthBits = 32 }));
        if (problem == "missing branch") instructions.Add(new Instruction(2, OpCode.ConditionalJump, call, new Register(null, "ZF")));
        if (problem != "partial") instructions.Add(new Instruction(3, OpCode.Move,
            new StackOffset(start + 4) { WidthBits = 32, IsFloatingPoint = true }, new FloatLiteral(2)));
        if (problem == "escaped") instructions.Add(new Instruction(4, OpCode.Move, new MemoryOperand(new Register(null, "rbx")) { WidthBits = 64 }, pointer));
        if (problem == "indexed") instructions.Add(new Instruction(4, OpCode.Move, result,
            new MemoryOperand(pointer, new Register(null, "rdx"), 1) { WidthBits = 32 }));
        if (problem == "indexed frame base")
        {
            instructions.Add(new Instruction(4, OpCode.Move, result, new AddressOf(new StackOffset(start - 8))));
            instructions.Add(new Instruction(5, OpCode.Move, new Register(null, "r8"),
                new MemoryOperand(result, new Register(null, "rdx"), scale: 1) { WidthBits = 32 }));
        }
        if (problem is "crossing access" or "alignment") instructions.Add(new Instruction(4, OpCode.Move, result,
            new StackOffset(problem == "crossing access" ? start + 4 : start) { WidthBits = 64, RequiredAlignment = problem == "alignment" ? 16 : 0 }));
        if (problem == "loop entry read")
        {
            instructions.Insert(0, new Instruction(-1, OpCode.ConditionalJump, call, new Register(null, "ZF")));
            instructions.Add(new Instruction(5, OpCode.Jump, instructions[1]));
        }
        instructions.Add(call); instructions.Add(new Instruction(7, OpCode.Return, result));
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        var before = method.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()).ToArray();
        NativeReusedArgumentStorage.Bind(method, [(call, 2, value), (call, 3, other.ElementType)],
            NativeStackReturnBuffers.StackAddresses(method.ControlFlowGraph, true));
        Assert.That(method.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before));
        Assert.That(method.GetExtraData<object>(NativeStackReturnBuffers.TypesKey), Is.Null);
    }

    [Test]
    public void SplitFloatingHomeWritesKeepOneAddressAcrossCallsAndLoopIterations()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector2")!;
        var assembly = new AssemblyDefinition("ShadowValues" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ShadowValues.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Pair", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
        var fields = value.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        foreach (var field in fields)
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var reference = new ByRefTypeAnalysisContext(value);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, [reference, reference]);
        var observe = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [model.ToTypeSignature().MakeByReferenceType(), model.ToTypeSignature().MakeByReferenceType()]));
        owner.Methods.Add(observe); target.PutExtraData("AsmResolverMethod", observe);
        observe.CilMethodBody = new CilMethodBody(); var il = observe.CilMethodBody.Instructions;
        var different = new CilInstruction(CilOpCodes.Ldc_I8, 0L);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Brfalse, different.CreateLabel());
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldind_I8); il.Add(CilOpCodes.Ret); il.Add(different); il.Add(CilOpCodes.Ret);
        var code = new List<byte>();
        Emit("5356574883ec204889cb89d631ff85f67e00"); var earlyBranch = code.Count - 1; var loop = code.Count;
        Emit("f30f1003f30f104b04f30f11442440f30f114c2444488d4c24404889cae8");
        var callDisplacement = code.Count; code.AddRange(new byte[4]);
        Emit("488b442440");
        Emit("ffc73bfe7c00"); var loopBranch = code.Count - 1;
        Emit("eb00"); var exitBranch = code.Count - 1; var early = code.Count;
        Emit("31c0"); var done = code.Count; Emit("4883c4205f5e5bc3");
        code[earlyBranch] = checked((byte)(early - earlyBranch - 1)); code[loopBranch] = unchecked((byte)(loop - loopBranch - 1));
        code[exitBranch] = checked((byte)(done - exitBranch - 1));
        var displacement = BitConverter.GetBytes(128 - callDisplacement - 4);
        for (var index = 0; index < displacement.Length; index++) code[callDisplacement + index] = displacement[index];
        var program = code.ToArray();
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, [reference, app.SystemTypes.SystemInt32Type]) { RawBytes = new BinarySlice(program) };
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [model.ToTypeSignature().MakeByReferenceType(), module.CorLibTypeFactory.Int32])); owner.Methods.Add(run);
        app.MethodsByAddress[128] = [target];
        try { NativeReturnBufferMethodTests.Lift(caller, program); IlGenerator.GenerateIl(caller, run); }
        finally { app.MethodsByAddress.Remove(128); }
        Assert.That(caller.AnalysisWarnings, Is.Empty); Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(caller.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey), Contains.Key("native_reused_argument_8"));
        var original = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var rebuilt = NativeScalarStackStorageTests.Recompile(original);
        var nativeBytes = new byte[0xc0 + 20]; Convert.FromHexString("4883ec28e8370000004883c428c3").CopyTo(nativeBytes, 0);
        program.CopyTo(nativeBytes, 0x40); Convert.FromHexString("4839d17507830101488b01c331c0c3").CopyTo(nativeBytes, 0xc0);
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address); var memory = Marshal.AllocHGlobal(16);
        try
        {
            uint[] patterns = [0, 1, 0x80000000, 0x3f800000, 0x7f800000, 0x7fc12345, 0x7f812345, uint.MaxValue];
            foreach (var image in new[] { original, rebuilt })
            {
                var loaded = Assembly.Load(image); var pair = loaded.GetType("Tests.Pair")!; var call = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var first in patterns) foreach (var second in patterns) foreach (var iterations in new[] { 0, 1, 2, 7 })
                {
                    Marshal.WriteInt64(memory, 0, unchecked((long)(first | (ulong)second << 32))); Marshal.WriteInt64(memory, 8, 0x123456789abcdefL);
                    var input = Activator.CreateInstance(pair)!;
                    pair.GetField(fields[0].Name)!.SetValue(input, BitConverter.Int32BitsToSingle(unchecked((int)first)));
                    pair.GetField(fields[1].Name)!.SetValue(input, BitConverter.Int32BitsToSingle(unchecked((int)second)));
                    var expected = iterations == 0 ? 0 : unchecked(first + 1) | (ulong)second << 32;
                    Assert.That(native(memory, iterations, 0), Is.EqualTo(expected));
                    object[] arguments = [input, iterations]; Assert.That(call.Invoke(null, arguments), Is.EqualTo(expected));
                    Assert.That(unchecked((ulong)Marshal.ReadInt64(memory, 0)), Is.EqualTo(first | (ulong)second << 32));
                    Assert.That(Marshal.ReadInt64(memory, 8), Is.EqualTo(0x123456789abcdefL));
                    Assert.That(unchecked((uint)BitConverter.SingleToInt32Bits((float)pair.GetField(fields[0].Name)!.GetValue(arguments[0])!)), Is.EqualTo(first));
                    Assert.That(unchecked((uint)BitConverter.SingleToInt32Bits((float)pair.GetField(fields[1].Name)!.GetValue(arguments[0])!)), Is.EqualTo(second));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
        void Emit(string hex) => code.AddRange(Convert.FromHexString(hex));
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeCall(IntPtr input, int iterations, long unused);
}
