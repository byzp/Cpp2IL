using System;
using System.Collections.Generic;
using System.Linq;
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
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeAddressedValueJoinedSourceTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext color = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        color = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Color")!;
    }

    [TestCase(false)]
    [TestCase(true)]
    public void EveryIncomingValueKeepsItsBitsAndItsPrivateCallCopy(bool mutate)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires a Linux x64 native execution host");
        var assembly = new AssemblyDefinition("JoinedValues" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("JoinedValues.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Color", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(model);
        color.PutExtraData("AsmResolverType", model);
        var fields = color.Fields.Where(field => !field.IsStatic).ToArray();
        foreach (var field in fields)
        {
            var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            model.Fields.Add(definition);
            field.PutExtraData("AsmResolverField", definition);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var target = Target();
        var callee = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [model.ToTypeSignature()]));
        owner.Methods.Add(callee);
        target.PutExtraData("AsmResolverMethod", callee);
        callee.CilMethodBody = new CilMethodBody();
        var il = callee.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarga, callee.Parameters[0]); il.Add(CilOpCodes.Ldind_I8);
        il.Add(CilOpCodes.Ldarga, callee.Parameters[0]); il.Add(CilOpCodes.Ldc_I4, 8); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Ldind_I8); il.Add(CilOpCodes.Xor);
        if (mutate)
        {
            il.Add(CilOpCodes.Ldarga, callee.Parameters[0]); il.Add(CilOpCodes.Ldc_R4, 1f); il.Add(CilOpCodes.Stfld, model.Fields[0]);
        }
        il.Add(CilOpCodes.Ret);
        var (context, _, _, _, _) = Caller(target);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64,
                [model.ToTypeSignature(), model.ToTypeSignature(), module.CorLibTypeFactory.Boolean]));
        owner.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var calleeBytes = Convert.FromHexString("488b01488b51084831d0" + (mutate ? "c7010000803f" : "") + "c3");
        var program = Convert.FromHexString("534883ec404585c074034889d14889cb0f10030f11442420488d4c242031d2").ToList();
        program.Add(0xe8); program.AddRange(BitConverter.GetBytes(128 - program.Count - 4));
        program.AddRange(Convert.FromHexString("4883c4405bc3"));
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Count)).Concat(calleeBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
        var storage = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var loaded = R.Assembly.Load(image); var type = loaded.GetType("Tests.Color")!;
                var invoke = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, 0x7f812345 })
                for (var lane = 0; lane < 4; lane++)
                foreach (var chooseRight in new[] { false, true })
                {
                    int[] left = [0x3f800001, 0x40000001, 0x40400001, 0x40800001]; left[lane] = bits;
                    int[] right = [0x40800002, 0x40400002, 0x40000002, 0x3f800002]; right[lane] = ~bits;
                    var values = new[] { Activator.CreateInstance(type)!, Activator.CreateInstance(type)! };
                    for (var side = 0; side < 2; side++)
                    for (var index = 0; index < 4; index++)
                    {
                        var value = (side == 0 ? left : right)[index];
                        Marshal.WriteInt32(storage, side * 16 + index * 4, value);
                        type.GetField(fields[index].Name)!.SetValue(values[side], BitConverter.Int32BitsToSingle(value));
                    }
                    var expected = native(storage, storage + 16, chooseRight ? 1 : 0);
                    var selected = chooseRight ? right : left;
                    Assert.That(expected, Is.EqualTo(((uint)selected[0] | (ulong)(uint)selected[1] << 32)
                        ^ ((uint)selected[2] | (ulong)(uint)selected[3] << 32)));
                    Assert.That(invoke.Invoke(null, [values[0], values[1], chooseRight]), Is.EqualTo(expected));
                    for (var side = 0; side < 2; side++)
                    for (var index = 0; index < 4; index++)
                    {
                        var original = (side == 0 ? left : right)[index];
                        Assert.That(Marshal.ReadInt32(storage, side * 16 + index * 4), Is.EqualTo(original));
                        Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(fields[index].Name)!.GetValue(values[side])!), Is.EqualTo(original));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("missing assignment")]
    [TestCase("partial assignment")]
    [TestCase("wrong source")]
    [TestCase("cycle")]
    public void AnyUnprovenIncomingPathKeepsTheAddressedCallUnchanged(string reason)
    {
        var (context, joined, choose, incoming, call) = Caller(Target());
        if (reason == "missing assignment") { incoming.OpCode = OpCode.Nop; incoming.SetOperands(); }
        if (reason == "partial assignment") incoming.SetOperands(new MemoryOperand(joined) { WidthBits = 32 }, new Immediate(1));
        if (reason == "wrong source") incoming.SetOperand(1, new Immediate(0));
        if (reason == "cycle")
        {
            var loop = new Instruction(incoming.Index, OpCode.ConditionalJump, incoming, choose);
            loop.SetOperand(0, loop);
            var instructions = context.ControlFlowGraph!.Blocks.SelectMany(part => part.Instructions).OrderBy(instruction => instruction.Index).ToList();
            instructions[instructions.IndexOf(incoming)] = loop;
            instructions[0].SetOperand(0, loop);
            context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        }
        var before = context.ControlFlowGraph!.Instructions.Select(instruction => instruction.ToString()).ToArray();
        Assert.That(() => NativeAddressedValueArguments.Recover(context), Throws.TypeOf<DecompilerException>());
        Assert.That(context.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before));
        Assert.That(call.Operands[2], Is.TypeOf<AddressOf>());
    }

    private InjectedMethodAnalysisContext Target() => new(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
        R.MethodAttributes.Public | R.MethodAttributes.Static, [color]);

    private (MethodAnalysisContext Context, LocalVariable Joined, LocalVariable Choose, Instruction Incoming, Instruction Call) Caller(MethodAnalysisContext target)
    {
        var left = new LocalVariable("left", new Register(null, "rcx"), color) { ParameterIndex = 0 };
        var right = new LocalVariable("right", new Register(null, "rdx"), color) { ParameterIndex = 1 };
        var choose = new LocalVariable("choose", new Register(null, "r8"), app.SystemTypes.SystemBooleanType) { ParameterIndex = 2 };
        var joined = new LocalVariable("joined", new Register(null, "xmm0", 3), color);
        var copy = new LocalVariable("copy", new Register(null, "stack_-28", 1), color);
        var result = new LocalVariable("result", new Register(null, "rax", 1), app.SystemTypes.SystemUInt64Type);
        var incoming = new Instruction(3, OpCode.Move, joined, right);
        var initialization = new Instruction(4, OpCode.Move, copy, joined);
        var call = new Instruction(5, OpCode.Call, target, result, new AddressOf(copy));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [color, color, app.SystemTypes.SystemBooleanType])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.ConditionalJump, incoming, choose),
                new Instruction(1, OpCode.Move, joined, left), new Instruction(2, OpCode.Jump, initialization),
                incoming, initialization, call, new Instruction(6, OpCode.Return, result)]),
            Locals = [left, right, choose, joined, copy, result], ParameterLocals = [left, right, choose],
        };
        context.PutExtraData(NativeAddressedValueArguments.CopiesKey,
            new Dictionary<Instruction, NativeAddressedValueArguments.NativeCopy> { [initialization] = new(-0x28, 128, -0x48) });
        context.PutExtraData(NativeAddressedValueArguments.CallFramesKey, new Dictionary<Instruction, int> { [call] = -0x48 });
        context.PutExtraData(StackAnalyzer.StackSlotAccessesKey,
            new Dictionary<string, List<StackOffset>> { [copy.Register.Name] = [new StackOffset(-0x28) { WidthBits = 128 }] });
        return (context, joined, choose, incoming, call);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Compute(IntPtr left, IntPtr right, int chooseRight);
}
