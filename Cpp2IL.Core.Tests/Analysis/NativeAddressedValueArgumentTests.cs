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

public class NativeAddressedValueArgumentTests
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

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void CompletePrivateCopiesKeepAllBitsEvenWhenTheCalleeWrites(bool mutate, bool repeat)
    {
        if (!RuntimeInformation.IsOSPlatform(OSPlatform.Linux) || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires a Linux x64 native execution host");
        var assembly = new AssemblyDefinition("AddressedValues" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("AddressedValues.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Color", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(model); color.PutExtraData("AsmResolverType", model);
        var fields = color.Fields.Where(field => !field.IsStatic).ToArray();
        Assert.That(fields.Select(field => field.Offset), Is.EqualTo(new[] { 0, 4, 8, 12 }));
        foreach (var field in fields)
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var target = Target();
        var callee = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [model.ToTypeSignature()]));
        owner.Methods.Add(callee); target.PutExtraData("AsmResolverMethod", callee);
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
        var (context, source, copy, result, call) = Caller(target);
        var instructions = context.ControlFlowGraph!.Blocks.SelectMany(block => block.Instructions).ToList();
        if (repeat)
        {
            var firstCall = new Instruction(1, OpCode.CallVoid, target, new AddressOf(copy));
            instructions.Insert(instructions.IndexOf(call), firstCall);
            context.GetExtraData<Dictionary<Instruction, int>>(NativeAddressedValueArguments.CallFramesKey)!.Add(firstCall, -0x48);
            var nextCopy = new Instruction(2, OpCode.Move, copy, source);
            instructions.Insert(instructions.IndexOf(call), nextCopy);
            context.GetExtraData<Dictionary<Instruction, NativeAddressedValueArguments.NativeCopy>>(NativeAddressedValueArguments.CopiesKey)!
                .Add(nextCopy, new(-0x28, 128, -0x48));
            context.GetExtraData<Dictionary<string, List<StackOffset>>>(StackAnalyzer.StackSlotAccessesKey)![copy.Register.Name]
                .Add(new StackOffset(-0x28) { WidthBits = 128 });
            context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        }
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [model.ToTypeSignature()]));
        owner.Methods.Add(run); IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var calleeBytes = Convert.FromHexString("488b01488b51084831d0" + (mutate ? "c7010000803f" : "") + "c3");
        var program = Convert.FromHexString("534883ec404889cb").ToList();
        for (var index = 0; index < (repeat ? 2 : 1); index++)
        {
            program.AddRange(Convert.FromHexString("0f10030f11442420488d4c242031d2"));
            program.Add(0xe8); program.AddRange(BitConverter.GetBytes(128 - program.Count - 4));
        }
        program.AddRange(Convert.FromHexString("4883c4405bc3"));
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Count)).Concat(calleeBytes).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
        var storage = Marshal.AllocHGlobal(16);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var loaded = R.Assembly.Load(image); var type = loaded.GetType("Tests.Color")!;
                var invoke = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7f800000, unchecked((int)0xff800000), 0x7fc12345, 0x7f812345 })
                for (var lane = 0; lane < 4; lane++)
                {
                    int[] values = [0x3f800001, 0x40000001, 0x40400001, 0x40800001]; values[lane] = bits;
                    var value = Activator.CreateInstance(type)!;
                    for (var index = 0; index < 4; index++)
                    {
                        Marshal.WriteInt32(storage, index * 4, values[index]);
                        type.GetField(fields[index].Name)!.SetValue(value, BitConverter.Int32BitsToSingle(values[index]));
                    }
                    var expected = native(storage);
                    Assert.That(expected, Is.EqualTo(((uint)values[0] | (ulong)(uint)values[1] << 32) ^ ((uint)values[2] | (ulong)(uint)values[3] << 32)));
                    Assert.That(invoke.Invoke(null, [value]), Is.EqualTo(expected));
                    for (var index = 0; index < 4; index++)
                    {
                        Assert.That(Marshal.ReadInt32(storage, index * 4), Is.EqualTo(values[index]));
                        Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(fields[index].Name)!.GetValue(value)!), Is.EqualTo(values[index]));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("untyped")]
    [TestCase("scalar")]
    [TestCase("same name")]
    [TestCase("raw storage")]
    [TestCase("missing copy")]
    [TestCase("missing source")]
    [TestCase("read afterwards")]
    [TestCase("second call")]
    [TestCase("escaping address")]
    [TestCase("partial store")]
    [TestCase("intervening call")]
    [TestCase("missing proof")]
    [TestCase("narrow copy")]
    [TestCase("outside frame")]
    [TestCase("alignment")]
    [TestCase("argument alignment")]
    [TestCase("shadow space")]
    [TestCase("released frame")]
    [TestCase("missing call frame")]
    [TestCase("overlapping access")]
    public void UnprovenStorageCannotBecomeAManagedValue(string reason)
    {
        var (context, source, copy, result, call) = Caller(Target());
        var block = context.ControlFlowGraph!.FindBlockByInstruction(call)!;
        if (reason == "untyped") copy.Type = null;
        if (reason == "scalar") copy.Type = app.SystemTypes.SystemSingleType;
        if (reason == "same name") copy.Type = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "UnityEngine", "Color",
            app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType")!, R.TypeAttributes.Public | R.TypeAttributes.SequentialLayout);
        if (reason == "raw storage") copy.Register.LocalStorageSizeBytes = 16;
        if (reason == "missing copy") block.Instructions.RemoveAt(0);
        if (reason == "missing source") source.ParameterIndex = null;
        if (reason == "read afterwards") block.Instructions.Insert(2, new Instruction(2, OpCode.Move, source, copy));
        if (reason == "second call") block.Instructions.Insert(2, new Instruction(2, OpCode.Call, (MethodAnalysisContext)call.Operands[0], result, new AddressOf(copy)));
        if (reason == "escaping address") block.Instructions.Insert(1, new Instruction(1, OpCode.Move, result, new AddressOf(copy)));
        if (reason == "partial store") block.Instructions[0] = new Instruction(0, OpCode.Move, new MemoryOperand(copy) { WidthBits = 32 }, new Immediate(1));
        if (reason == "intervening call") block.Instructions.Insert(1, new Instruction(1, OpCode.CallVoid, new Immediate(1)));
        var copies = context.GetExtraData<Dictionary<Instruction, NativeAddressedValueArguments.NativeCopy>>(NativeAddressedValueArguments.CopiesKey)!;
        var original = copies.Single().Key;
        if (reason == "missing proof") context.RemoveExtraData(NativeAddressedValueArguments.CopiesKey);
        if (reason == "narrow copy") copies[original] = new(-0x28, 32, -0x48);
        if (reason == "outside frame") copies[original] = new(-0x28, 128, -0x20);
        if (reason == "alignment") copies[original] = new(-0x28, 128, -0x48, 32);
        if (reason == "argument alignment") copies[original] = new(-0x20, 128, -0x48);
        if (reason == "shadow space") context.GetExtraData<Dictionary<Instruction, int>>(NativeAddressedValueArguments.CallFramesKey)![call] = -0x30;
        if (reason == "released frame") context.GetExtraData<Dictionary<Instruction, int>>(NativeAddressedValueArguments.CallFramesKey)![call] = 0;
        if (reason == "missing call frame") context.RemoveExtraData(NativeAddressedValueArguments.CallFramesKey);
        if (reason == "overlapping access") context.GetExtraData<Dictionary<string, List<StackOffset>>>(StackAnalyzer.StackSlotAccessesKey)!
            .Add("stack_-24", [new StackOffset(-0x24) { WidthBits = 32 }]);
        var before = context.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(() => NativeAddressedValueArguments.Recover(context), Throws.TypeOf<DecompilerException>());
        Assert.That(context.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [Test]
    public void ByReferenceCallsKeepTheirActualStorage()
    {
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Touch", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [new ByRefTypeAnalysisContext(color)]);
        var (context, _, copy, _, call) = Caller(target);
        NativeAddressedValueArguments.Recover(context);
        Assert.That(call.Operands[2], Is.TypeOf<AddressOf>());
        Assert.That(((AddressOf)call.Operands[2]).Target, Is.SameAs(copy));
    }

    private InjectedMethodAnalysisContext Target() => new(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
        R.MethodAttributes.Public | R.MethodAttributes.Static, [color]);

    private (MethodAnalysisContext Context, LocalVariable Source, LocalVariable Copy, LocalVariable Result, Instruction Call) Caller(MethodAnalysisContext target)
    {
        var source = new LocalVariable("input", new Register(null, "rcx"), color) { ParameterIndex = 0 };
        var copy = new LocalVariable("copy", new Register(null, "stack_-28", 1), color);
        var result = new LocalVariable("result", new Register(null, "rax", 1), app.SystemTypes.SystemUInt64Type);
        var call = new Instruction(1, OpCode.Call, target, result, new AddressOf(copy));
        var initialization = new Instruction(0, OpCode.Move, copy, source);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [color])
        {
            ControlFlowGraph = new ISILControlFlowGraph([initialization, call, new Instruction(2, OpCode.Return, result)]),
            Locals = [source, copy, result], ParameterLocals = [source],
        };
        context.PutExtraData(NativeAddressedValueArguments.CopiesKey,
            new Dictionary<Instruction, NativeAddressedValueArguments.NativeCopy> { [initialization] = new(-0x28, 128, -0x48) });
        context.PutExtraData(NativeAddressedValueArguments.CallFramesKey, new Dictionary<Instruction, int> { [call] = -0x48 });
        context.PutExtraData(StackAnalyzer.StackSlotAccessesKey,
            new Dictionary<string, List<StackOffset>> { [copy.Register.Name] = [new StackOffset(-0x28) { WidthBits = 128 }] });
        return (context, source, copy, result, call);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Compute(IntPtr value);
}
