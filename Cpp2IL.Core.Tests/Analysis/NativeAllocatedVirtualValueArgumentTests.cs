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
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeAllocatedVirtualValueArgumentTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext image = null!;
    private TypeAnalysisContext color = null!;
    private MethodAnalysisContext target = null!;
    private int slot;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        image = app.AssembliesByName["UnityEngine.UI"].GetTypeByFullName("UnityEngine.UI.Image")!;
        var graphic = app.AssembliesByName["UnityEngine.UI"].GetTypeByFullName("UnityEngine.UI.Graphic")!;
        slot = graphic.Methods.Single(method => method.Name == "set_color").Definition!.slot;
        target = MetadataResolver.ResolveVTableSlot(app, image, slot)!;
        Assert.That(target.IsVirtual, Is.True);
        color = target.Parameters.Single().ParameterType;
        Assert.That(TypeSizes.UnboxedSize(color, 8), Is.EqualTo(16));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void EarlyBindingKeepsAllBitsPrivateAndCallsTheOverrideOnce(bool loaded)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires a Linux x64 native execution host");
        var assembly = new AssemblyDefinition("AllocatedVirtualValues" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("AllocatedVirtualValues.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Color", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(value);
        var parent = new TypeDefinition("Tests", "Base", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var derived = new TypeDefinition("Tests", "Derived", A.TypeAttributes.Public, parent);
        module.TopLevelTypes.Add(parent); module.TopLevelTypes.Add(derived);
        var counter = new FieldDefinition("Count", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        var observed = new FieldDefinition("Bits", A.FieldAttributes.Public, module.CorLibTypeFactory.UInt64);
        parent.Fields.Add(counter); parent.Fields.Add(observed);
        var declaration = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Virtual | A.MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [value.ToTypeSignature()]));
        parent.Methods.Add(declaration); declaration.CilMethodBody = new CilMethodBody();
        // A direct base call has a different effect, so the comparison proves
        // that binding an argument did not devirtualize the original dispatch.
        declaration.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        declaration.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, -1);
        declaration.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, counter);
        declaration.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var implementation = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Virtual,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [value.ToTypeSignature()]));
        derived.Methods.Add(implementation); implementation.CilMethodBody = new CilMethodBody();
        var fields = color.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        var oldColor = color.GetExtraData<TypeDefinition>("AsmResolverType");
        var oldImage = image.GetExtraData<TypeDefinition>("AsmResolverType");
        var oldOwner = target.DeclaringType!.GetExtraData<TypeDefinition>("AsmResolverType");
        var oldTarget = target.GetExtraData<MethodDefinition>("AsmResolverMethod");
        var oldFields = fields.Select(field => field.GetExtraData<FieldDefinition>("AsmResolverField")).ToArray();
        try
        {
            color.PutExtraData("AsmResolverType", value);
            image.PutExtraData("AsmResolverType", derived);
            target.DeclaringType.PutExtraData("AsmResolverType", parent);
            target.PutExtraData("AsmResolverMethod", declaration);
            foreach (var field in fields)
            {
                var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
                value.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
            }
            var il = implementation.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, counter);
            il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, counter);
            il.Add(CilOpCodes.Ldarg_0);
            il.Add(CilOpCodes.Ldarga, implementation.Parameters[0]); il.Add(CilOpCodes.Ldind_I8);
            il.Add(CilOpCodes.Ldarga, implementation.Parameters[0]); il.Add(CilOpCodes.Ldc_I4, 8); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Ldind_I8); il.Add(CilOpCodes.Xor); il.Add(CilOpCodes.Stfld, observed);
            il.Add(CilOpCodes.Ldarga, implementation.Parameters[0]); il.Add(CilOpCodes.Ldc_R4, 1f); il.Add(CilOpCodes.Stfld, value.Fields[0]);
            il.Add(CilOpCodes.Ret);
            int[] patterns = [0, 1, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7f800000,
                unchecked((int)0xff800000), 0x7fc12345, 0x7f812345];
            var inputs = patterns.SelectMany(bits => Enumerable.Range(0, 4).Select(lane =>
            {
                int[] lanes = [0x3f800001, 0x40000001, 0x40400001, 0x40800001]; lanes[lane] = bits; return lanes;
            })).ToArray();
            for (var index = 0; index < inputs.Length; index++)
            {
                var (context, call, _, _) = Caller(loaded, inputs[index]);
                var native = context.ControlFlowGraph!.Instructions.Select(instruction => instruction.ToString()).ToArray();
                var signatures = NativeStackValueArguments.ResolveIndirectMethodInfoTargets(context, context.ControlFlowGraph);
                Assert.That(signatures[call], Is.SameAs(target));
                Assert.That(context.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(native));
                NativeStackValueArguments.Bind(context);
                Assert.That(call.OpCode, Is.EqualTo(OpCode.IndirectCall));
                Assert.That(call.Operands[3], Is.TypeOf<Register>());
                Assert.That(((Register)call.Operands[3]).IsNativeValueStorage, Is.True);
                Finish(context);
                Assert.That(context.ControlFlowGraph.Instructions.Single(instruction => instruction.IsCall).IsVirtualCall, Is.True);
                var run = new MethodDefinition("Run" + index, A.MethodAttributes.Public | A.MethodAttributes.Static,
                    MethodSignature.CreateStatic(derived.ToTypeSignature()));
                derived.Methods.Add(run); IlGenerator.GenerateIl(context, run);
                Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            }
            var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var table = Marshal.AllocHGlobal(0x138 + slot * 16 + 16);
            var storage = Marshal.AllocHGlobal(32);
            try
            {
                using var nativeTarget = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("83411001488b024833420848894118c7020000803fc3"));
                Marshal.WriteIntPtr(table, 0x138 + slot * 16, nativeTarget.CodeAddress);
                Marshal.WriteIntPtr(table, 0x138 + slot * 16 + 8, new IntPtr(0x1234));
                foreach (var bytes in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
                {
                    var type = R.Assembly.Load(bytes).GetType("Tests.Derived")!;
                    for (var index = 0; index < inputs.Length; index++)
                    {
                        Marshal.WriteIntPtr(storage, table); Marshal.WriteInt32(storage, 16, 0); Marshal.WriteInt64(storage, 24, 0);
                        using var cpu = new X86PointerMemoryTests.NativeProgram(NativeCaller(storage, inputs[index], loaded));
                        var returned = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address)();
                        Assert.That(returned, Is.EqualTo(storage));
                        var actual = type.GetMethod("Run" + index)!.Invoke(null, [])!;
                        var lanes = inputs[index];
                        var expected = ((ulong)(uint)lanes[0] | (ulong)(uint)lanes[1] << 32)
                            ^ ((ulong)(uint)lanes[2] | (ulong)(uint)lanes[3] << 32);
                        Assert.That((ulong)Marshal.ReadInt64(storage, 24), Is.EqualTo(expected));
                        Assert.That(type.GetField("Bits")!.GetValue(actual), Is.EqualTo(expected));
                        Assert.That(Marshal.ReadInt32(storage, 16), Is.EqualTo(1));
                        Assert.That(type.GetField("Count")!.GetValue(actual), Is.EqualTo(1));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(storage); Marshal.FreeHGlobal(table); }
        }
        finally
        {
            color.PutExtraData("AsmResolverType", oldColor!); image.PutExtraData("AsmResolverType", oldImage!);
            target.DeclaringType.PutExtraData("AsmResolverType", oldOwner!); target.PutExtraData("AsmResolverMethod", oldTarget!);
            for (var index = 0; index < fields.Length; index++) fields[index].PutExtraData("AsmResolverField", oldFields[index]!);
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AProvenRawAllocatorBindsThePrivateValueBeforeMetadataResolution(bool loaded)
    {
        var address = app.GetOrCreateKeyFunctionAddresses().Pairs.First(pair => pair.Key == "il2cpp_object_new" && pair.Value != 0).Value;
        var typeSlot = app.LibCpp2IlContext.Metadata.metadataUsageDic![(uint)LibCpp2IL.MetadataUsageType.TypeInfo]
            .Select(entry => app.Binary.GetRawMetadataUsage(entry.Key)).First(candidate =>
                app.LibCpp2IlContext.GetRawTypeGlobalByAddress(candidate) is { IsValid: true } usage
                && NativeMethodInfoDispatchRecovery.SameType(app.ResolveIl2CppType(usage.AsType()), image));
        var (context, call, allocation, _) = Caller(loaded, [1, 2, 3, 4]);
        allocation.OpCode = OpCode.Call;
        allocation.SetOperands(new Immediate(unchecked((long)address)), new Register(null, "rax"));
        app.InstructionSet.CallingConventionResolver!.AddUnmanagedArguments(allocation, app, address);
        var instructions = context.ControlFlowGraph!.Instructions.ToList();
        instructions.Insert(0, new Instruction(0, OpCode.Move, new Register(null, "rcx"),
            new MemoryOperand { Addend = (long)typeSlot, WidthBits = 64 }));
        instructions.Insert(2, new Instruction(0, OpCode.Move, new Register(null, "rdi"), new Register(null, "rax")));
        for (var index = 0; index < instructions.Count; index++) instructions[index].Index = index;
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var before = instructions.Select(instruction => instruction.ToString()).ToArray();
        Assert.That(NativeStackValueArguments.ResolveIndirectMethodInfoTargets(context, context.ControlFlowGraph)[call], Is.SameAs(target));
        Assert.That(instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before));
        NativeStackValueArguments.Bind(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(((Register)call.Operands[3]).IsNativeValueStorage, Is.True);
        Assert.That(allocation.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(((Immediate)allocation.Operands[0]).UnsignedValue, Is.EqualTo(address));
    }

    [TestCase("different receiver")]
    [TestCase("missing allocation")]
    [TestCase("unknown allocator")]
    [TestCase("unaligned slot")]
    [TestCase("narrow class")]
    [TestCase("narrow entry")]
    [TestCase("table write")]
    [TestCase("later table write")]
    [TestCase("incomplete arguments")]
    [TestCase("clobbered entry")]
    [TestCase("missing incoming allocation")]
    public void AnUnprovenVirtualSignatureLeavesEveryNativeOperandUnchanged(string reason)
    {
        var (context, call, allocation, klass) = Caller(reason == "clobbered entry", [0, 0, 0, 0]);
        var instructions = context.ControlFlowGraph!.Instructions.ToList();
        if (reason is "missing allocation" or "missing incoming allocation") allocation.SetOperands(new Register(null, "rdi"), new Immediate(0));
        if (reason is "missing allocation" or "missing incoming allocation") allocation.OpCode = OpCode.Move;
        if (reason == "unknown allocator") { allocation.OpCode = OpCode.Call; allocation.SetOperands(new Immediate(1), new Register(null, "rdi"), new Register(null, "rcx")); }
        if (reason == "different receiver")
            instructions.Insert(instructions.IndexOf(call), new Instruction(call.Index, OpCode.Newobj, new Register(null, "rcx"), image));
        if (reason == "unaligned slot") call.SetOperand(0, ((MemoryOperand)call.Operands[0]) with { Addend = 0x138 + slot * 16 + 1 });
        if (reason == "narrow class") klass.SetOperand(1, ((MemoryOperand)klass.Operands[1]) with { WidthBits = 32 });
        if (reason == "narrow entry") call.SetOperand(0, ((MemoryOperand)call.Operands[0]) with { WidthBits = 32 });
        if (reason is "table write" or "later table write")
        {
            if (reason == "later table write") instructions.Insert(instructions.IndexOf(call),
                new Instruction(call.Index, OpCode.Move, new Register(null, "rbx"), new Register(null, "rax")));
            instructions.Insert(instructions.IndexOf(call) + (reason == "later table write" ? 1 : 0),
                new Instruction(call.Index, OpCode.Move, new MemoryOperand(new Register(null, reason == "later table write" ? "rbx" : "rax"))
                    { WidthBits = 64, Addend = 0x138 + slot * 16 }, new Immediate(1)));
        }
        if (reason == "incomplete arguments") call.SetOperands(call.Operands.Take(4).ToList());
        if (reason == "clobbered entry")
            instructions.Insert(instructions.IndexOf(call), new Instruction(call.Index, OpCode.Call, new Immediate(1), new Register(null, "rax")));
        if (reason == "missing incoming allocation")
        {
            var good = new Instruction(-1, OpCode.Newobj, new Register(null, "rdi"), image);
            instructions.Insert(0, good);
            instructions.Insert(1, new Instruction(-1, OpCode.ConditionalJump, klass, new Register(null, "choice")));
        }
        for (var index = 0; index < instructions.Count; index++) instructions[index].Index = index;
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var before = context.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()).ToArray();
        var targets = NativeStackValueArguments.ResolveIndirectMethodInfoTargets(context, context.ControlFlowGraph);
        Assert.That(targets.ContainsKey(call), Is.False);
        NativeStackValueArguments.Bind(context);
        Assert.That(context.ControlFlowGraph.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.IndirectCall));
    }

    private (MethodAnalysisContext Context, Instruction Call, Instruction Allocation, Instruction Klass) Caller(bool loaded, int[] bits)
    {
        var allocation = new Instruction(0, OpCode.Newobj, new Register(null, "rdi"), image) { NativeAllocatorInitializesClass = true };
        var klass = new Instruction(3, OpCode.Move, new Register(null, "rax"), new MemoryOperand(new Register(null, "rdi")) { WidthBits = 64 });
        var instructions = new List<Instruction> { allocation,
            new(1, OpCode.Move, new StackOffset(-0x28) { WidthBits = 64 }, new Immediate((long)((uint)bits[0] | (ulong)(uint)bits[1] << 32))),
            new(2, OpCode.Move, new StackOffset(-0x20) { WidthBits = 64 }, new Immediate((long)((uint)bits[2] | (ulong)(uint)bits[3] << 32))), klass,
            new(4, OpCode.Move, new Register(null, "rdx"), new AddressOf(new StackOffset(-0x28))),
            new(5, OpCode.Move, new Register(null, "rcx"), new Register(null, "rdi")),
            new(6, OpCode.Move, new Register(null, "r8"), new MemoryOperand(new Register(null, "rax")) { WidthBits = 64, Addend = 0x138 + slot * 16 + 8 }) };
        IOperand entry = new MemoryOperand(new Register(null, "rax")) { WidthBits = 64, Addend = 0x138 + slot * 16 };
        if (loaded)
        {
            instructions.Add(new(instructions.Count, OpCode.Move, new Register(null, "r11"), entry)); entry = new Register(null, "r11");
        }
        var call = new Instruction(instructions.Count, OpCode.IndirectCall, entry, new Register(null, "rax"));
        app.InstructionSet.CallingConventionResolver!.AddUnmanagedArguments(call, app, 0);
        instructions.Add(call); instructions.Add(new(instructions.Count, OpCode.Return, new Register(null, "rdi")));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", image, R.MethodAttributes.Public | R.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        return (context, call, allocation, klass);
    }

    private static void Finish(MethodAnalysisContext context)
    {
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph!);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph!);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
        CallResultRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context); MetadataResolver.RemoveUnusedVirtualDispatchLookups(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        FloatLiteralRecovery.Run(context); CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
    }

    private byte[] NativeCaller(IntPtr instance, int[] bits, bool loaded)
    {
        var code = Convert.FromHexString("534883ec4048b8").ToList(); code.AddRange(BitConverter.GetBytes(instance.ToInt64()));
        code.AddRange(Convert.FromHexString("4889c348b8")); code.AddRange(BitConverter.GetBytes((uint)bits[0] | (ulong)(uint)bits[1] << 32));
        code.AddRange(Convert.FromHexString("488944242048b8")); code.AddRange(BitConverter.GetBytes((uint)bits[2] | (ulong)(uint)bits[3] << 32));
        code.AddRange(Convert.FromHexString("4889442428488b03488d5424204889d94c8b80")); code.AddRange(BitConverter.GetBytes(0x138 + slot * 16 + 8));
        code.AddRange(Convert.FromHexString(loaded ? "4c8b98" : "ff90")); code.AddRange(BitConverter.GetBytes(0x138 + slot * 16));
        if (loaded) code.AddRange(Convert.FromHexString("41ffd3"));
        code.AddRange(Convert.FromHexString("4889d84883c4405bc3")); return code.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate IntPtr Compute();
}
