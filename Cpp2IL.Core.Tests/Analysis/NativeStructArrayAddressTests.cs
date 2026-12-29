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
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using Native = Iced.Intel;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeStructArrayAddressTests
{
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate int NativeCall(IntPtr array, int index, int value);

    [Test]
    public void CheckedNativeAddressCallsMutateTheArrayAndKeepItsReferenceFields()
    {
        var fixture = Fixture();
        ArrayRecovery.Run(fixture.Context);
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Any(instruction => instruction.IsCall
            && instruction.Operands.Any(operand => operand is AddressOf { Target: ArrayAccess })), Is.True,
            string.Join(Environment.NewLine, fixture.Context.ControlFlowGraph.Blocks.Select(block => block.ToString())));
        LocalVariables.TypeAddressedLocals(fixture.Context);
        DeadCodeEliminator.Run(fixture.Context);
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var original = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([fixture.Assembly], [original])[0];
        foreach (var image in new[] { original, source })
        {
            var assembly = Assembly.Load(image);
            var cell = assembly.GetType("Tests.Cell")!;
            var valueField = cell.GetField("Value")!; var referenceField = cell.GetField("Identity")!;
            var method = assembly.GetType("Tests.Calls")!.GetMethod("Run")!;
            var array = Array.CreateInstance(cell, 3);
            var identities = Enumerable.Range(0, 3).Select(_ => new object()).ToArray();
            for (var i = 0; i < 3; i++)
            {
                var value = Activator.CreateInstance(cell)!; valueField.SetValue(value, 10 + i);
                referenceField.SetValue(value, identities[i]); array.SetValue(value, i);
            }
            for (var i = 0; i < 3; i++)
            {
                Assert.That(method.Invoke(null, [array, i, 7]), Is.EqualTo(17 + i));
                Assert.That(valueField.GetValue(array.GetValue(i)), Is.EqualTo(17 + i));
                GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
                Assert.That(referenceField.GetValue(array.GetValue(i)), Is.SameAs(identities[i]));
            }
            Assert.That(method.Invoke(null, [array, -1, 7]), Is.EqualTo(-101));
            Assert.That(method.Invoke(null, [array, 3, 7]), Is.EqualTo(-101));
            Assert.That(method.Invoke(null, [Array.CreateInstance(cell, 0), 0, 7]), Is.EqualTo(-101));
            Assert.That(method.Invoke(null, [null, 0, 7]), Is.EqualTo(-102));
        }
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64) return;
        // NativeProgram adapts SysV argument registers to this Win64 body.
        using var cpu = new X86PointerMemoryTests.NativeProgram(fixture.Native);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        var storage = Marshal.AllocHGlobal(32 + 3 * 40);
        try
        {
            for (var offset = 0; offset < 32 + 3 * 40; offset += 4) Marshal.WriteInt32(storage, offset, 0);
            Marshal.WriteInt64(storage, 24, 3);
            for (var i = 0; i < 3; i++) Marshal.WriteInt32(storage, 32 + i * 40, 10 + i);
            for (var i = 0; i < 3; i++)
            {
                Assert.That(native(storage, i, 7), Is.EqualTo(17 + i));
                Assert.That(Marshal.ReadInt32(storage, 32 + i * 40), Is.EqualTo(17 + i));
            }
            Assert.That(native(storage, -1, 7), Is.EqualTo(-101));
            Assert.That(native(storage, 3, 7), Is.EqualTo(-101));
            Assert.That(native(IntPtr.Zero, 0, 7), Is.EqualTo(-102));
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("missing guard")]
    [TestCase("wrong stride")]
    [TestCase("changed index")]
    [TestCase("real load")]
    [TestCase("future definition")]
    public void UnprovenAddressesKeepTheirOriginalOperand(string reason)
    {
        var fixture = Fixture(); var graph = fixture.Context.ControlFlowGraph!;
        var call = graph.Instructions.Single(instruction => instruction.IsCall);
        var operand = call.Operands[2];
        var block = graph.FindBlockByInstruction(call)!;
        if (reason == "missing guard")
            foreach (var instruction in graph.Instructions.Where(instruction => instruction.OpCode == OpCode.IntegerCompareFlag))
                instruction.SetOperand(4, new Immediate((int)IntegerFlag.Zero));
        if (reason == "wrong stride")
            graph.Instructions.First(instruction => instruction.OpCode == OpCode.Multiply).SetOperand(2, new Immediate(3));
        if (reason == "changed index")
        {
            ArrayRecovery.Run(fixture.Context);
            var index = (LocalVariable)((ArrayAccess)((AddressOf)call.Operands[2]).Target).Index;
            call.SetOperand(2, operand);
            block.Instructions.Insert(block.Instructions.IndexOf(call), new Instruction(-1, OpCode.Move, index, new Immediate(1)));
        }
        if (reason == "real load")
        {
            var definition = graph.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, operand));
            definition.OpCode = OpCode.Move;
            definition.SetOperands(operand, new MemoryOperand(fixture.Context.ParameterLocals[0], fixture.Context.ParameterLocals[1], 32, 40) { WidthBits = 64 });
        }
        if (reason == "future definition")
        {
            var address = graph.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, operand));
            var offset = (LocalVariable)address.Operands[2];
            var definition = graph.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, offset));
            var sourceBlock = graph.FindBlockByInstruction(definition)!;
            sourceBlock.Instructions.Remove(definition);
            block.Instructions.Insert(block.Instructions.IndexOf(call) + 1, definition);
        }
        ArrayRecovery.Run(fixture.Context);
        Assert.That(call.Operands[2], Is.SameAs(operand));
    }

    private static (AssemblyDefinition Assembly, MethodAnalysisContext Context, MethodDefinition Method, byte[] Native) Fixture()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var cell = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Cell",
            app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var layout = app.AllTypes.First(type => type.IsValueType && !type.IsEnumType && type.GenericParameters.Count == 0
            && TypeSizes.UnboxedSize(type, 8) == 40);
        typeof(TypeAnalysisContext).GetField(nameof(TypeAnalysisContext.Definition))!.SetValue(cell, layout.Definition);
        var assembly = new AssemblyDefinition("ArrayCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ArrayCalls.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var cellDefinition = new TypeDefinition("Tests", "Cell", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(cellDefinition); cell.PutExtraData("AsmResolverType", cellDefinition);
        for (var i = 0; i < 9; i++)
        {
            var reference = i == 8; var name = reference ? "Identity" : i == 0 ? "Value" : "Padding" + i;
            var field = new InjectedFieldAnalysisContext(name, reference ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemInt32Type,
                FieldAttributes.Public, cell, i * 4);
            cell.Fields.Add(field);
            var definition = new FieldDefinition(name, A.FieldAttributes.Public, reference ? module.CorLibTypeFactory.Object : module.CorLibTypeFactory.Int32);
            cellDefinition.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        Assert.That(TypeSizes.UnboxedSize(cell, 8), Is.EqualTo(40));
        var change = new InjectedMethodAnalysisContext(cell, "Change", app.SystemTypes.SystemInt32Type, MethodAttributes.Public, [app.SystemTypes.SystemInt32Type]);
        var changeDefinition = new MethodDefinition("Change", A.MethodAttributes.Public, MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32]));
        cellDefinition.Methods.Add(changeDefinition); change.PutExtraData("AsmResolverMethod", changeDefinition);
        changeDefinition.CilMethodBody = new CilMethodBody(); var il = changeDefinition.CilMethodBody.Instructions; var valueField = cellDefinition.Fields[0];
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldfld, valueField); il.Add(CilOpCodes.Ldarg_1);
        il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, valueField); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, valueField); il.Add(CilOpCodes.Ret);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var array = new SzArrayTypeAnalysisContext(cell);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [array, app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt32Type]);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [cellDefinition.ToTypeSignature().MakeSzArrayType(), module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
        calls.Methods.Add(method);
        var bytes = new List<byte>();
        void Emit(string hex) => bytes.AddRange(Convert.FromHexString(hex));
        Emit("4883ec284885c97400"); var nullJump = bytes.Count - 1;
        Emit("3b51187300"); var boundsJump = bytes.Count - 1;
        Emit("4863c24c8d48014e8d0c884a8d0cc94489c2e800000000"); var callOffset = bytes.Count - 4;
        Emit("4883c428c3"); var bounds = bytes.Count;
        Emit("b89bffffff4883c428c3"); var nil = bytes.Count;
        Emit("b89affffff4883c428c3"); var helper = bytes.Count;
        Emit("8b0101d08901c3");
        bytes[nullJump] = (byte)(nil - nullJump - 1); bytes[boundsJump] = (byte)(bounds - boundsJump - 1);
        var native = bytes.ToArray(); BitConverter.GetBytes(helper - callOffset - 4).CopyTo(native, callOffset);
        const ulong origin = 0x1000;
        app.MethodsByAddress[origin + (ulong)helper] = [change];
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(native[..helper])); decoder.IP = origin;
        var instructions = new List<Native.Instruction>(); while (decoder.IP < origin + (ulong)helper) instructions.Add(decoder.Decode());
        var set = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(set.ConvertMethodInstructions(context, instructions));
        context.ParameterOperands = set.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        return (assembly, context, method, native);
    }
}
