using System;
using System.Collections.Generic;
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
using R = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativePackedScalarStackCopiesTests
{
    [TestCase("", true)]
    [TestCase("alias", true)]
    [TestCase("duplicate", true)]
    [TestCase("known call", true)]
    [TestCase("foreign source", false)]
    [TestCase("positive stack", false)]
    [TestCase("partial use", false)]
    [TestCase("escape", false)]
    [TestCase("pointer result", false)]
    [TestCase("wide stack read", false)]
    [TestCase("unknown call", false)]
    [TestCase("field gap", false)]
    [TestCase("reference field", false)]
    [TestCase("managed field order", false)]
    [TestCase("aligned source", false)]
    [TestCase("past end", false)]
    [TestCase("overflow", false)]
    [TestCase("indirect exit", false)]
    public void OnlyCompletePrivateFloatSnapshotsAreExpanded(string reason, bool expected)
    {
        var fixture = Fixture(reason);
        var receiver = new Register(null, "rcx"); var saved = new Register(null, "r12");
        var vector = new Register(null, "xmm0"); var result = new Register(null, "rax");
        var slot = new StackOffset(reason == "positive stack" ? 0 : -16) { WidthBits = 128 };
        var body = new List<Instruction>();
        if (reason == "alias") body.Add(new Instruction(0, OpCode.Move, saved, receiver));
        var load = new Instruction(1, OpCode.Move, vector, new MemoryOperand(reason == "foreign source" ? new Register(null, "rdx")
            : reason == "alias" ? saved : receiver) { WidthBits = 128, RequiredAlignment = reason == "aligned source" ? 16 : 0,
                Addend = reason == "past end" ? 52 : reason == "overflow" ? long.MaxValue - 3 : 0 });
        var store = new Instruction(2, OpCode.Move, slot, vector);
        body.Add(load); body.Add(store);
        if (reason == "duplicate") body.Add(new Instruction(3, OpCode.Move, slot, vector));
        if (reason == "partial use") body.Add(new Instruction(3, OpCode.IntegerExtract, result, vector, new Immediate(32), new Immediate(0), new Immediate(0)));
        if (reason == "escape") body.Add(new Instruction(3, OpCode.Move, new MemoryOperand(addend: 0x3000) { WidthBits = 64 }, new AddressOf(slot)));
        if (reason == "pointer result") body.Add(new Instruction(3, OpCode.Move, result, new AddressOf(slot)));
        if (reason == "wide stack read") body.Add(new Instruction(3, OpCode.Move, result, slot));
        if (reason == "unknown call") body.Add(new Instruction(3, OpCode.Call, new Immediate(0x1234), result));
        if (reason == "indirect exit") body.Add(new Instruction(3, OpCode.IndirectJump, new Register(null, "target")));
        if (reason == "known call")
        {
            var hash = fixture.Context.AppContext.SystemTypes.SystemSingleType.Methods.Single(method => method.Name == "GetHashCode" && method.Parameters.Count == 0);
            var app = fixture.Context.AppContext; app.MethodsByAddress[0x3000] = [hash];
            body.Add(new Instruction(3, OpCode.Move, receiver, new AddressOf(new StackOffset(-16) { WidthBits = 32, IsFloatingPoint = true })));
            body.Add(new Instruction(4, OpCode.Call, new Immediate(0x3000), result, receiver, new Immediate(0), vector));
        }
        body.Add(new Instruction(5, OpCode.Return, reason == "pointer result" ? result : new Immediate(0)));
        fixture.Context.ControlFlowGraph = new ISILControlFlowGraph(body); fixture.Context.ParameterOperands = [receiver];
        Assert.That(NativePackedScalarStackCopies.Run(fixture.Context), Is.EqualTo(expected));
        if (expected)
        {
            var instructions = fixture.Context.ControlFlowGraph.Instructions.ToArray();
            Assert.That(instructions.Count(instruction => instruction is { OpCode: OpCode.Move, Operands: [Register, MemoryOperand { WidthBits: 32, IsFloatingPoint: true }] }), Is.EqualTo(4));
            Assert.That(instructions.Count(instruction => instruction is { OpCode: OpCode.Move, Operands: [StackOffset { WidthBits: 32, IsFloatingPoint: true }, Register] }), Is.EqualTo(reason == "duplicate" ? 8 : 4));
        }
        else
        {
            Assert.That(((MemoryOperand)load.Operands[1]).WidthBits, Is.EqualTo(128));
            Assert.That(((StackOffset)store.Operands[0]).WidthBits, Is.EqualTo(128));
        }
    }

    [TestCase(0)]
    [TestCase(16)]
    [TestCase(32)]
    [TestCase(48)]
    public void EveryNativeLaneKeepsItsBitsThroughIlAndUnchangedSource(int sourceOffset)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        foreach (var lane in Enumerable.Range(0, 4))
        {
            var fixture = Fixture("");
            var bytes = Convert.FromHexString("4883ec280f1041100f11442410f30f10442410660f7ec04883c428c3");
            bytes[7] = (byte)sourceOffset; bytes[18] = (byte)(0x10 + lane * 4);
            var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
            var native = new List<Native.Instruction>();
            while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
            var context = fixture.Context;
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            context.ParameterOperands = context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
            StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
            MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context);
            SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
            IlGenerator.GenerateIl(context, fixture.Method);
            Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
            using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
            var read = Marshal.GetDelegateForFunctionPointer<ReadBits>(cpu.Address);
            var storage = Marshal.AllocHGlobal(64);
            try
            {
                foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var type = R.Assembly.Load(binary).GetType("Tests.Values")!;
                    foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x7f800000, 0x7fc01234, unchecked((int)0xffc54321) })
                    {
                        var instance = Activator.CreateInstance(type)!;
                        for (var field = 0; field < 16; field++)
                        {
                            var value = unchecked(bits + field * 0x1020304);
                            Marshal.WriteInt32(storage, field * 4, value);
                            type.GetField("F" + field)!.SetValue(instance, BitConverter.Int32BitsToSingle(value));
                        }
                        Assert.That(type.GetMethod("Run")!.Invoke(instance, null), Is.EqualTo(read(storage)));
                        for (var field = 0; field < 16; field++)
                            Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField("F" + field)!.GetValue(instance)!), Is.EqualTo(Marshal.ReadInt32(storage, field * 4)));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(storage); }
        }
    }

    private static (InjectedMethodAnalysisContext Context, AssemblyDefinition Assembly, MethodDefinition Method) Fixture(string reason)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        // Retain a real native size and field layout. An injected type has no
        // native instance size and must remain outside this proof.
        var model = app.AllTypes.Single(type => type.FullName == "UnityEngine.Matrix4x4");
        if (reason is "reference field" or "field gap")
            model.Fields[1] = new InjectedFieldAnalysisContext("Changed", reason == "reference field" ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemSingleType,
                R.FieldAttributes.Public, model, reason == "field gap" ? 8 : 4);
        var assembly = new AssemblyDefinition("FloatSnapshots" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FloatSnapshots.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Values", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(type); model.PutExtraData("AsmResolverType", type);
        var fields = model.Fields.Where(field => !field.IsStatic && (field.Attributes & R.FieldAttributes.Literal) == 0).ToArray();
        foreach (var index in Enumerable.Range(0, fields.Length))
        {
            var field = fields[index];
            var definition = new FieldDefinition("F" + index, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            type.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        if (reason == "managed field order") { var field = type.Fields[0]; type.Fields.Remove(field); type.Fields.Add(field); }
        var context = new InjectedMethodAnalysisContext(model, "Run", app.SystemTypes.SystemInt32Type, R.MethodAttributes.Public, []);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public, MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32)); type.Methods.Add(method);
        if (reason is not ("reference field" or "field gap" or "managed field order"))
            NativeStackValueArguments.RequireStorageLayout(model, emitted: true, allowReferences: false);
        return (context, assembly, method);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int ReadBits(IntPtr receiver);
}
