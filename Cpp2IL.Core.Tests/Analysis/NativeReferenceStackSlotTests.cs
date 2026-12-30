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
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReferenceStackSlotTests
{
    [TestCase("object")]
    [TestCase("string")]
    [TestCase("two addresses")]
    [TestCase("read initializer")]
    public void AddressedZeroStoragePreservesReferenceIdentityInNativeCilAndUnchangedCSharp(string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution");
        var fixture = new Fixture(kind);
        Assert.That(fixture.Storage.Type!.IsValueType, Is.False, string.Join(Environment.NewLine, fixture.Context.ControlFlowGraph!.Instructions));
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(fixture.Context.AnalysisWarnings, Is.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Method.DeclaringModule!.Assembly!);
        using var cpu = new X86PointerMemoryTests.NativeProgram(fixture.Program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeEcho>(cpu.Address);
        foreach (var value in new[] { IntPtr.Zero, (IntPtr)1, (IntPtr)0x12345678, (IntPtr)(-1) })
            Assert.That(native(value, 0, 0), Is.EqualTo(kind == "read initializer" ? IntPtr.Zero : value));
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var run = Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var value in kind == "string" ? new object?[] { null, "value", new string('x', 3) } : new object?[] { null, new object(), "value", new EqualValue(7), new EqualValue(7) })
                Assert.That(ReferenceEquals(run.Invoke(null, [value, 0L, 0L]), kind == "read initializer" ? null : value), Is.True);
        }
    }

    [TestCase("partial initializer")]
    [TestCase("partial store")]
    [TestCase("overlapping access")]
    [TestCase("integer store")]
    [TestCase("address copy")]
    [TestCase("offset address")]
    [TestCase("integer read")]
    [TestCase("direct overwrite")]
    public void ScalarAndEscapingStorageCannotAcquireAReferenceType(string kind)
    {
        var fixture = new Fixture(kind);
        Assert.That(fixture.Storage.Type?.IsValueType, Is.Not.EqualTo(false), string.Join(Environment.NewLine, fixture.Context.ControlFlowGraph!.Instructions));
    }

    private sealed class Fixture
    {
        internal readonly MethodAnalysisContext Context;
        internal readonly MethodDefinition Method;
        internal readonly LocalVariable Storage;
        internal readonly byte[] Program;

        internal Fixture(string kind)
        {
            var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var input = kind == "string" ? app.SystemTypes.SystemStringType : app.SystemTypes.SystemObjectType;
            Context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", input,
                MethodAttributes.Public | MethodAttributes.Static, [input, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
            // A real native no-op call invalidates the lifter's temporary
            // address substitutions while callee-saved captures keep their values.
            var init = kind == "partial initializer" ? "897c2418" : "48897c2418";
            var overlap = kind == "overlapping access" ? "c744241c00000000" : "";
            var alias = kind == "two addresses" ? "488d7c2418" : kind == "address copy" ? "4889f7" : kind == "offset address" ? "4883c608" : "";
            var extra = kind == "integer store" ? "48c70601000000" : kind == "integer read" ? "448b4c2418" : "";
            var store = kind == "partial store" ? "891e" : "48891e";
            var load = kind is "two addresses" or "address copy" ? "488b07" : "488b06";
            var prefix = Convert.FromHexString("5356574883ec204889cb31ff" + init + overlap + "488d742418" + alias);
            var suffix = Convert.FromHexString(extra + (kind == "read initializer" ? load + store : store + (kind == "direct overwrite" ? init : "") + load) + "4883c4205f5e5bc3");
            Program = prefix.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(suffix.Length)).Concat(suffix).Append((byte)0xc3).ToArray();
            var barrier = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Barrier", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, []);
            var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(Program)); var body = new List<Native.Instruction>();
            while (decoder.IP < (ulong)Program.Length) body.Add(decoder.Decode());
            var instructionSet = new X86InstructionSet(); Context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(Context, body));
            foreach (var call in Context.ControlFlowGraph.Instructions.Where(instruction => instruction.IsCall))
            {
                call.OpCode = OpCode.CallVoid; call.SetOperands(barrier); call.NativeArgumentRegisters = null;
            }
            Context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(Context); StackAnalyzer.Analyze(Context);
            // Model the late recovery boundary: the native stack initializer
            // has acquired an integer type before the reference-producing
            // store becomes known. Keep widths from the real lifted program.
            Storage = new LocalVariable("storage", new Register(null, "stack_-20", 1), app.SystemTypes.SystemInt32Type);
            var source = new LocalVariable("source", new Register(null, "rcx"), input) { ParameterIndex = 0 };
            var address = new LocalVariable("address", new Register(null, "rsi", 1), new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
            var other = new LocalVariable("other", new Register(null, "rdi", 1), new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
            var result = new LocalVariable("result", new Register(null, "rax", 1), input);
            var instructions = new List<Instruction>
            {
                new(0, OpCode.Move, Storage, new Immediate(0)),
                new(1, OpCode.Move, address, new AddressOf(Storage)),
            };
            if (kind == "two addresses") instructions.Add(new Instruction(2, OpCode.Move, other, new AddressOf(Storage)));
            if (kind == "address copy") instructions.Add(new Instruction(2, OpCode.Move, other, address));
            if (kind == "offset address") instructions.Add(new Instruction(2, OpCode.Add, address, address, new Immediate(8)));
            instructions.Add(new Instruction(3, OpCode.CallVoid, barrier));
            if (kind == "integer store") instructions.Add(new Instruction(4, OpCode.Move, new MemoryOperand(address) { WidthBits = 64 }, new Immediate(1)));
            if (kind == "integer read") instructions.Add(new Instruction(4, OpCode.Move,
                new LocalVariable("integer", new Register(null, "r9", 1), app.SystemTypes.SystemInt32Type), new MemoryOperand(address) { WidthBits = 32 }));
            var write = new Instruction(6, OpCode.Move, new MemoryOperand(address) { WidthBits = kind == "partial store" ? 32 : 64 }, source);
            var read = new Instruction(7, OpCode.Move, result, new MemoryOperand(kind is "two addresses" or "address copy" ? other : address) { WidthBits = 64 });
            if (kind == "read initializer") { instructions.Add(read); instructions.Add(write); }
            else { instructions.Add(write); instructions.Add(read); }
            if (kind == "direct overwrite") instructions.Insert(instructions.IndexOf(read), new Instruction(7, OpCode.Move,
                new LocalVariable("overwritten", new Register(null, "stack_-20", 2), app.SystemTypes.SystemInt32Type), new Immediate(0)));
            instructions.Add(new Instruction(8, OpCode.Return, result));
            Context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
            Context.Locals = [Storage, source, address, other, result];
            LocalVariables.ResolveTypesAndFields(Context);
            var assembly = new AssemblyDefinition("ReferenceSlot" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("ReferenceSlot.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
            var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
            var barrierMethod = new MethodDefinition("Barrier", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            calls.Methods.Add(barrierMethod); barrier.PutExtraData("AsmResolverMethod", barrierMethod);
            barrierMethod.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody(); barrierMethod.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
            var signature = kind == "string" ? module.CorLibTypeFactory.String : module.CorLibTypeFactory.Object;
            Method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(signature, [signature, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64])); calls.Methods.Add(Method);
        }
    }

    private sealed class EqualValue(int value)
    {
        public int Value { get; } = value;
        public override bool Equals(object? obj) => obj is EqualValue other && Value == other.Value;
        public override int GetHashCode() => Value;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate IntPtr NativeEcho(IntPtr value, long unused, long unused2);
}
