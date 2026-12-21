using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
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
using Cpp2IL.Core.Utils;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeBoxedStackStorageTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("Boolean", true)] [TestCase("Boolean", false)]
    [TestCase("Byte", true)] [TestCase("Byte", false)]
    [TestCase("SByte", true)] [TestCase("SByte", false)]
    [TestCase("Char", true)] [TestCase("Char", false)]
    [TestCase("Int16", true)] [TestCase("Int16", false)]
    [TestCase("UInt16", true)] [TestCase("UInt16", false)]
    [TestCase("Int32", true)] [TestCase("Int32", false)]
    [TestCase("UInt32", true)] [TestCase("UInt32", false)]
    [TestCase("Int64", true)] [TestCase("Int64", false)]
    [TestCase("UInt64", true)] [TestCase("UInt64", false)]
    [TestCase("Single", true)] [TestCase("Single", false)]
    [TestCase("Double", true)] [TestCase("Double", false)]
    public void BoxingReadsTheNativePayloadAtItsPhysicalAddress(string name, bool addressFirst)
    {
        var type = app.AssembliesByName["mscorlib"].GetTypeByFullName("System." + name)!;
        var width = NativeScalarValueLayout.Width(type)!.Value;
        var store = Store(width);
        const string address = "48 8d 54 24 08";
        var prefix = "48 83 ec 28 " + (addressFirst ? address + " " + store : store + " " + address);
        var program = Program(prefix, "48 83 c4 28 c3");
        var runs = Compile(program, type);
        var read = Hex(width switch { 1 => "0f b6 02 c3", 2 => "0f b7 02 c3", 4 => "8b 02 c3", _ => "48 8b 02 c3" });
        // The native observer implements the boxing helper's scalar read
        // contract. Allocation is tested separately by the recovered BOX.
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(Enumerable.Repeat((byte)0x90, 256 - program.Length)).Concat(read).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Payload>(cpu.Address);
        ulong[] patterns = [0, 1, 2, 0xff, 0x8000, 0xffffffff, 0x8000000000000000, ulong.MaxValue,
            0x123456789abcdef, 0x7fa00001, 0xffa00001, 0x7ff0000000000001, 0xfff0000000000001];
        foreach (var bits in patterns)
        {
            var expected = width == 8 ? bits : bits & ((1UL << (width * 8)) - 1);
            Assert.That(native(unchecked((long)bits)), Is.EqualTo(expected));
            foreach (var run in runs)
            {
                var value = run.Invoke(null, [unchecked((long)bits)])!;
                Assert.That(value.GetType().FullName, Is.EqualTo(type.FullName));
                Assert.That(Bits(value, name), Is.EqualTo(expected));
                Assert.That(ReferenceEquals(value, run.Invoke(null, [unchecked((long)bits)])), Is.False, "BOX allocates a distinct value");
            }
        }
    }

    [TestCase("unwritten")]
    [TestCase("partial")]
    [TestCase("late write")]
    public void BoxingCannotUseManagedZeroInitializationForNativeBytes(string kind)
    {
        var type = app.SystemTypes.SystemInt64Type;
        var prefix = "48 83 ec 28 48 8d 54 24 08 " + (kind == "partial" ? Store(4) : "");
        var tail = (kind == "late write" ? Store(8) + " " : "") + "48 83 c4 28 c3";
        Assert.That(() => Compile(Program(prefix, tail), type), Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized"));
    }

    private Reflection.MethodInfo[] Compile(byte[] bytes, TypeAnalysisContext boxedType)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type]);
        context.RawBytes = new BinarySlice(bytes);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var isil = new X86InstructionSet().ConvertMethodInstructions(context, native);
        var call = isil.Single(instruction => instruction.OpCode == OpCode.Call);
        // Bind the observer's declared boxing contract. Real input discovery
        // independently obtains this class from its TypeInfo metadata slot.
        call.SetOperand(0, new StringLiteral("il2cpp_value_box")); call.SetOperand(2, boxedType);
        context.ControlFlowGraph = new ISILControlFlowGraph(isil);
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); KeyFunctionRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context);
        IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context); SsaForm.Remove(context);
        CopyCoalescer.Run(context); Simplifier.Simplify(context);
        var assembly = new AssemblyDefinition("StackBox" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("StackBox.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [module.CorLibTypeFactory.Int64])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var box = context.ControlFlowGraph.Instructions.Single(instruction => instruction.OpCode == OpCode.Box);
        Assert.That(box.Operands[2], Is.TypeOf<AddressOf>());
        Assert.That(((AddressOf)box.Operands[2]).Target, Is.TypeOf<MemoryOperand>());
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var source = NativeScalarStackStorageTests.Recompile(image);
        return new[] { image, source }.Select(binary => Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!).ToArray();
    }

    private static ulong Bits(object value, string type) => type switch
    {
        "Boolean" => Unsafe.As<bool, byte>(ref Unsafe.Unbox<bool>(value)),
        "Byte" => Unsafe.Unbox<byte>(value), "SByte" => unchecked((byte)Unsafe.Unbox<sbyte>(value)),
        "Char" => Unsafe.Unbox<char>(value), "Int16" => unchecked((ushort)Unsafe.Unbox<short>(value)),
        "UInt16" => Unsafe.Unbox<ushort>(value), "Int32" => unchecked((uint)Unsafe.Unbox<int>(value)),
        "UInt32" => Unsafe.Unbox<uint>(value), "Int64" => unchecked((ulong)Unsafe.Unbox<long>(value)),
        "UInt64" => Unsafe.Unbox<ulong>(value), "Single" => Unsafe.As<float, uint>(ref Unsafe.Unbox<float>(value)),
        _ => Unsafe.As<double, ulong>(ref Unsafe.Unbox<double>(value)),
    };

    private static string Store(int width) => width switch
    { 1 => "88 4c 24 08", 2 => "66 89 4c 24 08", 4 => "89 4c 24 08", _ => "48 89 4c 24 08" };
    private static byte[] Program(string prefix, string tail)
    {
        var head = Hex(prefix);
        return head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - head.Length - 5)).Concat(Hex(tail)).ToArray();
    }
    private static byte[] Hex(string text) => Convert.FromHexString(text.Replace(" ", ""));
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Payload(long value);
}
