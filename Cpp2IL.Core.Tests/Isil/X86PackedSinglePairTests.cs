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
using Cpp2IL.Core.Tests.Analysis;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86PackedSinglePairTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(8, false)] [TestCase(16, false)] [TestCase(32, false)]
    [TestCase(8, true)] [TestCase(16, true)] [TestCase(32, true)] [TestCase(64, true)]
    public void IntegerStoresToFloatingReferencesPreserveBitsAndAdjacentStorage(int width, bool wide)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires Linux x64 native execution.");
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var bytes = Convert.FromHexString(width switch { 8 => "8811c3", 16 => "668911c3", 32 => "8911c3", _ => "488911c3" });
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [new ByRefTypeAnalysisContext(scalar), app.SystemTypes.SystemInt64Type]);
        Lift(context, bytes);
        var methods = NativeArrayHelperTests.Compile(context, allowUnsafe: true);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<StoreBits>(cpu.Address);
        var storage = Marshal.AllocHGlobal(16);
        try
        {
            foreach (var bits in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue, 0x7ff8123456789abcL, 0x1234567887654321L })
            {
                for (var offset = 0; offset < 16; offset++) Marshal.WriteByte(storage, offset, 0xa5);
                native(storage, bits);
                var expected = wide ? unchecked((ulong)Marshal.ReadInt64(storage)) : unchecked((uint)Marshal.ReadInt32(storage));
                foreach (var method in methods)
                {
                    object[] arguments = [wide ? BitConverter.Int64BitsToDouble(unchecked((long)0xa5a5a5a5a5a5a5a5UL))
                        : (object)BitConverter.Int32BitsToSingle(unchecked((int)0xa5a5a5a5)), bits];
                    method.Invoke(null, arguments);
                    var actual = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)arguments[0]))
                        : unchecked((uint)BitConverter.SingleToInt32Bits((float)arguments[0]));
                    Assert.That(actual, Is.EqualTo(expected));
                }
                for (var offset = width / 8; offset < 16; offset++) Assert.That(Marshal.ReadByte(storage, offset), Is.EqualTo(0xa5));
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void StoreBits(IntPtr storage, long bits);

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    [TestCase(false, false, true)]
    [TestCase(true, false, true)]
    [TestCase(false, false, false, true)]
    [TestCase(true, false, false, true)]
    [TestCase(false, true, false, true)]
    [TestCase(true, true, false, true)]
    [TestCase(false, false, false, false, true)]
    [TestCase(false, true, false, false, true)]
    [TestCase(false, false, false, true, true)]
    [TestCase(false, true, false, true, true)]
    public void PackedSinglesKeepBothOriginalBitPatternsThroughIlAndRecompiledSource(bool reverse, bool alias, bool firstZero = false, bool qwordCopy = false, bool conditional = false)
    {
        var unpack = conditional ? "4585c974050f14c1eb060f14c80f28c1" : reverse ? "0f14c8" : "0f14c1";
        var output = qwordCopy ? (reverse ? "66480f7ec8" : "66480f7ec0") + "488901" : reverse ? "f20f1109" : "f20f1101";
        var program = Convert.FromHexString((firstZero ? "0f57c0" : "f30f1002") + "f3410f1008" + unpack + output + "c3");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static,
            [new ByRefTypeAnalysisContext(app.SystemTypes.SystemDoubleType), new ByRefTypeAnalysisContext(app.SystemTypes.SystemSingleType), new ByRefTypeAnalysisContext(app.SystemTypes.SystemSingleType), ..conditional ? new[] { app.SystemTypes.SystemInt64Type } : Array.Empty<TypeAnalysisContext>()]);
        Lift(context, program);
        Assert.That(context.ControlFlowGraph!.Instructions.Where(instruction => instruction.OpCode == OpCode.NotImplemented), Is.Empty);
        var methods = NativeArrayHelperTests.Compile(context, allowUnsafe: true);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires Linux x64 native execution.");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program, fourIntegerArguments: conditional);
        var native = conditional ? null : Marshal.GetDelegateForFunctionPointer<Pack>(cpu.Address);
        var conditionalNative = conditional ? Marshal.GetDelegateForFunctionPointer<PackConditional>(cpu.Address) : null;
        var storage = Marshal.AllocHGlobal(16);
        try
        {
            uint[] values = [0, 1, 0x80000000, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc12345, 0xffc12345,
                0x7f812345, 0xff812345, 0x12345678, uint.MaxValue];
            foreach (var first in values)
            foreach (var second in values)
            {
                var offset = alias ? 0 : 8;
                Marshal.WriteInt32(storage, offset, unchecked((int)first));
                Marshal.WriteInt32(storage, offset + 4, unchecked((int)second));
                if (conditional) conditionalNative!(storage, storage + offset, storage + offset + 4, first);
                else native!(storage, storage + offset, storage + offset + 4);
                var low = firstZero ? 0 : first;
                var reversed = conditional ? first == 0 : reverse;
                var expected = reversed ? second | (ulong)low << 32 : low | (ulong)second << 32;
                Assert.That(unchecked((ulong)Marshal.ReadInt64(storage)), Is.EqualTo(expected));
                foreach (var method in methods)
                {
                    if (alias)
                    {
                        var pair = new Pair { First = BitConverter.Int32BitsToSingle(unchecked((int)first)), Second = BitConverter.Int32BitsToSingle(unchecked((int)second)) };
                        if (conditional) ((PackConditionalRefs)method.CreateDelegate(typeof(PackConditionalRefs)))(ref pair.Word, ref pair.First, ref pair.Second, first);
                        else ((PackRefs)method.CreateDelegate(typeof(PackRefs)))(ref pair.Word, ref pair.First, ref pair.Second);
                        Assert.That(unchecked((ulong)BitConverter.DoubleToInt64Bits(pair.Word)), Is.EqualTo(expected));
                    }
                    else
                    {
                        object[] arguments = [0d, BitConverter.Int32BitsToSingle(unchecked((int)first)), BitConverter.Int32BitsToSingle(unchecked((int)second)), ..conditional ? new object[] { (long)first } : Array.Empty<object>()];
                        method.Invoke(null, arguments);
                        Assert.That(unchecked((ulong)BitConverter.DoubleToInt64Bits((double)arguments[0])), Is.EqualTo(expected));
                        Assert.That(unchecked((uint)BitConverter.SingleToInt32Bits((float)arguments[1])), Is.EqualTo(first));
                        Assert.That(unchecked((uint)BitConverter.SingleToInt32Bits((float)arguments[2])), Is.EqualTo(second));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("eb050f14c166480f7ec0488901c3")]
    [TestCase("75030f14c166480f7ec0488901c3")]
    [TestCase("0f14c10f1101c3")]
    [TestCase("0f14c1f20f11010f1101c3")]
    [TestCase("0f14c1f30f1101c3")]
    [TestCase("0f14c1f20f58c1c3")]
    [TestCase("0f14c1f30f58c1c3")]
    [TestCase("0f14c10f28c8c3")]
    [TestCase("0f14c17406f20f1101eb030f1101c3")]
    [TestCase("0f14c1e800000000c3")]
    [TestCase("0f14c1ffd0c3")]
    [TestCase("0f14c10fae01c3")]
    [TestCase("0f14c1480fae21c3")]
    [TestCase("0f1401f20f1101c3")]
    [TestCase("0f14c164f20f1101c3")]
    [TestCase("0f14c1f20f1101")]
    [TestCase("0f14c1c3", true)]
    public void UnprovenConsumersCannotReplaceTheWholeVectorWithItsLowWord(string program, bool singleReturn = false)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            singleReturn ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, []);
        var native = Decode(Convert.FromHexString(program));
        Assert.That(X86PackedSinglePairs.Find(native, context), Is.Empty);
        Assert.That(new X86InstructionSet().ConvertMethodInstructions(context, native).Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.True);
    }

    [TestCase("0f14c1f20f11010f57c00f1101c3")]
    [TestCase("0f14c1f20f1101f30f10010f1101c3")]
    [TestCase("0f14c1f20f1109c3")]
    [TestCase("0f14c1f20f1101c3e800000000c3")]
    [TestCase("0f14c1f20f1101c3cc0f1101c3")]
    public void IndependentWritesAndOtherRegistersDoNotObserveTheDiscardedHighWord(string program)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        Assert.That(X86PackedSinglePairs.Find(Decode(Convert.FromHexString(program)), context), Is.EquivalentTo(new[] { 0 }));
    }

    [TestCase("complete")]
    [TestCase("uninitialized")]
    [TestCase("partial-output")]
    [TestCase("foreign-read")]
    public void OutputProofKeepsPrivateStackByteInitializationSeparateFromUnknownAliases(string kind)
    {
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", vector,
            MethodAttributes.Public | MethodAttributes.Static, [vector, vector]);
        var spill = kind == "uninitialized" ? "c744240c0000803f488b442408" : kind == "foreign-read" ? "418b01" : "48c74424080000803f8b442408";
        var program = Convert.FromHexString("4883ec28f30f1002f3410f10080f14c1f20f1101" + spill
            + (kind == "partial-output" ? "" : "894108") + "4889c84883c428c3");
        Lift(context, program);
        if (kind == "uninitialized")
        {
            Assert.That(() => NativeScalarStackStorage.VerifyInitialized(context),
                Throws.TypeOf<DecompilerException>().With.Message.Contains("uninitialized byte"));
            return;
        }
        NativeScalarStackStorage.VerifyInitialized(context);
        Assert.That(NativeReturnBufferInitialization.HasCompleteValueOutput(context), Is.EqualTo(kind == "complete"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ReturnBuffersKeepValueParameterOwnersAndStackBits(bool spill)
    {
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        var assembly = new AssemblyDefinition("PackedVector" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PackedVector.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(value); vector.PutExtraData("AsmResolverType", value);
        foreach (var field in fields)
        {
            var member = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", vector,
            MethodAttributes.Public | MethodAttributes.Static, [vector, vector]);
        var definition = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(value.ToTypeSignature(), [value.ToTypeSignature(), value.ToTypeSignature()]));
        owner.Methods.Add(definition); context.PutExtraData("AsmResolverMethod", definition);
        var program = Convert.FromHexString("4883ec28f30f1002f3410f1008f30f1052080f14c1f20f1101"
            + (spill ? "f30f115424088b442408894108" : "f30f115108") + "4889c84883c428c3");
        Lift(context, program);
        Assert.That(context.ParameterLocals.All(context.Locals.Contains), Is.True, "Field-only parameter owners must survive local cleanup.");
        IlGenerator.GenerateIl(context, definition);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(System.Reflection.Assembly.Load).ToArray();
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires Linux x64 native execution.");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<Pack>(cpu.Address); var memory = Marshal.AllocHGlobal(48);
        try
        {
            uint[] values = [0, 1, 0x80000000, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, uint.MaxValue];
            foreach (var first in values) foreach (var second in values)
            {
                uint[] a = [first, ~first, first]; uint[] b = [second, ~second, second];
                for (var index = 0; index < 3; index++) { Marshal.WriteInt32(memory, 16 + index * 4, unchecked((int)a[index])); Marshal.WriteInt32(memory, 32 + index * 4, unchecked((int)b[index])); }
                native(memory, memory + 16, memory + 32);
                foreach (var image in images)
                {
                    var type = image.GetType("Tests.Value")!;
                    object Make(uint[] bits)
                    {
                        var result = Activator.CreateInstance(type)!;
                        for (var index = 0; index < 3; index++) type.GetField(fields[index].Name)!.SetValue(result, BitConverter.Int32BitsToSingle(unchecked((int)bits[index])));
                        return result;
                    }
                    var result = image.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [Make(a), Make(b)])!;
                    for (var index = 0; index < 3; index++)
                        Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(fields[index].Name)!.GetValue(result)!), Is.EqualTo(Marshal.ReadInt32(memory, index * 4)));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    private void Lift(MethodAnalysisContext context, byte[] program)
    {
        context.RawBytes = new BinarySlice(program);
        var native = Decode(program);
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, native));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        FloatLiteralRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
    }

    private static List<Native.Instruction> Decode(byte[] program)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(program));
        var native = new List<Native.Instruction>();
        while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
        return native;
    }

    [StructLayout(LayoutKind.Explicit)]
    private struct Pair
    {
        [FieldOffset(0)] public double Word;
        [FieldOffset(0)] public float First;
        [FieldOffset(4)] public float Second;
    }

    private delegate void PackRefs(ref double destination, ref float first, ref float second);
    private delegate void PackConditionalRefs(ref double destination, ref float first, ref float second, long condition);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void PackConditional(IntPtr destination, IntPtr first, IntPtr second, long condition);

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate void Pack(IntPtr destination, IntPtr first, IntPtr second);
}
