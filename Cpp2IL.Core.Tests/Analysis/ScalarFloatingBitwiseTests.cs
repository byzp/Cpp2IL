using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarFloatingBitwiseTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, 0)]
    [TestCase(false, 1)]
    [TestCase(false, 2)]
    [TestCase(true, 0)]
    [TestCase(true, 1)]
    [TestCase(true, 2)]
    public void ScalarBitwiseResultsPreserveEveryNativeBitInIlAndUnmodifiedCSharp(bool wide, int operation)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 Linux or Windows CPU.");
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var program = Convert.FromHexString((wide ? "66" : "") + "0f" + (operation == 0 ? "54" : operation == 1 ? "56" : "57") + "c1c3");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", scalar,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar, scalar]);
        NativeReturnBufferMethodTests.Lift(context, program);
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.FloatBitwise), Is.EqualTo(1));
        var assembly = new AssemblyDefinition("ScalarBitwise" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ScalarBitwise.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var signature = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(signature, [signature, signature])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(Reflection.Assembly.Load).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        ulong[] bits = wide ? [0, 0x8000000000000000, 1, 0x8000000000000001, 0x3ff0000000000000, 0xbff0000000000000, 0x7fefffffffffffff,
                0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0xfff8123456789abc, 0x7ff0123456789abc, 0x7fffffffffffffff]
            : [0, 0x80000000, 1, 0x80000001, 0x3f800000, 0xbf800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc12345, 0xffc12345, 0x7f812345, 0x7fffffff];
        foreach (var first in bits) foreach (var second in bits)
        {
            object left = wide ? BitConverter.Int64BitsToDouble(unchecked((long)first)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)first));
            object right = wide ? BitConverter.Int64BitsToDouble(unchecked((long)second)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)second));
            var expected = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits(Marshal.GetDelegateForFunctionPointer<Double>(cpu.Address)((double)left, (double)right)))
                : unchecked((uint)BitConverter.SingleToInt32Bits(Marshal.GetDelegateForFunctionPointer<Single>(cpu.Address)((float)left, (float)right)));
            foreach (var image in images)
            {
                var result = image.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [left, right])!;
                var actual = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result)) : unchecked((uint)BitConverter.SingleToInt32Bits((float)result));
                Assert.That(actual, Is.EqualTo(expected), $"{wide}/{operation}/{first:X16}/{second:X16}/{image.GetName().Name}");
            }
        }
    }

    [Test]
    public void WidenedScalarMasksMatchNativeBitsInIlAndRecompiledSource()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native comparison.");
        // cvtss2sd xmm0,xmm0; andps xmm0,xmm1; ret. The mnemonic is *ps,
        // but both halves of the double's scalar lane participate in the mask.
        var bytes = Convert.FromHexString("f30f5ac00f54c1c3");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemDoubleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemSingleType, app.SystemTypes.SystemDoubleType]);
        NativeReturnBufferMethodTests.Lift(context, bytes);
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.FloatBitwise), Is.EqualTo(1));
        var assembly = new AssemblyDefinition("ConvertedMask" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ConvertedMask.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Double, [module.CorLibTypeFactory.Single, module.CorLibTypeFactory.Double])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<ConvertedMask>(cpu.Address);
        foreach (var image in new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) })
        {
            var run = Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var input in new[] { 0f, -0f, 0.25f, -1.75f, float.Epsilon, -float.Epsilon, float.MaxValue, float.PositiveInfinity, float.NegativeInfinity, float.NaN })
            foreach (var bits in new[] { 0UL, 0xffffffffffffffffUL, 0x7fffffffffffffffUL, 0x8000000000000000UL, 0x5555555555555555UL })
            {
                var mask = BitConverter.Int64BitsToDouble(unchecked((long)bits));
                var expected = BitConverter.DoubleToInt64Bits(native(input, mask));
                var actual = BitConverter.DoubleToInt64Bits((double)run.Invoke(null, [input, mask])!);
                Assert.That(actual, Is.EqualTo(expected), $"{input}/{bits:X16}");
            }
        }
    }

    [TestCase("f30f5ac00f54c10f1101c3")]
    [TestCase("f30f5ac00f54c10f28d80f1119c3")]
    [TestCase("f30f5ac00f54c1660f73d808c3")]
    public void ConvertedMasksCannotHideSurvivingUpperLanes(string program)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemDoubleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemSingleType, app.SystemTypes.SystemDoubleType]);
        var native = Decode(program);
        Assert.That(X86ScalarFloatResults.CanRepresent(native, 0, context, 64), Is.False);
        Assert.That(X86ScalarFloatingBitwise.Find(native, context), Is.Empty);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double ConvertedMask(float input, double mask);

    [TestCase("0f54c70f1101c3")]
    [TestCase("0f10010f54c1c3")]
    [TestCase("0f54c10f1101c3")]
    [TestCase("0f54c10f28d80f1119c3")]
    [TestCase("0f54c1f20f1101c3")]
    [TestCase("0f54c10fc6c101c3")]
    [TestCase("0f54c10f58c1c3")]
    [TestCase("0f54c10f14c10f1101c3")]
    [TestCase("0f5401c3")]
    [TestCase("0f540501000000c3")]
    [TestCase("0f54c10fae01c3")]
    [TestCase("0f54c10f57c00fae01c3")]
    [TestCase("0fae090f54c1c3")]
    [TestCase("0f54c10fae19c3")]
    [TestCase("e8000000000f54c1c3")]
    [TestCase("0f54c1")]
    [TestCase("0f54c1660f28d8f20f1119c3")]
    [TestCase("0f54c1f30f10c1f20f1101c3")]
    public void UnknownInputsAndHighLanesCannotBeReplacedWithAScalar(string program)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemSingleType, app.SystemTypes.SystemSingleType]);
        var native = Decode(program);
        Assert.That(X86ScalarFloatingBitwise.Find(native, context), Is.Empty);
        Assert.That(new X86InstructionSet().ConvertMethodInstructions(context, native).Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.True);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void MixedInputPrecisionsAndIncompatibleReturnsRequireRecovery(bool mixed)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static,
            [app.SystemTypes.SystemDoubleType, mixed ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType]);
        Assert.That(X86ScalarFloatingBitwise.Find(Decode("660f54c1c3"), context), Is.Empty);
    }

    [TestCase("0f54c1f30f1101c3", 1)]
    [TestCase("0f54c10f28d8f30f1119c3", 1)]
    [TestCase("0f54c10f57c00f1101c3", 1)]
    [TestCase("0f54c1c3e800000000c3", 1)]
    [TestCase("f30f10010f54c1c3", 1)]
    [TestCase("0f54c10f56c1c3", 2)]
    [TestCase("0f57d20f54c2c3", 1)]
    [TestCase("0f54c17400c3", 1)]
    public void ScalarCopiesLoadsAndIndependentReplacementKeepTheProvenUses(string program, int count)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemSingleType, app.SystemTypes.SystemSingleType]);
        Assert.That(X86ScalarFloatingBitwise.Find(Decode(program), context), Has.Count.EqualTo(count));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ReadonlyPackedMemoryKeepsItsFullAccessProofAndScalarBits(bool wide)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires the Linux x64 native bridge.");
        var pe = (LibCpp2IL.PE.PE)app.Binary;
        var getter = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!.Methods.Single(method => method.Name == "get_one");
        var address = X86Utils.Iterate(getter).Where(instruction => instruction.IsIPRelativeMemoryOperand)
            .Select(instruction => instruction.IPRelativeMemoryAddress & ~15UL)
            .First(candidate => pe.TryReadReadOnlyUnrelocatedBytes(candidate, 16, out _));
        Assert.That(pe.TryReadReadOnlyUnrelocatedBytes(address, 16, out var constant), Is.True);
        var instructionLength = wide ? 8 : 7;
        var dataOffset = 23; // The nine-byte SysV bridge puts the data at page+32.
        var code = Convert.FromHexString((wide ? "66" : "") + "0f5405")
            .Concat(BitConverter.GetBytes(dataOffset - instructionLength)).Concat(new byte[] { 0xc3 }).ToArray();
        var native = Decode(Convert.ToHexString(code), address - (ulong)dataOffset);
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", scalar,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar]);
        Assert.That(X86ScalarFloatingBitwise.Find(native, context), Has.Count.EqualTo(1));
        Assert.That(X86ScalarFloatingBitwise.Find(Decode(Convert.ToHexString(code), address + 4 - (ulong)dataOffset), context), Is.Empty,
            "unaligned packed reads cannot be replaced with a narrow constant");
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, native));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); LocalVariables.ResolveTypesAndFields(context); SsaForm.Remove(context);
        var assembly = new AssemblyDefinition("ReadonlyScalarBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReadonlyScalarBits.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var signature = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(signature, [signature])); owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(Reflection.Assembly.Load).ToArray();
        var program = code.Concat(new byte[dataOffset - code.Length]).Concat(constant).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        foreach (var image in images)
        {
            object value = wide ? BitConverter.Int64BitsToDouble(unchecked((long)0xfff0123456789abc)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)0xff812345));
            var expected = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits(Marshal.GetDelegateForFunctionPointer<DoubleUnary>(cpu.Address)((double)value)))
                : unchecked((uint)BitConverter.SingleToInt32Bits(Marshal.GetDelegateForFunctionPointer<SingleUnary>(cpu.Address)((float)value)));
            var result = image.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [value])!;
            Assert.That(wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result)) : unchecked((uint)BitConverter.SingleToInt32Bits((float)result)), Is.EqualTo(expected));
        }
    }

    private static Native.Instruction[] Decode(string program, ulong address = 0)
    {
        var bytes = Convert.FromHexString(program); var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        decoder.IP = address;
        var result = new System.Collections.Generic.List<Native.Instruction>();
        while (decoder.IP - address < (ulong)bytes.Length) result.Add(decoder.Decode());
        return result.ToArray();
    }

    [TestCase("untyped")]
    [TestCase("mixed")]
    [TestCase("integer")]
    [TestCase("operation")]
    [TestCase("legacy")]
    public void UnprovenIsilCannotGenerateFloatingBitwiseCSharp(string kind)
    {
        IOperand first = kind switch
        {
            "untyped" => new LocalVariable("unknown", new Register(null, "unknown")),
            "mixed" => new DoubleLiteral(1),
            "integer" => new Immediate(1),
            _ => new FloatLiteral(1),
        };
        var result = new LocalVariable("result", new Register(null, "result"), app.SystemTypes.SystemSingleType);
        var instruction = kind == "legacy" ? new Instruction(0, OpCode.And, result, first, new FloatLiteral(1))
            : new Instruction(0, OpCode.FloatBitwise, result, first, new FloatLiteral(1), new Immediate(kind == "operation" ? 3 : 0), new Immediate(32));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([instruction, new Instruction(1, OpCode.Return, result)]) };
        var assembly = new AssemblyDefinition("RejectedFloatingBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("RejectedFloatingBits.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Single)); owner.Methods.Add(method);
        Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>());
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float Single(float first, float second);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double Double(double first, double second);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float SingleUnary(float value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double DoubleUnary(double value);
}
