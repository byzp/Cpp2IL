using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarFloatingBitwiseControlFlowTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, "choice")]
    [TestCase(true, "choice")]
    [TestCase(false, "merge")]
    [TestCase(true, "merge")]
    [TestCase(false, "loop")]
    [TestCase(true, "loop")]
    public void BranchesMergesAndLoopsPreserveNativeFloatingBitsInRecompiledCSharp(bool wide, string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 Linux or Windows CPU.");
        var bitwise = Convert.FromHexString((wide ? "66" : "") + "0f54c1");
        var program = Convert.FromHexString("4585c0").ToList();
        if (kind == "choice")
        {
            program.AddRange(new byte[] { 0x74, (byte)(bitwise.Length + 1) });
            program.AddRange(bitwise); program.Add(0xc3);
            program.AddRange(Convert.FromHexString((wide ? "66" : "") + "0f56c1c3"));
        }
        else if (kind == "merge")
        {
            program.AddRange(Convert.FromHexString("7406" + (wide ? "f2" : "f3") + "0f10d0eb04" + (wide ? "f2" : "f3") + "0f10d1"));
            program.AddRange(Convert.FromHexString((wide ? "66" : "") + "0f54c2c3"));
        }
        else
        {
            program.AddRange(new byte[] { 0x7e, (byte)(bitwise.Length + 5) });
            program.AddRange(Convert.FromHexString((wide ? "66" : "") + "0f57c1"));
            program.AddRange(Convert.FromHexString("41ffc875")); program.Add(unchecked((byte)-(bitwise.Length + 5))); program.Add(0xc3);
        }
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", scalar,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar, scalar, app.SystemTypes.SystemInt32Type]);
        context.RawBytes = new BinarySlice(program.ToArray());
        NativeReturnBufferMethodTests.Lift(context, program.ToArray());
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.FloatBitwise), Is.EqualTo(kind == "choice" ? 2 : 1));
        var assembly = new AssemblyDefinition("BranchFloatingBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("BranchFloatingBits.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var signature = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(signature, [signature, signature, module.CorLibTypeFactory.Int32])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(Reflection.Assembly.Load).ToArray();
        // The integer is the first SysV GPR argument and the third Windows one.
        using var cpu = new X86PointerMemoryTests.NativeProgram((OperatingSystem.IsWindows() ? Array.Empty<byte>() : Convert.FromHexString("4989f8")).Concat(program).ToArray());
        ulong[] bits = wide ? [0, 0x8000000000000000, 1, 0x3ff0000000000000, 0xbff0000000000000,
                0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0x7ff0123456789abc, 0x7fffffffffffffff]
            : [0, 0x80000000, 1, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 0x7fffffff];
        foreach (var first in bits) foreach (var second in bits) foreach (var condition in new[] { -1, 0, 1, 2, 3 })
        {
            object left = wide ? BitConverter.Int64BitsToDouble(unchecked((long)first)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)first));
            object right = wide ? BitConverter.Int64BitsToDouble(unchecked((long)second)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)second));
            var expected = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits(Marshal.GetDelegateForFunctionPointer<Double>(cpu.Address)((double)left, (double)right, condition)))
                : unchecked((uint)BitConverter.SingleToInt32Bits(Marshal.GetDelegateForFunctionPointer<Single>(cpu.Address)((float)left, (float)right, condition)));
            foreach (var image in images)
            {
                var result = image.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [left, right, condition])!;
                var actual = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result)) : unchecked((uint)BitConverter.SingleToInt32Bits((float)result));
                Assert.That(actual, Is.EqualTo(expected), $"{wide}/{kind}/{first:X16}/{second:X16}/{condition}/{image.GetName().Name}");
            }
        }
    }

    [TestCase("4585c07404f30f10d10f54c2c3")]
    [TestCase("660f54c1f30f10c14585c075f3c3", true)]
    [TestCase("0f54c14585c074030f1101c3")]
    [TestCase("0f54c14585c074060f28d80f1119c3")]
    [TestCase("0f54c1e800000000c3")]
    [TestCase("e8000000000f54c1c3")]
    [TestCase("0f54c14585c074030fae01c3")]
    [TestCase("4585c074010f54c1c3")]
    [TestCase("0f54c1e9ffffff7f")]
    [TestCase("0f54c17400")]
    public void UnknownReachingDefinitionsAndObservedHighLanesKeepDiagnostics(string program, bool wide = false)
    {
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", scalar,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar, scalar, app.SystemTypes.SystemInt32Type]);
        Assert.That(X86ScalarFloatingBitwise.Find(Decode(program), context), Is.Empty);
    }

    [TestCase("0f54c14585c074030f54c1c3", 2)]
    [TestCase("0f54c10f57c0e800000000c3", 1)]
    [TestCase("e800000000f30f1001f30f100a0f54c1c3", 1)]
    [TestCase("4585c07406f30f10d1eb030f57d20f54c2c3", 1)]
    public void KnownDefinitionsAndReplacementBeforeCallsCanUseScalarBitwise(string program, int count)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemSingleType, app.SystemTypes.SystemSingleType]);
        Assert.That(X86ScalarFloatingBitwise.Find(Decode(program), context), Has.Count.EqualTo(count));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AProvenExceptionalExitPreservesFloatingBitsAndTheOriginalThrowEffects(bool wide)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var testApp = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(testApp);
        var scalar = wide ? testApp.SystemTypes.SystemDoubleType : testApp.SystemTypes.SystemSingleType;
        var context = new InjectedMethodAnalysisContext(testApp.SystemTypes.SystemObjectType, "Run", scalar,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar, scalar, testApp.SystemTypes.SystemInt32Type]);
        var bitwise = Convert.FromHexString((wide ? "66" : "") + "0f54c1");
        var program = Convert.FromHexString("4585c074").Concat(new[] { (byte)(bitwise.Length + 1) }).Concat(bitwise)
            .Concat(Convert.FromHexString("c3b92a000000e800000000cc")).ToArray();
        var native = Decode(Convert.ToHexString(program));
        var call = native.Single(instruction => instruction.Mnemonic == Native.Mnemonic.Call);
        var target = new InjectedMethodAnalysisContext(testApp.SystemTypes.SystemObjectType, "Raise", testApp.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [testApp.SystemTypes.SystemInt32Type]);
        testApp.MethodsByAddress[call.NearBranchTarget] = [target];
        // This supplies the established no-return contract at the lifter
        // boundary. Native execution below covers the ordinary return path;
        // the actual managed target must retain its effect and exception.
        testApp.NonReturningFunctionsByAddress[call.NearBranchTarget] = true;
        context.RawBytes = new BinarySlice(program);
        NativeReturnBufferMethodTests.Lift(context, program);
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.FloatBitwise), Is.EqualTo(1));
        var original = context.ControlFlowGraph.Instructions.Single(instruction => instruction.IsCall);
        Assert.That(original.IsNonReturning, Is.True); Assert.That(original.Operands[0], Is.SameAs(target));

        var assembly = new AssemblyDefinition("ExceptionalFloatingBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ExceptionalFloatingBits.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var effect = new FieldDefinition("Effect", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Int32); owner.Fields.Add(effect);
        var raise = new MethodDefinition("Raise", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32])); owner.Methods.Add(raise); target.PutExtraData("AsmResolverMethod", raise);
        raise.CilMethodBody = new CilMethodBody(); var il = raise.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Stsfld, effect); il.Add(CilOpCodes.Ldstr, "original effect");
        var constructor = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
        il.Add(CilOpCodes.Newobj, constructor); il.Add(CilOpCodes.Throw);
        var signature = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var run = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(signature, [signature, signature, module.CorLibTypeFactory.Int32])); owner.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(Reflection.Assembly.Load).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram((OperatingSystem.IsWindows() ? Array.Empty<byte>() : Convert.FromHexString("4989f8")).Concat(program).ToArray());
        ulong[] bits = wide ? [0, 0x8000000000000000, 1, 0x3ff0000000000000, 0xbff0000000000000,
                0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0x7ff0123456789abc, 0x7fffffffffffffff]
            : [0, 0x80000000, 1, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 0x7fffffff];
        foreach (var first in bits) foreach (var second in bits) foreach (var condition in new[] { -1, 1, 2 })
        {
            object left = wide ? BitConverter.Int64BitsToDouble(unchecked((long)first)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)first));
            object right = wide ? BitConverter.Int64BitsToDouble(unchecked((long)second)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)second));
            var expected = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits(Marshal.GetDelegateForFunctionPointer<Double>(cpu.Address)((double)left, (double)right, condition)))
                : unchecked((uint)BitConverter.SingleToInt32Bits(Marshal.GetDelegateForFunctionPointer<Single>(cpu.Address)((float)left, (float)right, condition)));
            foreach (var image in images)
            {
                var result = image.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [left, right, condition])!;
                var actual = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result)) : unchecked((uint)BitConverter.SingleToInt32Bits((float)result));
                Assert.That(actual, Is.EqualTo(expected));
            }
        }
        foreach (var image in images)
        {
            var type = image.GetType("Tests.Calls")!;
            object argument = wide ? 1.0 : (object)1.0f;
            var failure = Assert.Throws<Reflection.TargetInvocationException>(() => type.GetMethod("Run")!.Invoke(null, [argument, argument, 0]));
            Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("original effect"));
            Assert.That(type.GetField("Effect")!.GetValue(null), Is.EqualTo(42));
        }
    }

    [TestCase("4585c074040f54c1c3e800000000", true, 1)]
    [TestCase("4585c074040f54c1c3e800000000cc", true, 1)]
    [TestCase("4585c074040f54c1c3e800000000cc", false, 0)]
    [TestCase("4585c074040f54c1c3cc", true, 0)]
    [TestCase("0f54c14585c07401c3e800000000", true, 0)]
    [TestCase("4585c074040f54c1c3ffd0cc", true, 0)]
    public void OnlyAProvenDirectTerminalCallCutsAnExceptionalPath(string program, bool proven, int count)
    {
        var native = Decode(program);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemSingleType, app.SystemTypes.SystemSingleType]);
        var exits = proven ? native.Select((instruction, index) => index).Where(index => native[index].FlowControl is Native.FlowControl.Call or Native.FlowControl.IndirectCall
            || native[index].Mnemonic == Native.Mnemonic.Int3).ToHashSet() : [];
        Assert.That(X86ScalarFloatingBitwise.Find(native, context, exits), Has.Count.EqualTo(count));
    }

    private static Native.Instruction[] Decode(string program)
    {
        var bytes = Convert.FromHexString(program); var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        var result = new List<Native.Instruction>(); while (decoder.IP < (ulong)bytes.Length) result.Add(decoder.Decode()); return result.ToArray();
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float Single(float first, float second, int condition);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double Double(double first, double second, int condition);
}
