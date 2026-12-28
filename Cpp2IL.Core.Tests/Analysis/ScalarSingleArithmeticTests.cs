using System;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class ScalarSingleArithmeticTests
{
    [TestCase("f30f58c1", false)]
    [TestCase("f30f5cc1", false)]
    [TestCase("f30f59c1", false)]
    [TestCase("f30f5ec1", false)]
    [TestCase("f30f58c1", true)]
    [TestCase("f30f5cc1", true)]
    [TestCase("f30f59c1", true)]
    [TestCase("f30f5ec1", true)]
    [TestCase("c5fa58c1", false)]
    [TestCase("c5fa5cc1", false)]
    [TestCase("c5fa59c1", false)]
    [TestCase("c5fa5ec1", false)]
    [TestCase("f30f58c1", false, true)]
    [TestCase("f30f5cc1", false, true)]
    [TestCase("f30f59c1", false, true)]
    [TestCase("f30f5ec1", false, true)]
    public void PackedLoadsUseSingleArithmeticAndKeepIndependentUpperLaneCopies(string operation, bool useUpperCopy, bool useResultUpper = false)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64 execution.");
        if (operation.StartsWith("c5") && !System.Runtime.Intrinsics.X86.Avx.IsSupported)
            Assert.Ignore("Requires AVX execution.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemDoubleType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            MethodAttributes.Public | MethodAttributes.Static, [pointer, pointer]);
        var program = Convert.FromHexString("f20f1001f20f100a" + (useUpperCopy ? "0f28d0" : "") + operation
            + (useResultUpper ? "0f28d00fc6c055f30f58c2" : useUpperCopy ? "0fc6d255f30f58c2" : "") + "c3");
        NativeReturnBufferMethodTests.Lift(context, program);
        Assert.That(context.ControlFlowGraph!.Instructions.Count(instruction => instruction.OpCode == OpCode.FloatArithmetic),
            Is.EqualTo(useUpperCopy || useResultUpper ? 2 : 1));
        var assembly = new AssemblyDefinition("SingleArithmetic" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("SingleArithmetic.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var definition = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Single, [pointer.ToTypeSignature(), pointer.ToTypeSignature()]));
        owner.Methods.Add(definition);
        IlGenerator.GenerateIl(context, definition);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var copies = new[] { image, NativeScalarStackStorageTests.Recompile(image) };
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
        uint[] patterns = [0, 0x80000000, 1, 0x3f800000, 0xbf800000, 0x3f800001, 0x7f7fffff,
            0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345];
        uint* first = stackalloc uint[4];
        uint* second = stackalloc uint[4];
        foreach (var copy in copies)
        {
            var run = (Compute)Assembly.Load(copy).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Compute));
            foreach (var left in patterns)
            foreach (var right in patterns)
            foreach (var upper in new uint[] { 0, 0x80000000, 0x3f800001, 0x7f812345, 0xfff01234 })
            {
                first[0] = left; first[1] = upper; first[2] = 0x12345678; first[3] = 0x87654321;
                second[0] = right; second[1] = ~upper; second[2] = 0x5a5a5a5a; second[3] = 0xa5a5a5a5;
                var expected = BitConverter.SingleToInt32Bits(native((double*)first, (double*)second));
                var actual = BitConverter.SingleToInt32Bits(run((double*)first, (double*)second));
                Assert.That(actual, Is.EqualTo(expected), $"{operation}/{useUpperCopy}/{left:X8}/{right:X8}/{upper:X8}");
                Assert.That(new ReadOnlySpan<uint>(first, 4).ToArray(), Is.EqualTo(new uint[] { left, upper, 0x12345678, 0x87654321 }));
                Assert.That(new ReadOnlySpan<uint>(second, 4).ToArray(), Is.EqualTo(new uint[] { right, ~upper, 0x5a5a5a5a, 0xa5a5a5a5 }));
            }
        }
    }

    [TestCase("f30f58c10fc6c0aac3")]
    [TestCase("f30f59c10f1101c3")]
    [TestCase("c5fa58c10fc6c055c3")]
    [TestCase("f30f58c14585c074040fc6c055c3")]
    [TestCase("f30f58c1e8000000000fc6c055c3")]
    public void ObservedUpperResultLanesKeepAnExplicitDiagnostic(string suffix)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemDoubleType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemSingleType,
            MethodAttributes.Public | MethodAttributes.Static, [pointer, pointer]);
        NativeReturnBufferMethodTests.Lift(context, Convert.FromHexString("f20f1001f20f100a" + suffix));
        Assert.That(context.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.NotImplemented
            && instruction.Operands.OfType<StringLiteral>().Any(message => message.Value.Contains("upper SIMD"))), Is.True);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate float Compute(double* first, double* second);
}
