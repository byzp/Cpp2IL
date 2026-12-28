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
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86TruncatedMultiplyTests
{
    private ApplicationAnalysisContext app = null!;
    private static readonly long[] Values = [0, 1, 2, -1, 127, 128, 255, 32767, 32768, 65535,
        int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef];

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(16, false, false)] [TestCase(16, false, true)]
    [TestCase(16, true, false)] [TestCase(16, true, true)]
    [TestCase(32, false, false)] [TestCase(32, false, true)]
    [TestCase(32, true, false)] [TestCase(32, true, true)]
    [TestCase(64, false, false)] [TestCase(64, false, true)]
    [TestCase(64, true, false)] [TestCase(64, true, true)]
    public void TruncatedProductsAndDefinedFlagsMatchNativeAndUnchangedSource(int width, bool three, bool carry)
    {
        RequireNative();
        var prefix = width == 16 ? "66" : width == 64 ? "48" : "";
        var bytes = Convert.FromHexString("4889c84839c0" + prefix + (three ? "6bc2ef" : "0fafc2")
            + (carry ? "410f9200" : "410f9000") + "c3");
        var (assembly, _) = Compile(bytes, false);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<Multiply>(cpu.Address);
        foreach (var image in Images(assembly))
        {
            var loaded = R.Assembly.Load(image);
            var run = (Multiply)loaded.GetType("Tests.Product")!.GetMethod("Run")!.CreateDelegate(typeof(Multiply));
            var expectedFlag = Marshal.AllocHGlobal(16);
            var actualFlag = Marshal.AllocHGlobal(16);
            try
            {
                foreach (var first in Values)
                foreach (var second in Values)
                {
                    Fill(expectedFlag);
                    Fill(actualFlag);
                    var expected = native(first, second, (byte*)expectedFlag);
                    Assert.That(run(first, second, (byte*)actualFlag), Is.EqualTo(expected), $"{width} {three} {carry} {first:X16} {second:X16}");
                    Assert.That(Marshal.ReadByte(actualFlag), Is.EqualTo(Marshal.ReadByte(expectedFlag)));
                    for (var offset = 1; offset < 16; offset++)
                    {
                        Assert.That(Marshal.ReadByte(expectedFlag, offset), Is.EqualTo(0xa5));
                        Assert.That(Marshal.ReadByte(actualFlag, offset), Is.EqualTo(0xa5));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(expectedFlag); Marshal.FreeHGlobal(actualFlag); }
        }
    }

    [TestCase(16)] [TestCase(32)] [TestCase(64)]
    public void ASourceMemoryOperandIsReadOnceForTheProductAndOverflow(int width)
    {
        RequireNative();
        var prefix = width == 16 ? "66" : width == 64 ? "48" : "";
        var bytes = Convert.FromHexString("4889c84839c0" + prefix + "0faf02410f9000c3");
        var (assembly, method) = Compile(bytes, true);
        var sourceRead = width == 16 ? AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldind_U2
            : width == 32 ? AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldind_U4 : AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldind_I8;
        // Reading the computed Boolean's local bytes is separate from the
        // single native operand read shared by the product and overflow flag.
        Assert.That(method.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode == sourceRead),
            Is.EqualTo(1), "one native operand read must supply both halves of the product");
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<MemoryMultiply>(cpu.Address);
        foreach (var image in Images(assembly))
        {
            var loaded = R.Assembly.Load(image);
            var run = (MemoryMultiply)loaded.GetType("Tests.Product")!.GetMethod("Run")!.CreateDelegate(typeof(MemoryMultiply));
            var source = Marshal.AllocHGlobal(8);
            var expectedFlag = Marshal.AllocHGlobal(16);
            var actualFlag = Marshal.AllocHGlobal(16);
            try
            {
                foreach (var first in Values)
                foreach (var second in Values)
                {
                    Marshal.WriteInt64(source, second);
                    Fill(expectedFlag);
                    Fill(actualFlag);
                    var expected = native(first, (long*)source, (byte*)expectedFlag);
                    Assert.That(run(first, (long*)source, (byte*)actualFlag), Is.EqualTo(expected));
                    Assert.That(Marshal.ReadByte(actualFlag), Is.EqualTo(Marshal.ReadByte(expectedFlag)));
                    Assert.That(Marshal.ReadInt64(source), Is.EqualTo(second));
                    for (var offset = 1; offset < 16; offset++)
                    {
                        Assert.That(Marshal.ReadByte(expectedFlag, offset), Is.EqualTo(0xa5));
                        Assert.That(Marshal.ReadByte(actualFlag, offset), Is.EqualTo(0xa5));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(source); Marshal.FreeHGlobal(expectedFlag); Marshal.FreeHGlobal(actualFlag); }
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void ACompleteNegativeAccumulatorKeepsEveryNativeBit(bool signed)
    {
        RequireNative();
        var bytes = Convert.FromHexString("48c7c0efffffff" + (signed ? "48f7ea" : "48f7e2") + "410f9200c3");
        var (assembly, _) = Compile(bytes, false);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<Multiply>(cpu.Address);
        foreach (var image in Images(assembly))
        {
            var loaded = R.Assembly.Load(image);
            var run = (Multiply)loaded.GetType("Tests.Product")!.GetMethod("Run")!.CreateDelegate(typeof(Multiply));
            var expectedFlag = Marshal.AllocHGlobal(16);
            var actualFlag = Marshal.AllocHGlobal(16);
            try
            {
                foreach (var second in Values)
                {
                    Fill(expectedFlag);
                    Fill(actualFlag);
                    var expected = native(0, second, (byte*)expectedFlag);
                    Assert.That(run(0, second, (byte*)actualFlag), Is.EqualTo(expected));
                    Assert.That(Marshal.ReadByte(actualFlag), Is.EqualTo(Marshal.ReadByte(expectedFlag)));
                    for (var offset = 1; offset < 16; offset++)
                    {
                        Assert.That(Marshal.ReadByte(expectedFlag, offset), Is.EqualTo(0xa5));
                        Assert.That(Marshal.ReadByte(actualFlag, offset), Is.EqualTo(0xa5));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(expectedFlag); Marshal.FreeHGlobal(actualFlag); }
        }
    }

    [TestCase("SF", "98")] [TestCase("ZF", "94")] [TestCase("PF", "9a")]
    public void UndefinedFlagsCannotBeReportedAsRecovered(string flag, string set)
    {
        var bytes = Convert.FromHexString("4889c80fafc2b8000000000f" + set + "c0c3");
        Assert.That(() => Compile(bytes, false), Throws.TypeOf<DecompilerException>().With.Message.Contains("Undefined truncated multiplication flag " + flag));
    }

    private (AssemblyDefinition Assembly, MethodDefinition Method) Compile(byte[] bytes, bool memory)
    {
        var assembly = new AssemblyDefinition("TruncatedMultiply" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("TruncatedMultiply.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Product", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var second = memory ? new PointerTypeAnalysisContext(app.SystemTypes.SystemInt64Type) : app.SystemTypes.SystemInt64Type;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static,
            [app.SystemTypes.SystemInt64Type, second, new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType)]);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.RawBytes = new BinarySlice(bytes);
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = [new Register(null, "rcx"), new Register(null, "rdx"), new Register(null, "r8")];
        context.ControlFlowGraph.RemoveUnreachableBlocks();
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context);
        LocalVariables.CreateAll(context);
        IntegerSliceRecovery.Run(context);
        FlagConditionRecovery.Run(context);
        DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context);
        IntegerStorageRecovery.Run(context);
        DeadCodeEliminator.Run(context);
        SsaForm.Remove(context);
        Simplifier.Simplify(context);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, context.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature()).ToArray()));
        owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return (assembly, method);
    }

    private static byte[][] Images(AssemblyDefinition assembly)
    {
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        return [binary, NativeScalarStackStorageTests.Recompile(binary)];
    }

    private static void Fill(IntPtr flags)
    {
        for (var offset = 0; offset < 16; offset++) Marshal.WriteByte(flags, offset, 0xa5);
    }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 Linux or Windows.");
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Multiply(long first, long second, byte* flags);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long MemoryMultiply(long first, long* second, byte* flags);
}
