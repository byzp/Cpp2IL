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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeZeroVectorStackWritesTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("", false)]
    [TestCase("89 4c 24 2c", false)]
    [TestCase("88 54 24 20", false)]
    [TestCase("", true)]
    [TestCase("89 4c 24 2c", true)]
    [TestCase("88 54 24 20", true)]
    public void BothOutgoingDoubleWordsAndLaterPartialWritesMatchNativeBits(string overwrite, bool branchToStore)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var prefix = "48 83 ec 38 0f 57 c0 " + (branchToStore ? "48 85 c9 74 03 0f 57 c0 " : "")
            + "0f 11 44 24 20 " + overwrite;
        var bytes = Program(prefix);
        var runs = Compile(bytes);
        // The observer reads BOTH outgoing words and returns their bits XOR
        // the third integer argument. The managed observer does the same.
        var helper = Hex("48 8b 44 24 28 48 33 44 24 30 4c 31 c0 c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes.Concat(Enumerable.Repeat((byte)0x90, 256 - bytes.Length)).Concat(helper).ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<Observe>(cpu.Address);
        long[] values = [0, 1, -1, int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef];
        foreach (var first in values)
        foreach (var second in values)
        foreach (var third in values)
        {
            var mask = overwrite.StartsWith("89", StringComparison.Ordinal) ? unchecked((long)((ulong)(uint)first << 32))
                : overwrite.StartsWith("88", StringComparison.Ordinal) ? unchecked((byte)second) : 0;
            var expected = third ^ mask;
            Assert.That(native(first, second, third, 0), Is.EqualTo(expected));
            foreach (var run in runs) Assert.That(run.Invoke(null, [first, second, third, 0L]), Is.EqualTo(expected));
        }
    }

    [TestCase("missing zero")]
    [TestCase("scalar overwrite")]
    [TestCase("address escape")]
    [TestCase("outside frame")]
    [TestCase("bypass zero")]
    [TestCase("bypass store")]
    [TestCase("aligned store")]
    [TestCase("cyclic flow")]
    [TestCase("read after call")]
    public void AnUnprovenFullVectorCannotInitializeTheSecondWord(string kind)
    {
        var prefix = "48 83 ec 38 " + (kind is "missing zero" or "bypass zero" ? "" : "0f 57 c0 ");
        if (kind == "bypass zero") prefix += "48 85 c9 74 03 0f 57 c0 ";
        if (kind == "bypass store") prefix += "48 85 c9 74 05 ";
        if (kind == "cyclic flow") prefix += "48 ff c9 75 fb ";
        if (kind == "scalar overwrite") prefix += "f3 0f 10 c1 ";
        if (kind == "address escape") prefix += "4c 8d 54 24 20 ";
        prefix += kind == "outside frame" ? "0f 11 44 24 50" : kind == "aligned store" ? "0f 29 44 24 20" : "0f 11 44 24 20";
        Assert.That(() => Compile(Program(prefix, kind == "read after call" ? "48 8b 44 24 20" : "")), Throws.Exception);
    }

    private MethodInfo[] Compile(byte[] bytes)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, Enumerable.Repeat(app.SystemTypes.SystemInt64Type, 4).ToArray());
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static,
            [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type,
             app.SystemTypes.SystemDoubleType, app.SystemTypes.SystemDoubleType]);
        app.MethodsByAddress[256] = [target];
        try { return Compile(bytes, context, target); }
        finally { app.MethodsByAddress.Remove(256); }
    }

    private MethodInfo[] Compile(byte[] bytes, MethodAnalysisContext context, MethodAnalysisContext target)
    {
        context.RawBytes = new BinarySlice(bytes);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context); KeyFunctionRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context);
        IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context); SsaForm.Remove(context);
        CopyCoalescer.Run(context); Simplifier.Simplify(context);
        var assembly = new AssemblyDefinition("ZeroStack" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ZeroStack.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var helper = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
                [module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64,
                 module.CorLibTypeFactory.Double, module.CorLibTypeFactory.Double])); owner.Methods.Add(helper);
        helper.CilMethodBody = new CilMethodBody();
        var bits = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "BitConverter").CreateMemberReference("DoubleToInt64Bits",
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Double]));
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_2);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, helper.Parameters[4]);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Call, bits);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Xor);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, helper.Parameters[5]);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Call, bits);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Xor);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        target.PutExtraData("AsmResolverMethod", helper);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4).ToArray())); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var source = NativeScalarStackStorageTests.Recompile(image);
        return new[] { image, source }.Select(binary => Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!).ToArray();
    }

    private static byte[] Program(string prefix, string afterCall = "")
    {
        var bytes = Hex(prefix);
        return bytes.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - bytes.Length - 5))
            .Concat(Hex(afterCall)).Concat(Hex("48 83 c4 38 c3")).ToArray();
    }

    private static byte[] Hex(string text) => Convert.FromHexString(text.Replace(" ", ""));
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Observe(long first, long second, long third, long fourth);
}
