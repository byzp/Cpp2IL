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

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeEnumArithmeticTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("System.SByte")] [TestCase("System.Byte")]
    [TestCase("System.Int16")] [TestCase("System.UInt16")]
    [TestCase("System.Int32")] [TestCase("System.UInt32")]
    [TestCase("System.Int64")] [TestCase("System.UInt64")]
    public void EnumArithmeticKeepsNativeBranchesWrappingAndUnchangedCSharp(string underlyingName)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64 Linux or Windows.");
        var underlying = app.AssembliesByName["mscorlib"].GetTypeByFullName(underlyingName)!;
        var enumeration = EnumType(underlying);
        var assembly = new AssemblyDefinition("EnumArithmetic" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("EnumArithmetic.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var enumModel = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Enum"));
        module.TopLevelTypes.Add(enumModel); enumeration.PutExtraData("AsmResolverType", enumModel);
        enumModel.Fields.Add(new FieldDefinition("value__", A.FieldAttributes.Public | A.FieldAttributes.SpecialName | A.FieldAttributes.RuntimeSpecialName,
            underlying.ToTypeSignature()));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var wide = underlyingName is "System.Int64" or "System.UInt64";
        (string Name, string Code)[] programs = wide ?
        [
            ("Chain", "4c8d42ff4983e8014c89c0c3"),
            ("Product", "486bc2174803c2c3"),
            ("Branch", "4c8d42ff4983e8017506b801000000c3b800000000c3"),
            ("Signed", "4c8d42ff4983c0024d85c00f9fc00fb6c0c3"),
            ("Mixed", "4c8d040a4983e8014c89c0c3"),
        ] :
        [
            ("Chain", "448d42ff4183e8014489c0c3"),
            ("Product", "6bc21703c2c3"),
            ("Branch", "448d42ff4183e8017506b801000000c3b800000000c3"),
            ("Signed", "448d42ff4183c0024585c00f9fc00fb6c0c3"),
            ("Mixed", "4c8d040a4983e8014c89c0c3"),
        ];
        var contexts = new Dictionary<string, MethodAnalysisContext>();
        var emissions = new Dictionary<string, string>();
        foreach (var (name, program) in programs)
        {
            var resultType = wide || name == "Mixed" ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemInt32Type;
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, name, resultType,
                R.MethodAttributes.Public | R.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, enumeration]);
            var bytes = Convert.FromHexString(program);
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
            var native = new List<Iced.Intel.Instruction>();
            while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
            context.RawBytes = new Cpp2IL.Core.BinarySlice(bytes);
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            context.ParameterOperands = [new Register(null, "rcx"), new Register(null, "rdx")];
            context.ControlFlowGraph.RemoveUnreachableBlocks();
            context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
            SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
            SsaForm.Remove(context); Simplifier.Simplify(context);
            var method = new MethodDefinition(name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(resultType.ToTypeSignature(), [module.CorLibTypeFactory.Int64, enumModel.ToTypeSignature()]));
            owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            Assert.That(context.AnalysisWarnings, Is.Empty);
            contexts[name] = context;
            emissions[name] = string.Join("\n", method.CilMethodBody!.Instructions) + "\n" + string.Join("\n", method.CilMethodBody.LocalVariables);
        }
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(binary);
        foreach (var image in new[] { binary, rebuilt })
        {
            var loaded = R.Assembly.Load(image); var valueType = loaded.GetType("Tests.Value")!;
            foreach (var (name, program) in programs)
            {
                using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
                var original = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
                var method = loaded.GetType("Tests.Calls")!.GetMethod(name)!;
                foreach (var bits in new long[] { 0, 1, 2, -1, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
                    int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef })
                {
                    var value = Enum.ToObject(valueType, bits);
                    var raw = underlyingName == "System.UInt64" ? unchecked((long)Convert.ToUInt64(value)) : Convert.ToInt64(value);
                    var first = name == "Mixed" ? 0x123456789abcdefL : 0L;
                    var expected = original(first, raw);
                    var actual = method.Invoke(null, [first, value]);
                    Assert.That(wide || name == "Mixed" ? (long)actual! : (long)(uint)(int)actual!, Is.EqualTo(expected), name + " " + underlyingName + " " + bits + " " + loaded.GetName().Name + "\n" + emissions[name] + "\n" + string.Join("\n", contexts[name].ControlFlowGraph!.Instructions));
                }
            }
        }
    }

    [TestCase(null)] [TestCase("System.String")] [TestCase("System.Double")]
    public void MissingOrNonIntegralEnumStorageCannotTypeAnArithmeticResult(string? underlyingName)
    {
        var enumeration = EnumType(underlyingName == null ? null : app.AssembliesByName["mscorlib"].GetTypeByFullName(underlyingName));
        var input = new LocalVariable("input", new Register(null, "rdx"), enumeration);
        var result = new LocalVariable("result", new Register(null, "rax", 1));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Unknown", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Static, [])
        {
            Locals = [input, result],
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Multiply, result, input, new Immediate(23)), new Instruction(1, OpCode.Return)]),
        };
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(result.Type, Is.Null);
    }

    private InjectedTypeAnalysisContext EnumType(TypeAnalysisContext? underlying) => new(app.SystemTypes.SystemObjectType.DeclaringAssembly,
        "Tests", "Value", app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Enum"), R.TypeAttributes.Public | R.TypeAttributes.Sealed)
        { EnumUnderlyingType = underlying };

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Compute(long unused, long value);
}
