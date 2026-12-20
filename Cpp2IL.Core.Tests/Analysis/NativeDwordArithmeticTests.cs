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

public class NativeDwordArithmeticTests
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
    public void DwordArithmeticKeepsZeroHighBitsInLaterQwordObservations(string underlyingName)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");

        var underlying = app.AssembliesByName["mscorlib"].GetTypeByFullName(underlyingName)!;
        var enumeration = new InjectedTypeAnalysisContext(underlying.DeclaringAssembly, "Tests", "Value",
            app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Enum"), R.TypeAttributes.Public | R.TypeAttributes.Sealed)
            { EnumUnderlyingType = underlying };
        var assembly = new AssemblyDefinition("DwordArithmetic" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("DwordArithmetic.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Enum"));
        module.TopLevelTypes.Add(value);
        enumeration.PutExtraData("AsmResolverType", value);
        value.Fields.Add(new FieldDefinition("value__", A.FieldAttributes.Public | A.FieldAttributes.SpecialName | A.FieldAttributes.RuntimeSpecialName,
            underlying.ToTypeSignature()));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        // A narrow parameter only defines its own bits at entry. Widen it
        // explicitly before the control programs read the full register.
        var widen = underlyingName switch
        {
            "System.SByte" => "480fbed2", "System.Byte" => "0fb6d2",
            "System.Int16" => "480fbfd2", "System.UInt16" => "0fb7d2",
            "System.Int32" => "4863d2", "System.UInt32" => "89d2",
            _ => "",
        };
        (string Name, string Bytes)[] programs =
        [
            ("Lea", "8d42ffc3"),
            ("LeaR8", "448d42ff4c89c0c3"),
            ("ScaledLea", "8d4491fcc3"),
            ("Product", "6bc217c3"),
            ("ProductR8", "446bc2174c89c0c3"),
            ("TwoOperandProduct", "4889c80fafc2c3"),
            ("WideLea", widen + "488d42ffc3"),
            ("WideProduct", widen + "486bc217c3"),
            ("LeaKeepsFlags", "4883f901448d42ff0f92c00fb6c0c3"),
        ];

        foreach (var (name, bytes) in programs)
        {
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, name, app.SystemTypes.SystemInt64Type,
                R.MethodAttributes.Public | R.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, enumeration]);
            var binary = Convert.FromHexString(bytes);
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(binary));
            var native = new List<Iced.Intel.Instruction>();
            while (decoder.IP < (ulong)binary.Length)
                native.Add(decoder.Decode());
            context.RawBytes = new BinarySlice(binary);
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            context.ParameterOperands = [new Register(null, "rcx"), new Register(null, "rdx")];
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
            var method = new MethodDefinition(name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Int64, value.ToTypeSignature()]));
            owner.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.AnalysisWarnings, Is.Empty);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }

        var originalImage = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var recompiledImage = NativeScalarStackStorageTests.Recompile(originalImage);
        long[] inputs = [0, 1, 2, -1, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
            int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef];
        long[] firstInputs = [0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef];
        foreach (var image in new[] { originalImage, recompiledImage })
        {
            var loaded = R.Assembly.Load(image);
            var enumType = loaded.GetType("Tests.Value")!;
            foreach (var (name, bytes) in programs)
            {
                using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(bytes));
                var native = Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
                var method = loaded.GetType("Tests.Calls")!.GetMethod(name)!;
                foreach (var bits in inputs)
                {
                    var argument = Enum.ToObject(enumType, bits);
                    var raw = underlyingName == "System.UInt64" ? unchecked((long)Convert.ToUInt64(argument)) : Convert.ToInt64(argument);
                    foreach (var first in firstInputs)
                    {
                        var actual = (long)method.Invoke(null, [first, argument])!;
                        Assert.That(actual, Is.EqualTo(native(first, raw)), name + " " + underlyingName + " " + first + " " + bits + " " + loaded.GetName().Name);
                    }
                }
            }
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate long Compute(long first, long second);
}
