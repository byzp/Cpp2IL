using System;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class MixedFloatingComparisonTests
{
    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void MixedComparisonRetainsNativeSignednessAndPrecision(bool wide, bool signed)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var assembly = new AssemblyDefinition("MixedCompare" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("MixedCompare.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var integerType = signed ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemUInt32Type;
        var floatType = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var integer = new LocalVariable("integer", new Register(null, "rdx"), integerType) { ParameterIndex = 1 };
        var compared = new LocalVariable("compared", new Register(null, "xmm2"), floatType) { ParameterIndex = 2 };
        var result = new LocalVariable("result", new Register(null, "rax", 1), app.SystemTypes.SystemBooleanType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemBooleanType,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt64Type, integerType, floatType])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.CheckEqual, result, compared, integer),
                new Instruction(1, OpCode.Return, result)]),
            Locals = [integer, compared, result], ParameterLocals = [integer, compared],
        };
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean, [module.CorLibTypeFactory.Int64,
                signed ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.UInt32,
                wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single]));
        owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var copies = new[] { image, NativeScalarStackStorageTests.Recompile(image) };
        // Convert the native dword before comparing. In particular, unsigned
        // values just above 2^24 round to Single rather than remain Double.
        var program = Convert.FromHexString((signed ? "4863c2" : "89d0")
            + (wide ? "f2480f2ac0660f2ed0" : "f3480f2ac00f2ed0")
            + "0f94c00f9bc220d00fb6c0c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program, floating: true);
        var nativeSingle = wide ? null : Marshal.GetDelegateForFunctionPointer<SingleCompare>(cpu.Address);
        var nativeDouble = wide ? Marshal.GetDelegateForFunctionPointer<DoubleCompare>(cpu.Address) : null;
        uint[] numbers = [0, 1, 16777216, 16777217, 16777219, int.MaxValue, 0x80000000, uint.MaxValue];
        foreach (var binary in copies)
        {
            var run = Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var bits in numbers)
            {
                var number = signed ? (long)unchecked((int)bits) : bits;
                double[] values = [0, -0.0, number, number - 1, number + 1, 16777216, 16777220,
                    4294967296, double.NaN, double.NegativeInfinity, double.PositiveInfinity];
                foreach (var value in values)
                {
                    object argument = signed ? unchecked((int)bits) : (object)bits;
                    object floating = wide ? value : (object)(float)value;
                    var expected = wide ? nativeDouble!(0, number, value) : nativeSingle!(0, number, (float)value);
                    Assert.That(run.Invoke(null, [0L, argument, floating]), Is.EqualTo(expected != 0),
                        $"wide={wide} signed={signed} integer={number} compared={floating}");
                }
            }
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int SingleCompare(long unused, long integer, float compared);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int DoubleCompare(long unused, long integer, double compared);
}
