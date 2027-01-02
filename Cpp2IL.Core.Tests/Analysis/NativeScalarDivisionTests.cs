using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeScalarDivisionTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("byte", 8, false)] [TestCase("byte", 8, true)]
    [TestCase("word", 16, false)] [TestCase("word", 16, true)]
    [TestCase("color", 32, false)] [TestCase("color", 32, true)]
    [TestCase("long", 64, false)] [TestCase("long", 64, true)]
    [TestCase("nested", 64, false)] [TestCase("nested", 64, true)]
    [TestCase("nested-generic", 64, false)] [TestCase("nested-generic", 64, true)]
    public void EveryDivisionOperandUsesItsNativeScalarBitsThroughSourceRecompilation(string kind, int width, bool signed)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires a native x64 host.");
        var fixture = NativeScalarRegisterValueTests.BuildModel(app, kind);
        if (kind == "long") AddNumericConversions(fixture.Module, fixture.Model, fixture.Value);
        var program = Program(width, signed);
        Compile(fixture.Module, [fixture.Value, fixture.Value, fixture.Value], program);
        var image = FrameworkMethodAccessorTests.Image(fixture.Assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeDivide>(cpu.Address);
        var mask = Mask(width);
        foreach (var binary in new[] { image, rebuilt })
        {
            var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
            try
            {
                var calls = loader.LoadFromStream(new MemoryStream(binary)).GetType("Tests.Calls")!;
                var method = calls.GetMethod("Run")!;
                var type = method.GetParameters()[0].ParameterType;
                var create = (Func<ulong, object>)typeof(NativeScalarDivisionTests).GetMethod(nameof(CreateBits), BindingFlags.Static | BindingFlags.NonPublic)!
                    .MakeGenericMethod(type).CreateDelegate(typeof(Func<ulong, object>));
                var read = (Func<object, ulong>)typeof(NativeScalarDivisionTests).GetMethod(nameof(ReadBits), BindingFlags.Static | BindingFlags.NonPublic)!
                    .MakeGenericMethod(type).CreateDelegate(typeof(Func<object, ulong>));
                var valid = 0;
                foreach (var (low, high, divisor) in Samples(width))
                {
                    var expected = Oracle(low, high, divisor, width, signed);
                    var arguments = new[] { create(low), create(high), create(divisor) };
                    object? result = null; Exception? fault = null;
                    try { result = method.Invoke(null, arguments); }
                    catch (TargetInvocationException exception) { fault = exception.InnerException; }
                    Assert.That(fault?.GetType(), Is.EqualTo(expected.Fault), $"{kind} {signed}: {high:X}:{low:X}/{divisor:X}");
                    if (expected.Fault == null)
                    {
                        // Faulting native division raises #DE. Execute only
                        // the cases the independent oracle proves nonfaulting.
                        var actualNative = native(low, high, divisor);
                        Assert.That(actualNative, Is.EqualTo(expected.Quotient));
                        Assert.That(result, Is.EqualTo(actualNative)); valid++;
                    }
                    Assert.That(read(arguments[0]), Is.EqualTo(low & mask));
                    Assert.That(read(arguments[1]), Is.EqualTo(high & mask));
                    Assert.That(read(arguments[2]), Is.EqualTo(divisor & mask));
                }
                Assert.That(valid, Is.GreaterThan(50));
                if (kind == "long") Assert.That(type.GetField("Conversions")!.GetValue(null), Is.Zero);
            }
            finally { loader.Unload(); }
        }
    }

    [TestCase("byte", 64, 0)] [TestCase("byte", 64, 1)] [TestCase("byte", 64, 2)]
    [TestCase("padding", 32, 0)] [TestCase("padding", 32, 1)] [TestCase("padding", 32, 2)]
    [TestCase("reference", 64, 0)] [TestCase("reference", 64, 1)] [TestCase("reference", 64, 2)]
    public void EveryOperandRejectsUndefinedRegisterBitsPaddingAndReferences(string kind, int width, int operand)
    {
        var fixture = NativeScalarRegisterValueTests.BuildModel(app, kind);
        var parameters = new TypeAnalysisContext[] { app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type };
        parameters[operand] = fixture.Value;
        Assert.That(() => Compile(fixture.Module, parameters, Program(width, false)), Throws.TypeOf<DecompilerException>());
    }

    private void Compile(ModuleDefinition module, TypeAnalysisContext[] parameters, byte[] program)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, parameters);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
        var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
        var set = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(set.ConvertMethodInstructions(context, native));
        context.ParameterOperands = set.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, parameters.Select(type => type.ToTypeSignature())));
        owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
    }

    private static void AddNumericConversions(ModuleDefinition module, TypeDefinition owner, TypeAnalysisContext value)
    {
        var count = new FieldDefinition("Conversions", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        owner.Fields.Add(count);
        foreach (var result in new TypeSignature[] { module.CorLibTypeFactory.Single, module.CorLibTypeFactory.Double })
        {
            var method = new MethodDefinition("op_Explicit", A.MethodAttributes.Public | A.MethodAttributes.Static | A.MethodAttributes.SpecialName,
                MethodSignature.CreateStatic(result, [value.ToTypeSignature()]));
            owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody();
            var il = method.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
            il.Add(CilOpCodes.Ldstr, "Numeric conversion must not run");
            il.Add(CilOpCodes.Newobj, module.DefaultImporter.ImportMethod(typeof(InvalidOperationException).GetConstructor([typeof(string)])!));
            il.Add(CilOpCodes.Throw);
        }
    }

    private static (ulong Quotient, Type? Fault) Oracle(ulong low, ulong high, ulong divisor, int width, bool signed)
    {
        var mask = Mask(width); low &= mask; high &= mask; divisor &= mask;
        if (divisor == 0) return (0, typeof(DivideByZeroException));
        var numerator = ((BigInteger)high << width) | low;
        var denominator = new BigInteger(divisor);
        if (signed)
        {
            if ((high & (1UL << (width - 1))) != 0) numerator -= BigInteger.One << (2 * width);
            if ((divisor & (1UL << (width - 1))) != 0) denominator -= BigInteger.One << width;
        }
        var quotient = numerator / denominator;
        var minimum = signed ? -(BigInteger.One << (width - 1)) : BigInteger.Zero;
        var maximum = signed ? (BigInteger.One << (width - 1)) - 1 : mask;
        return quotient < minimum || quotient > maximum ? (0, typeof(OverflowException)) : ((ulong)(quotient & mask), null);
    }

    private static IEnumerable<(ulong Low, ulong High, ulong Divisor)> Samples(int width)
    {
        var values = new ulong[] { 0, 1, 2, 3, Mask(width), Mask(width) >> 1, 1UL << (width - 1), 0x7fc123453f800000, 0xff812345bf800000, 0x123456789abcdef };
        foreach (var low in values) foreach (var high in values) foreach (var divisor in values) yield return (low, high, divisor);
        var random = new Random(8613);
        for (var index = 0; index < 128; index++)
        {
            var low = unchecked((ulong)random.NextInt64()); var divisor = unchecked((ulong)random.NextInt64()) | 1;
            var high = (unchecked((ulong)random.NextInt64()) & Mask(width)) % (divisor & Mask(width));
            yield return (low, high, divisor);
            yield return (low, (ulong.MaxValue - high) & Mask(width), divisor);
        }
    }

    private static byte[] Program(int width, bool signed) => Convert.FromHexString(width switch
    {
        8 => "0fb6c188d441f6" + (signed ? "f8" : "f0") + "0fb6c0c3",
        16 => "0fb7c16641f7" + (signed ? "f8" : "f0") + "c3",
        32 => "89c841f7" + (signed ? "f8" : "f0") + "c3",
        _ => "4889c849f7" + (signed ? "f8" : "f0") + "c3",
    });
    private static ulong Mask(int width) => width == 64 ? ulong.MaxValue : (1UL << width) - 1;
    private static object CreateBits<T>(ulong bits) where T : struct
    {
        var value = default(T);
        for (var index = 0; index < Unsafe.SizeOf<T>(); index++) Unsafe.Add(ref Unsafe.As<T, byte>(ref value), index) = (byte)(bits >> (index * 8));
        return value;
    }
    private static ulong ReadBits<T>(object box) where T : struct
    {
        ref var value = ref Unsafe.Unbox<T>(box); ulong bits = 0;
        for (var index = 0; index < Unsafe.SizeOf<T>(); index++) bits |= (ulong)Unsafe.Add(ref Unsafe.As<T, byte>(ref value), index) << (index * 8);
        return bits;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeDivide(ulong low, ulong high, ulong divisor);
}
