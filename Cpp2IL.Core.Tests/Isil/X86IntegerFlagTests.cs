using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests.Isil;

public class X86IntegerFlagTests
{
    private ApplicationAnalysisContext _app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(_app);
    }

    private static IEnumerable<TestCaseData> Cases()
    {
        foreach (var width in new[] { 8, 16, 32, 64 })
            foreach (var test in new[] { false, true })
                foreach (var family in new[] { "set", "set_high", "branch", "cmov" })
                    if (width != 8 || family != "cmov")
                        yield return new TestCaseData(width, test, family);
        yield return new TestCaseData(8, false, "high_input");
        foreach (var width in new[] { 8, 16, 32, 64 })
            yield return new TestCaseData(width, false, "cmpxchg");
    }

    [TestCase(32, true)]
    [TestCase(32, false)]
    [TestCase(64, true)]
    [TestCase(64, false)]
    public void ScalarMinMaxPreservesSourceBitsAndExistingFlags(int width, bool min)
    {
        RequireNativeHost();
        byte[] program = [width == 32 ? (byte)0xf3 : (byte)0xf2, 0x0f, min ? (byte)0x5d : (byte)0x5f, 0xc1, 0xc3];
        var floating = width == 32 ? _app.SystemTypes.SystemSingleType : _app.SystemTypes.SystemDoubleType;
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition0", floating,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [floating, floating]);
        var converted = new X86InstructionSet().ConvertMethodInstructions(context, Decode(program));
        Assert.That(converted.Select(i => i.Destination).OfType<Register>().Any(r => new[] { "CF", "OF", "ZF", "SF", "PF" }.Contains(r.Name)), Is.False);
        Prepare(context, program, [Reg("xmm0"), Reg("xmm1")]);
        var (assembly, module, type) = Module();
        var signature = width == 32 ? module.CorLibTypeFactory.Single : module.CorLibTypeFactory.Double;
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(signature, [signature, signature]));
        type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream(); assembly.WriteManifest(output);
        var bytes = output.ToArray();
        var types = new[] { System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!, CompileSource(bytes) };
        using var native = new NativeFunction(program, width, scalarResult: true);
        double[] values = [0, -0.0, 1, -1, 1.5, -1.5, double.Epsilon, float.Epsilon,
            double.PositiveInfinity, double.NegativeInfinity, double.NaN, BitConverter.Int64BitsToDouble(0x7ff0000000000001L)];
        foreach (var a in values)
            foreach (var b in values)
            {
                var expected = native.InvokeScalarBits(a, b);
                var args = new object[] { width == 32 ? (object)(float)a : a, width == 32 ? (object)(float)b : b };
                foreach (var loaded in types)
                {
                    var value = loaded.GetMethod("Condition0")!.Invoke(null, args)!;
                    var actual = width == 32 ? BitConverter.SingleToInt32Bits((float)value) : BitConverter.DoubleToInt64Bits((double)value);
                    Assert.That(actual, Is.EqualTo(expected), $"{width} bits {(min ? "min" : "max")}, a={a}, b={b}");
                }
            }
    }

    [TestCase(32, false, "set")]
    [TestCase(32, true, "set")]
    [TestCase(64, false, "set")]
    [TestCase(64, true, "set")]
    [TestCase(32, false, "branch")]
    [TestCase(32, true, "branch")]
    [TestCase(64, false, "branch")]
    [TestCase(64, true, "branch")]
    [TestCase(32, false, "cmov")]
    [TestCase(32, true, "cmov")]
    [TestCase(64, false, "cmov")]
    [TestCase(64, true, "cmov")]
    public void FloatingComparisonConditionsMatchCpuIncludingNaN(int width, bool unorderedInstruction, string family)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64
            || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Original instruction comparison requires an x64 Linux or Windows host.");
        var (assembly, module, type) = Module();
        var native = new List<NativeFunction>();
        try
        {
            for (var condition = 0; condition < 16; condition++)
            {
                var compare = (width == 64 ? new byte[] { 0x66 } : Array.Empty<byte>())
                    .Concat(new byte[] { 0x0f, unorderedInstruction ? (byte)0x2e : (byte)0x2f, 0xc1 });
                var body = family switch
                {
                    "branch" => new byte[] { (byte)(0x70 + condition), 6, 0xb8, 0, 0, 0, 0, 0xc3, 0xb8, 1, 0, 0, 0, 0xc3 },
                    "cmov" => new byte[] { 0x49, 0x0f, (byte)(0x40 + condition), 0xc1, 0xc3 },
                    _ => new byte[] { 0x0f, (byte)(0x90 + condition), 0xc0, 0xc3 },
                };
                var program = new byte[] { 0x4c, 0x89, 0xc0 }.Concat(compare).Concat(body).ToArray();
                native.Add(new NativeFunction(program, width));
                var floatingType = width == 32 ? _app.SystemTypes.SystemSingleType : _app.SystemTypes.SystemDoubleType;
                var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition" + condition, _app.SystemTypes.SystemInt64Type,
                    System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
                    [floatingType, floatingType, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type]);
                Prepare(context, program, [Reg("xmm0"), Reg("xmm1"), Reg("r8"), Reg("r9")]);
                var floatingSignature = width == 32 ? module.CorLibTypeFactory.Single : module.CorLibTypeFactory.Double;
                var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
                    MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
                        [floatingSignature, floatingSignature, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64]));
                type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
            }
            using var output = new MemoryStream(); assembly.WriteManifest(output);
            var bytes = output.ToArray();
            var types = new[] { System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!, CompileSource(bytes) };
            double[] values = [0.0, -0.0, 1.0, -1.0, 1.5, -1.5, double.Epsilon, float.Epsilon,
                double.MaxValue, -double.MaxValue, double.PositiveInfinity, double.NegativeInfinity, double.NaN,
                BitConverter.Int64BitsToDouble(0x7ff0000000000001L), BitConverter.Int32BitsToSingle(0x7f800001)];
            var random = new Random(181);
            foreach (var a in values)
                foreach (var b in values)
                {
                    var old = random.NextInt64(long.MinValue, long.MaxValue);
                    for (var condition = 0; condition < 16; condition++)
                    {
                        var expected = native[condition].InvokeFloating(a, b, old, ~old);
                        var arguments = new object[] { width == 32 ? (object)(float)a : a, width == 32 ? (object)(float)b : b, old, ~old };
                        foreach (var loaded in types)
                            Assert.That(loaded.GetMethod("Condition" + condition)!.Invoke(null, arguments), Is.EqualTo(expected),
                                $"{width} bits float {family}, cc={condition}, a={a}, b={b}");
                    }
                }
        }
        finally { foreach (var function in native) function.Dispose(); }
    }

    [Test]
    public void DoubleComparisonCannotInventTheHighHalfOfASingleParameter()
    {
        var program = Convert.FromHexString("660F2FC10F94C0480FB6C0C3");
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition0", _app.SystemTypes.SystemInt64Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [_app.SystemTypes.SystemSingleType, _app.SystemTypes.SystemDoubleType]);
        Prepare(context, program, [Reg("xmm0"), Reg("xmm1")]);
        var (_, module, type) = Module();
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Single, module.CorLibTypeFactory.Double]));
        type.Methods.Add(method);
        Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>());
    }

    [TestCaseSource(nameof(Cases))]
    public void AllConditionsMatchOriginalCpuAndRecompiledCSharp(int width, bool test, string family)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64
            || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Original instruction comparison requires an x64 Linux or Windows host.");

        var owner = new InjectedTypeAnalysisContext(_app.AssembliesByName["mscorlib"], "Tests", "IntegerFlags",
            _app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var assembly = new AssemblyDefinition("IntegerFlags" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "IntegerFlags", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var native = new List<NativeFunction>();
        try
        {
            for (var condition = 0; condition < 16; condition++)
            {
                var prefix = new byte[] { 0x4c, 0x89, 0xc0 }; // mov rax, r8: preserve original destination
                var compare = family == "high_input" ? new byte[] { 0x38, 0xcc } // cmp ah, cl
                    : family == "cmpxchg" ? width switch
                    {
                        8 => new byte[] { 0x44, 0x0f, 0xb0, 0xca },
                        16 => new byte[] { 0x66, 0x44, 0x0f, 0xb1, 0xca },
                        32 => new byte[] { 0x44, 0x0f, 0xb1, 0xca },
                        _ => new byte[] { 0x4c, 0x0f, 0xb1, 0xca },
                    }
                    : width switch
                    {
                        8 => new byte[] { test ? (byte)0x84 : (byte)0x38, 0xd1 },
                        16 => new byte[] { 0x66, test ? (byte)0x85 : (byte)0x39, 0xd1 },
                        32 => new byte[] { test ? (byte)0x85 : (byte)0x39, 0xd1 },
                        _ => new byte[] { 0x48, test ? (byte)0x85 : (byte)0x39, 0xd1 },
                    };
                byte[] body;
                if (family == "branch")
                    body = [(byte)(0x70 + condition), 6, 0xb8, 0, 0, 0, 0, 0xc3, 0xb8, 1, 0, 0, 0, 0xc3];
                else if (family == "cmov")
                    body = (width == 16 ? new byte[] { 0x66, 0x41 } : new byte[] { width == 64 ? (byte)0x49 : (byte)0x41 })
                        .Concat(new byte[] { 0x0f, (byte)(0x40 + condition), 0xc1, 0xc3 }).ToArray(); // cmovcc rax/ax/eax, r9/r9w/r9d
                else
                    body = [0x0f, (byte)(0x90 + condition), family == "set_high" ? (byte)0xc4 : (byte)0xc0, 0xc3];
                var program = prefix.Concat(compare).Concat(body).ToArray();
                native.Add(new NativeFunction(program));
                var context = new InjectedMethodAnalysisContext(owner, "Condition" + condition, _app.SystemTypes.SystemInt64Type,
                    System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
                    [_app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type]);
                var instructions = new X86InstructionSet().ConvertMethodInstructions(context, Decode(program));
                context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
                context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
                context.ParameterOperands = [Reg("rcx"), Reg("rdx"), Reg("r8"), Reg("r9")];
                SsaForm.Build(context);
                LocalVariables.CreateAll(context);
                FlagConditionRecovery.Run(context);
                DeadCodeEliminator.Run(context);
                LocalVariables.ResolveTypesAndFields(context);
                BooleanFlagSimplifier.Run(context);
                SsaSimplifier.Run(context);
                SsaForm.Remove(context);
                CopyCoalescer.Run(context);
                Simplifier.Simplify(context);
                DeadCodeEliminator.Run(context);
                var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
                    MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,
                        Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4)));
                type.Methods.Add(method);
                IlGenerator.GenerateIl(context, method);
            }
            using var output = new MemoryStream();
            assembly.WriteManifest(output);
            var bytes = output.ToArray();
            var direct = System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!;
            var source = CompileSource(bytes);
            var ilMethods = Enumerable.Range(0, 16).Select(c => Function(direct, c)).ToArray();
            var csMethods = Enumerable.Range(0, 16).Select(c => Function(source, c)).ToArray();
            long[] values = [0, 1, -1, 2, -2, 3, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
                int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue];
            var random = new Random(184);
            var samples = values.SelectMany(a => values.Select(b => (a, b)))
                .Concat(Enumerable.Range(0, 128).Select(_ => (random.NextInt64(long.MinValue, long.MaxValue), random.NextInt64(long.MinValue, long.MaxValue))));
            foreach (var (a, b) in samples)
            {
                var old = family == "cmpxchg" ? a : random.NextInt64(long.MinValue, long.MaxValue);
                var selected = ~old;
                for (var condition = 0; condition < 16; condition++)
                {
                    var expected = native[condition].Invoke(a, b, old, selected);
                    var description = $"{width} bits {(test ? "test" : "cmp")}/{family}, cc={condition}, a={a:X}, b={b:X}, old={old:X}";
                    Assert.That(ilMethods[condition](a, b, old, selected), Is.EqualTo(expected), description + ": CIL");
                    Assert.That(csMethods[condition](a, b, old, selected), Is.EqualTo(expected), description + ": recompiled C#");
                }
            }
        }
        finally
        {
            foreach (var function in native) function.Dispose();
        }
    }

    [Test]
    public void ComparisonCapturesMemoryExactlyOnce()
    {
        var native = Decode([0x48, 0x83, 0x39, 0]); // cmp qword ptr [rcx], 0
        var instructions = new X86InstructionSet().GetIsilFromInstruction(native.Single());
        Assert.That(instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>().Count(), Is.EqualTo(1));
        Assert.That(instructions[0].OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(instructions.Skip(1).All(i => i.Operands[1] is Register), Is.True,
            "all flags must use the value captured by the single native memory read");
    }

    [TestCase(true)]
    [TestCase(false)]
    public void PartialRegisterReturnUsesTheManagedSignatureWidth(bool returnsBoolean)
    {
        byte[] program = [0x4c, 0x89, 0xc0, 0x48, 0x39, 0xd1, 0x0f, 0x94, 0xc0, 0xc3]; // cmp rcx, rdx; sete al
        var returnType = returnsBoolean ? _app.SystemTypes.SystemBooleanType : _app.SystemTypes.SystemInt32Type;
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition0", returnType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            Enumerable.Repeat(_app.SystemTypes.SystemInt64Type, 4).ToArray());
        Prepare(context, program);
        var (assembly, module, type) = Module();
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(returnsBoolean ? module.CorLibTypeFactory.Boolean : module.CorLibTypeFactory.Int32,
                Enumerable.Repeat(module.CorLibTypeFactory.Int64, 4)));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream(); assembly.WriteManifest(output);
        var bytes = output.ToArray();
        var types = new[] { System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!, CompileSource(bytes) };
        foreach (var loaded in types)
            foreach (var (a, b) in new[] { (0L, 0L), (1L, 2L), (-1L, -1L) })
            {
                const long old = unchecked((long)0xfedcba98765432ffUL);
                var raw = (old & ~0xffL) | (a == b ? 1L : 0L);
                var expected = returnsBoolean ? (object)(a == b) : unchecked((int)raw);
                Assert.That(loaded.GetMethod("Condition0")!.Invoke(null, [a, b, old, 0L]), Is.EqualTo(expected));
            }
    }

    [Test]
    public void ReferenceEqualityPreservesIdentityAndNull()
    {
        byte[] program = [0x4c, 0x89, 0xc0, 0x48, 0x39, 0xd1, 0x0f, 0x94, 0xc0, 0xc3];
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition0", _app.SystemTypes.SystemBooleanType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [_app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type]);
        Prepare(context, program);
        var (assembly, module, type) = Module();
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean,
                [module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64]));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream(); assembly.WriteManifest(output);
        var bytes = output.ToArray();
        object?[] values = [null, new object(), new object(), "text"];
        foreach (var loaded in new[] { System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!, CompileSource(bytes) })
            foreach (var a in values)
                foreach (var b in values)
                    Assert.That(loaded.GetMethod("Condition0")!.Invoke(null, [a, b, -1L, 0L]), Is.EqualTo(ReferenceEquals(a, b)));
    }

    [Test]
    public void ArrayLengthComparisonMatchesNativeBoundsPredicate()
    {
        RequireNativeHost();
        byte[] program = [0x4c, 0x89, 0xc0, 0x3b, 0x51, 0x18, 0x0f, 0x93, 0xc0, 0xc3]; // cmp edx, [rcx+18]; setae al
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition0", _app.SystemTypes.SystemBooleanType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemInt32Type), _app.SystemTypes.SystemInt32Type,
                _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type]);
        Prepare(context, program); ArrayRecovery.Run(context);
        var (assembly, module, type) = Module();
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean,
                [module.CorLibTypeFactory.Int32.MakeSzArrayType(), module.CorLibTypeFactory.Int32,
                    module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64]));
        type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream(); assembly.WriteManifest(output);
        var bytes = output.ToArray();
        var types = new[] { System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!, CompileSource(bytes) };
        var memory = Marshal.AllocHGlobal(32);
        try
        {
            using var native = new NativeFunction(program);
            foreach (var length in new[] { 0, 1, 3, 128 })
                foreach (var index in new[] { -1, 0, 1, 2, 3, 127, 128, int.MaxValue, int.MinValue })
                {
                    Marshal.WriteInt64(memory, 24, length);
                    var expected = (native.Invoke(memory.ToInt64(), index, -1L, 0L) & 0xff) != 0;
                    foreach (var loaded in types)
                        Assert.That(loaded.GetMethod("Condition0")!.Invoke(null, [new int[length], index, -1L, 0L]), Is.EqualTo(expected));
                }
            foreach (var loaded in types)
            {
                var failure = Assert.Throws<System.Reflection.TargetInvocationException>(() => loaded.GetMethod("Condition0")!.Invoke(null, [null, 0, -1L, 0L]));
                Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [Test]
    public void ScalarByRefComparisonMatchesNativeMemoryRead()
    {
        RequireNativeHost();
        byte[] program = [0x4c, 0x89, 0xc0, 0x48, 0x39, 0x11, 0x0f, 0x94, 0xc0, 0xc3]; // cmp [rcx], rdx; sete al
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition0", _app.SystemTypes.SystemBooleanType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            [new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt64Type), _app.SystemTypes.SystemInt64Type,
                _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type]);
        Prepare(context, program);
        var (assembly, module, type) = Module();
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean,
                [module.CorLibTypeFactory.Int64.MakeByReferenceType(), module.CorLibTypeFactory.Int64,
                    module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64]));
        type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream(); assembly.WriteManifest(output);
        var bytes = output.ToArray();
        var types = new[] { System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!, CompileSource(bytes) };
        var memory = Marshal.AllocHGlobal(8);
        try
        {
            using var native = new NativeFunction(program);
            long[] values = [0, 1, -1, long.MinValue, long.MaxValue];
            foreach (var a in values)
                foreach (var b in values)
                {
                    Marshal.WriteInt64(memory, a);
                    var expected = (native.Invoke(memory.ToInt64(), b, -1L, 0L) & 0xff) != 0;
                    foreach (var loaded in types)
                        Assert.That(loaded.GetMethod("Condition0")!.Invoke(null, [a, b, -1L, 0L]), Is.EqualTo(expected));
                }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [Test]
    public void LiteralReferenceTestUsesReferenceSemantics()
    {
        var literal = new StringLiteral("#");
        var condition = new LocalVariable("condition", Reg("condition"), _app.SystemTypes.SystemBooleanType);
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Condition0", _app.SystemTypes.SystemBooleanType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        {
            Locals = [condition],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.IntegerTestFlag, condition, literal, literal, Imm(64), Imm((int)IntegerFlag.Zero)),
                new Instruction(1, OpCode.Return, condition),
            ]),
        };
        var (assembly, module, type) = Module();
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean));
        type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        using var output = new MemoryStream(); assembly.WriteManifest(output);
        var bytes = output.ToArray();
        foreach (var loaded in new[] { System.Reflection.Assembly.Load(bytes).GetType("Tests.IntegerFlags")!, CompileSource(bytes) })
            Assert.That(loaded.GetMethod("Condition0")!.Invoke(null, null), Is.False);
    }

    private static void RequireNativeHost()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64
            || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Original instruction comparison requires an x64 Linux or Windows host.");
    }

    private static void Prepare(MethodAnalysisContext context, byte[] program, List<IOperand>? parameters = null)
    {
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, Decode(program)));
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        context.ParameterOperands = parameters ?? [Reg("rcx"), Reg("rdx"), Reg("r8"), Reg("r9")];
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context);
        BooleanFlagSimplifier.Run(context); SsaSimplifier.Run(context); SsaForm.Remove(context);
    }

    private static (AssemblyDefinition Assembly, ModuleDefinition Module, TypeDefinition Type) Module()
    {
        var assembly = new AssemblyDefinition("IntegerFlags" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "IntegerFlags", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        return (assembly, module, type);
    }

    private static List<Iced.Intel.Instruction> Decode(byte[] program)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
        var result = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)program.Length) result.Add(decoder.Decode());
        return result;
    }
    private static Register Reg(string name) => new(null, name);
    private static Func<long, long, long, long, long> Function(Type type, int condition) =>
        (Func<long, long, long, long, long>)type.GetMethod("Condition" + condition)!.CreateDelegate(typeof(Func<long, long, long, long, long>));

    private static Type CompileSource(byte[] bytes)
    {
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("IntegerFlagSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream();
        var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics));
        return System.Reflection.Assembly.Load(output.ToArray()).GetType("Tests.IntegerFlags")!;
    }

    private sealed class NativeFunction : IDisposable
    {
        private readonly IntPtr _code;
        private readonly InvokeNative? _invoke;
        private readonly InvokeSingle? _single;
        private readonly InvokeDouble? _double;
        private readonly ReturnSingle? _returnSingle;
        private readonly ReturnDouble? _returnDouble;
        [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
        private delegate long InvokeNative(long a, long b, long old, long selected);
        [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long InvokeSingle(float a, float b, long old, long selected);
        [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long InvokeDouble(double a, double b, long old, long selected);
        [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float ReturnSingle(float a, float b);
        [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double ReturnDouble(double a, double b);
        public NativeFunction(byte[] program, int floatingWidth = 0, bool scalarResult = false)
        {
            // SysV's RDI/RSI/RDX/RCX -> Windows RCX/RDX/R8/R9.
            var prefix = OperatingSystem.IsWindows() ? Array.Empty<byte>()
                : floatingWidth != 0 ? new byte[] { 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1 }
                : new byte[] { 0x49, 0x89, 0xc9, 0x49, 0x89, 0xd0, 0x48, 0x89, 0xf2, 0x48, 0x89, 0xf9 };
            var code = prefix.Concat(program).ToArray();
            _code = OperatingSystem.IsWindows() ? VirtualAlloc(IntPtr.Zero, 4096, 0x3000, 0x04)
                : mmap(IntPtr.Zero, 4096, 3, 0x22, -1, IntPtr.Zero);
            if (_code == IntPtr.Zero || _code == (IntPtr)(-1)) throw new InvalidOperationException("native test allocation failed");
            Marshal.Copy(code, 0, _code, code.Length);
            var executable = OperatingSystem.IsWindows() ? VirtualProtect(_code, 4096, 0x20, out _) : mprotect(_code, 4096, 5) == 0;
            if (!executable) throw new InvalidOperationException("native test execution setup failed");
            if (scalarResult && floatingWidth == 32) _returnSingle = Marshal.GetDelegateForFunctionPointer<ReturnSingle>(_code);
            else if (scalarResult) _returnDouble = Marshal.GetDelegateForFunctionPointer<ReturnDouble>(_code);
            else if (floatingWidth == 32) _single = Marshal.GetDelegateForFunctionPointer<InvokeSingle>(_code);
            else if (floatingWidth == 64) _double = Marshal.GetDelegateForFunctionPointer<InvokeDouble>(_code);
            else _invoke = Marshal.GetDelegateForFunctionPointer<InvokeNative>(_code);
        }
        public long Invoke(long a, long b, long old, long selected) => _invoke!(a, b, old, selected);
        public long InvokeFloating(double a, double b, long old, long selected) => _single != null
            ? _single((float)a, (float)b, old, selected) : _double!(a, b, old, selected);
        public long InvokeScalarBits(double a, double b) => _returnSingle != null
            ? BitConverter.SingleToInt32Bits(_returnSingle((float)a, (float)b)) : BitConverter.DoubleToInt64Bits(_returnDouble!(a, b));
        public void Dispose()
        {
            if (OperatingSystem.IsWindows()) VirtualFree(_code, 0, 0x8000);
            else munmap(_code, 4096);
        }
        [DllImport("libc")] private static extern IntPtr mmap(IntPtr address, nuint length, int protection, int flags, int descriptor, IntPtr offset);
        [DllImport("libc")] private static extern int mprotect(IntPtr address, nuint length, int protection);
        [DllImport("libc")] private static extern int munmap(IntPtr address, nuint length);
        [DllImport("kernel32.dll")] private static extern IntPtr VirtualAlloc(IntPtr address, nuint size, uint allocation, uint protection);
        [DllImport("kernel32.dll")] private static extern bool VirtualProtect(IntPtr address, nuint size, uint protection, out uint oldProtection);
        [DllImport("kernel32.dll")] private static extern bool VirtualFree(IntPtr address, nuint size, uint freeType);
    }
}
