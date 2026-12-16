using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class SimplifierLiveReadTests
{
    [Test]
    public void AStoredAddressCopySurvivesItsSourcesReassignment()
    {
        RequireNative();
        var app = App();
        var pointer = new PointerTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!);
        var first = Local("first", "rcx", pointer); first.ParameterIndex = 0;
        var other = Local("other", "rdx", pointer); other.ParameterIndex = 1;
        var value = Local("value", "r8", app.SystemTypes.SystemInt64Type); value.ParameterIndex = 2;
        var source = Local("source", "rax", pointer);
        var saved = Local("saved", "r9", pointer);
        var context = Context(app, app.SystemTypes.SystemInt64Type, [pointer, pointer, app.SystemTypes.SystemInt64Type]);
        context.Locals = [first, other, value, source, saved]; context.ParameterLocals = [first, other, value];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Add, source, first, Imm(8)),
            new Instruction(1, OpCode.Move, saved, source),
            new Instruction(2, OpCode.Move, source, other),
            new Instruction(3, OpCode.Move, new MemoryOperand(saved) { WidthBits = 64 }, value),
            new Instruction(4, OpCode.Return, value),
        ]);
        Simplifier.Simplify(context);
        var runs = Compile(context).Select(method => (Store)method.CreateDelegate(typeof(Store))).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("48 8d 41 08 49 89 c1 48 89 d0 4d 89 01 4c 89 c0 c3"));
        var native = Marshal.GetDelegateForFunctionPointer<Store>(cpu.Address);
        foreach (var run in runs)
        foreach (var bits in new long[] { 0, 1, -1, long.MinValue, long.MaxValue })
        {
            byte[] original = new byte[24], output = new byte[24], unrelated = Enumerable.Repeat((byte)37, 24).ToArray();
            fixed (byte* a = original, b = output, c = unrelated)
                Assert.That(run(b, c, bits), Is.EqualTo(native(a, c, bits)));
            Assert.That(output, Is.EqualTo(original));
            Assert.That(unrelated, Is.All.EqualTo(37));
        }
    }

    [Test]
    public void AThrownCopyKeepsTheOriginalExceptionAfterItsSourceChanges()
    {
        var app = App();
        var exception = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Exception")!;
        var first = Local("first", "rcx", exception); first.ParameterIndex = 0;
        var other = Local("other", "rdx", exception); other.ParameterIndex = 1;
        var source = Local("source", "rax", exception);
        var saved = Local("saved", "r8", exception);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Identity", exception,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [exception]);
        var context = Context(app, app.SystemTypes.SystemVoidType, [exception, exception]);
        context.Locals = [first, other, source, saved]; context.ParameterLocals = [first, other];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Call, target, source, first),
            new Instruction(1, OpCode.Move, saved, source),
            new Instruction(2, OpCode.Move, source, other),
            new Instruction(3, OpCode.Throw, saved),
        ]);
        Simplifier.Simplify(context);
        foreach (var method in Compile(context, target))
        {
            var run = (Action<Exception, Exception>)method.CreateDelegate(typeof(Action<Exception, Exception>));
            var original = new InvalidOperationException("original");
            var replacement = new ArgumentException("replacement");
            Assert.That(Assert.Throws<InvalidOperationException>(() => run(original, replacement)), Is.SameAs(original));
        }
    }

    [Test]
    public void ALoopUsesTheCopySavedByItsPreviousIteration()
    {
        RequireNative();
        var app = App();
        var value = Local("value", "rcx", app.SystemTypes.SystemInt64Type); value.ParameterIndex = 0;
        var count = Local("count", "rdx", app.SystemTypes.SystemInt64Type); count.ParameterIndex = 1;
        var remaining = Local("remaining", "r10", app.SystemTypes.SystemInt64Type);
        var saved = Local("saved", "r8", app.SystemTypes.SystemInt64Type);
        var result = Local("result", "rax", app.SystemTypes.SystemInt64Type);
        var condition = Local("condition", "condition", app.SystemTypes.SystemBooleanType);
        var context = Context(app, app.SystemTypes.SystemInt64Type, [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
        context.Locals = [value, count, remaining, saved, result, condition]; context.ParameterLocals = [value, count];
        var header = new Instruction(2, OpCode.Move, result, saved);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, remaining, count), new Instruction(1, OpCode.Move, saved, Imm(0)), header,
            new Instruction(3, OpCode.Move, saved, value), new Instruction(4, OpCode.Subtract, remaining, remaining, Imm(1)),
            new Instruction(5, OpCode.CheckGreater, condition, remaining, Imm(0)),
            new Instruction(6, OpCode.ConditionalJump, header, condition), new Instruction(7, OpCode.Return, result),
        ]);
        Simplifier.Simplify(context);
        var runs = Compile(context).Select(method => (Func<long, long, long>)method.CreateDelegate(typeof(Func<long, long, long>))).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("45 31 c0 4c 89 c0 49 89 c8 48 ff ca 7f f5 c3"));
        var native = Marshal.GetDelegateForFunctionPointer<Loop>(cpu.Address);
        foreach (var run in runs)
        foreach (var valueInput in new long[] { 0, 1, -1, 7, long.MinValue, long.MaxValue })
        foreach (var iterations in new long[] { 1, 2, 3, 7 })
            Assert.That(run(valueInput, iterations), Is.EqualTo(native(valueInput, iterations)), $"loop({valueInput},{iterations})");
    }

    [Test]
    public void AFullWidthInsertIgnoresTheOldReturnBitsAndKeepsTheCall()
    {
        RequireNative();
        var app = App();
        foreach (var bits in new long[] { 0, 1, -1, long.MinValue, long.MaxValue })
        {
            var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemVoidType,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, []);
            var previous = Local("previous", "rax", app.SystemTypes.SystemInt64Type);
            var result = Local("result", "result", app.SystemTypes.SystemInt64Type);
            var call = new Instruction(0, OpCode.CallVoid, target);
            var context = Context(app, app.SystemTypes.SystemInt64Type, []);
            context.Locals = [previous, result];
            context.ControlFlowGraph = new ISILControlFlowGraph([call,
                new Instruction(1, OpCode.UnknownValue, previous, new StringLiteral("return register of a void call")) { NativeValueProducer = call },
                new Instruction(2, OpCode.IntegerInsert, result, previous, Imm(bits), Imm(64), Imm(0)),
                new Instruction(3, OpCode.Return, result)]);
            DeadCodeEliminator.Run(context);
            Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.UnknownValue), Is.False);
            Assert.That(context.ControlFlowGraph.Instructions.Count(instruction => instruction.IsCall), Is.EqualTo(1));
            var pointer = Marshal.AllocHGlobal(8);
            try
            {
                var program = Hex("e8 0b 00 00 00 48 b8").Concat(BitConverter.GetBytes(bits)).Concat(Hex("c3 49 ba"))
                    .Concat(BitConverter.GetBytes(pointer.ToInt64())).Concat(Hex("41 ff 02 48 b8"))
                    .Concat(BitConverter.GetBytes(unchecked((long)0x1234567890abcdef))).Concat(Hex("c3")).ToArray();
                using var cpu = new X86PointerMemoryTests.NativeProgram(program);
                var native = Marshal.GetDelegateForFunctionPointer<Constant>(cpu.Address);
                Marshal.WriteInt32(pointer, 0);
                var expected = native();
                Assert.That(Marshal.ReadInt32(pointer), Is.EqualTo(1));
                foreach (var method in Compile(context, target))
                {
                    Assert.That(method.Invoke(null, null), Is.EqualTo(expected));
                    Assert.That(method.DeclaringType!.GetField("Count")!.GetValue(null), Is.EqualTo(1));
                }
            }
            finally { Marshal.FreeHGlobal(pointer); }
        }
    }

    [Test]
    public void NegativeImmediateComparisonsKeepAllSixtyFourBits()
    {
        RequireNative();
        var app = App();
        var fixtures = Enumerable.Range(0, 16).Select(condition => ("Flag" + condition,
            "48 83 f9 ff 0f " + (0x90 + condition).ToString("x2") + " c0 0f b6 c0 c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<Compare>(cpu.Address);
            foreach (var type in types)
            foreach (var value in new long[] { 0, 1, -1, int.MinValue, int.MaxValue, uint.MaxValue, (long)uint.MaxValue + 1, long.MinValue, long.MaxValue })
                Assert.That(type.GetMethod(name)!.Invoke(null, [value, 0L, 0L]), Is.EqualTo(native(value, 0, 0)), $"{name}({value:X})");
        }
    }

    private static System.Reflection.MethodInfo[] Compile(MethodAnalysisContext context, MethodAnalysisContext? target = null)
    {
        var assembly = new AssemblyDefinition("LiveReads" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Reads.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Reads", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        if (target != null)
        {
            var callee = Definition(target); owner.Methods.Add(callee); target.PutExtraData("AsmResolverMethod", callee);
            callee.CilMethodBody = new CilMethodBody();
            if (target.IsVoid)
            {
                var count = new FieldDefinition("Count", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Int32); owner.Fields.Add(count);
                var body = callee.CilMethodBody.Instructions;
                body.Add(CilOpCodes.Ldsfld, count); body.Add(CilOpCodes.Ldc_I4_1); body.Add(CilOpCodes.Add); body.Add(CilOpCodes.Stsfld, count);
            }
            else callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            callee.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var method = Definition(context); owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var root = System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Reads.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Reads.dll", new System.IO.MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("LiveReadSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(System.IO.Path.Combine(root, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new System.IO.MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        return new[] { bytes, output.ToArray() }.Select(image => System.Reflection.Assembly.Load(image).GetType("Tests.Reads")!.GetMethod("Run")!).ToArray();
    }

    private static MethodDefinition Definition(MethodAnalysisContext context) => new(context.Name,
        IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
        MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), context.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature()).ToArray()));
    private static ApplicationAnalysisContext App()
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); return app;
    }
    private static MethodAnalysisContext Context(ApplicationAnalysisContext app, TypeAnalysisContext result, TypeAnalysisContext[] parameters)
        => new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", result, System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, parameters);
    private static LocalVariable Local(string name, string register, TypeAnalysisContext type) => new(name, new Register(null, register), type);
    private static Immediate Imm(long value) => new(value);
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native comparison requires x64 Windows or Linux");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Store(byte* first, byte* other, long value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Loop(long value, long count);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Constant();
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Compare(long value, long unused, long third);
}
