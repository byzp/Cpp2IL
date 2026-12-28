using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Isil;

public class X86IntegerCallArgumentTests
{
    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void ProvenEffectiveAddressBitsReachOrdinaryAndTailCallsWithoutLosingEffects(bool wide, bool tail)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native call comparison requires x64 Windows or Linux");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var target = Context(app, "Target", app.SystemTypes.SystemInt32Type,
            [app.SystemTypes.SystemInt64Type, reference, app.SystemTypes.SystemInt32Type]);
        var targetBytes = Hex("ff 02 44 89 c0 c3"); Lift(target, targetBytes, 64);
        var assembly = new AssemblyDefinition("AddressCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Calls.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var callee = Definition(target); owner.Methods.Add(callee); target.PutExtraData("AsmResolverMethod", callee); IlGenerator.GenerateIl(target, callee);
        var programs = new List<(string Name, int Displacement, byte[] Bytes)>();
        app.MethodsByAddress[64] = [target];
        try
        {
            foreach (var displacement in new[] { int.MinValue, -128, -1, 0, 1, 127, int.MaxValue })
            {
                var name = "Run" + programs.Count;
                var bytes = Hex("45 31 c9 " + (wide ? "4d" : "45") + " 8d 81").Concat(BitConverter.GetBytes(displacement)).ToList();
                var callOffset = bytes.Count; bytes.AddRange(Hex(tail ? "e9 00 00 00 00" : "e8 00 00 00 00 c3"));
                BitConverter.GetBytes(64 - callOffset - 5).CopyTo(CollectionsMarshal.AsSpan(bytes)[(callOffset + 1)..]);
                var context = Context(app, name, app.SystemTypes.SystemInt32Type, [app.SystemTypes.SystemInt64Type, reference]);
                context.RawBytes = new BinarySlice(bytes.ToArray()); Lift(context, bytes.ToArray(), 0);
                var definition = Definition(context); owner.Methods.Add(definition); IlGenerator.GenerateIl(context, definition);
                Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
                Assert.That(context.AnalysisWarnings, Is.Empty);
                programs.Add((name, displacement, bytes.ToArray()));
            }
        }
        finally { app.MethodsByAddress.Remove(64); }
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream);
        var types = Compile(stream.ToArray());
        foreach (var (name, displacement, bytes) in programs)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(bytes.Concat(Enumerable.Repeat((byte)0x90, 64 - bytes.Length)).Concat(targetBytes).ToArray());
            var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
            foreach (var type in types)
            foreach (var value in new long[] { 0, 1, -1, int.MinValue, int.MaxValue, long.MinValue, long.MaxValue, 255, 65536 })
            foreach (var incoming in new long[] { 0, -1, long.MinValue, 0x1234567890abcdef })
            foreach (var initial in new[] { 0, -1, int.MaxValue })
            {
                var expectedCount = initial; var expected = native(value, ref expectedCount, incoming);
                Assert.That(unchecked((int)expected), Is.EqualTo(displacement));
                object[] arguments = [value, initial]; var actual = type.GetMethod(name)!.Invoke(null, arguments);
                Assert.That(actual, Is.EqualTo(unchecked((int)expected)));
                Assert.That(arguments[1], Is.EqualTo(expectedCount));
                Assert.That(expectedCount, Is.EqualTo(unchecked(initial + 1)));
            }
        }
    }

    [TestCase("System.Boolean")]
    [TestCase("System.Byte")]
    [TestCase("System.SByte")]
    [TestCase("System.Int16")]
    [TestCase("System.UInt16")]
    [TestCase("System.Int32")]
    [TestCase("System.UInt32")]
    public void AResolvedCallConsumesOnlyItsArgumentBitsAndKeepsReferenceWrites(string name)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native call comparison requires x64 Windows or Linux");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var result = app.AssembliesByName["mscorlib"].GetTypeByFullName(name)!;
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var target = Context(app, "Target", result, [app.SystemTypes.SystemInt64Type, reference, result]);
        app.MethodsByAddress[32] = [target];
        var width = IntegerSignature.WidthOf(result)!.Value;
        var callerBytes = Hex("48 83 f9 00 41 0f 94 c0").ToList();
        if (width == 16) callerBytes.AddRange(Hex("66 45 0f b6 c0"));
        if (width == 32) callerBytes.AddRange(Hex("45 0f b6 c0"));
        var callOffset = callerBytes.Count;
        callerBytes.AddRange(Hex("e8 00 00 00 00 c3"));
        BitConverter.GetBytes(32 - callOffset - 5).CopyTo(System.Runtime.InteropServices.CollectionsMarshal.AsSpan(callerBytes)[(callOffset + 1)..]);
        var targetBytes = Hex("ff 02 " + (width == 8 ? "41 0f b6 c0" : width == 16 ? "41 0f b7 c0" : "44 89 c0") + " c3");
        Lift(target, targetBytes, 32);
        var context = Context(app, "Run", result, [app.SystemTypes.SystemInt64Type, reference]);
        Lift(context, callerBytes.ToArray(), 0);
        Assert.That(context.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall).Operands[4], Is.TypeOf<LocalVariable>());
        var assembly = new AssemblyDefinition("IntegerCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Calls.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var callee = Definition(target); owner.Methods.Add(callee); target.PutExtraData("AsmResolverMethod", callee);
        IlGenerator.GenerateIl(target, callee);
        var method = Definition(context); owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream);
        var types = Compile(stream.ToArray());
        var code = callerBytes.Concat(Enumerable.Repeat((byte)0x90, 32 - callerBytes.Count)).Concat(targetBytes).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var type in types)
        foreach (var value in new long[] { 0, 1, -1, 255, 65536, int.MinValue, int.MaxValue, long.MinValue, long.MaxValue })
        foreach (var incoming in new long[] { 0, -1, long.MinValue, 0x1234567890abcdef })
        foreach (var initial in new[] { 0, -1, int.MaxValue })
        {
            var expectedCount = initial;
            var expected = native(value, ref expectedCount, incoming);
            object[] arguments = [value, initial];
            var actual = type.GetMethod("Run")!.Invoke(null, arguments);
            Assert.That(actual, Is.EqualTo(Narrow(expected, name)), $"{name} value={value:X} incoming={incoming:X}");
            Assert.That(arguments[1], Is.EqualTo(expectedCount), "the original callee's reference write must remain");
            Assert.That(arguments[1], Is.EqualTo(unchecked(initial + 1)));
        }
    }

    [Test]
    public void AnUnresolvedTargetRetainsAllOfItsNativeArgumentBits()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var argument = new LocalVariable("argument", new Register(null, "r8"));
        var call = new Instruction(0, OpCode.CallVoid, new Immediate(32), argument);
        var context = Context(app, "Run", app.SystemTypes.SystemVoidType, []);
        context.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]);
        Assert.That(IntegerCallArgumentRecovery.Run(context), Is.False);
        Assert.That(call.Operands[1], Is.SameAs(argument));
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.IntegerExtract), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InstanceCallsKeepTheirReceiverAndProjectTheDeclaredArgument(bool returnsValue)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target",
            returnsValue ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemVoidType, MethodAttributes.Public,
            [app.SystemTypes.SystemBooleanType]);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), app.SystemTypes.SystemObjectType);
        var argument = new LocalVariable("argument", new Register(null, "rdx"), app.SystemTypes.SystemInt64Type);
        var value = new LocalVariable("returned", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var call = returnsValue ? new Instruction(0, OpCode.Call, target, value, receiver, argument)
            : new Instruction(0, OpCode.CallVoid, target, receiver, argument);
        var context = Context(app, "Run", app.SystemTypes.SystemVoidType, []);
        context.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]);
        var offset = returnsValue ? 2 : 1;
        Assert.That(IntegerCallArgumentRecovery.Run(context), Is.True);
        Assert.That(call.Operands[offset], Is.SameAs(receiver));
        var extract = context.ControlFlowGraph.Instructions.Single(instruction => instruction.OpCode == OpCode.IntegerExtract);
        Assert.That(extract.Operands[1], Is.SameAs(argument));
        Assert.That(call.Operands[offset + 1], Is.SameAs(extract.Operands[0]));
        Assert.That(IntegerCallArgumentRecovery.Run(context), Is.False);
    }

    [Test]
    public void ACallMemoryOperandIsNotMovedOrDuplicated()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var target = Context(app, "Target", app.SystemTypes.SystemVoidType, [app.SystemTypes.SystemBooleanType]);
        var pointer = new LocalVariable("pointer", new Register(null, "rcx"));
        var memory = new MemoryOperand(pointer) { WidthBits = 8 };
        var call = new Instruction(0, OpCode.CallVoid, target, memory);
        var context = Context(app, "Run", app.SystemTypes.SystemVoidType, []);
        context.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]);
        Assert.That(IntegerCallArgumentRecovery.Run(context), Is.False);
        Assert.That(call.Operands[1], Is.EqualTo(memory));
        Assert.That(context.ControlFlowGraph.Instructions.Count, Is.EqualTo(2));
    }

    [TestCase("System.Int16")]
    [TestCase("System.Int32")]
    [TestCase("System.Int64")]
    public void AnUnwrittenPartOfADeclaredArgumentIsRejected(string name)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var argument = app.AssembliesByName["mscorlib"].GetTypeByFullName(name)!;
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var target = Context(app, "Target", argument, [app.SystemTypes.SystemInt64Type, reference, argument]);
        app.MethodsByAddress[32] = [target];
        var context = Context(app, "Run", argument, [app.SystemTypes.SystemInt64Type, reference]);
        Lift(context, Hex("48 83 f9 00 41 0f 94 c0 e8 13 00 00 00 c3"), 0);
        var module = new ModuleDefinition("Calls.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var callee = Definition(target); owner.Methods.Add(callee); target.PutExtraData("AsmResolverMethod", callee);
        var method = Definition(context); owner.Methods.Add(method);
        Assert.That(() => IlGenerator.GenerateIl(context, method),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("unavailable native register"));
    }

    private static void Lift(MethodAnalysisContext context, byte[] bytes, ulong address)
    {
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var native = new List<Iced.Intel.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) native.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, native));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); CallResultRecovery.Run(context); IntegerCallArgumentRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); DeadCodeEliminator.Run(context);
        var count = context.ControlFlowGraph.Instructions.Count(instruction => instruction.OpCode == OpCode.IntegerExtract);
        Assert.That(IntegerCallArgumentRecovery.Run(context), Is.False, "an existing argument projection is stable");
        Assert.That(context.ControlFlowGraph.Instructions.Count(instruction => instruction.OpCode == OpCode.IntegerExtract), Is.EqualTo(count));
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context);
    }

    private static InjectedMethodAnalysisContext Context(ApplicationAnalysisContext app, string name, TypeAnalysisContext result, TypeAnalysisContext[] parameters)
        => new(app.SystemTypes.SystemObjectType, name, result, MethodAttributes.Public | MethodAttributes.Static, parameters);
    private static MethodDefinition Definition(MethodAnalysisContext context)
        => new(context.Name, IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), context.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature()).ToArray()));

    private static Type[] Compile(byte[] bytes)
    {
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Calls.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Calls.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("IntegerCallSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(path => MetadataReference.CreateFromFile(Path.Combine(root, path))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        return [Assembly.Load(bytes).GetType("Tests.Calls")!, Assembly.Load(output.ToArray()).GetType("Tests.Calls")!];
    }

    private static object Narrow(uint value, string name) => name switch
    {
        "System.Boolean" => (byte)value != 0,
        "System.Byte" => unchecked((byte)value), "System.SByte" => unchecked((sbyte)value),
        "System.Int16" => unchecked((short)value), "System.UInt16" => unchecked((ushort)value),
        "System.Int32" => unchecked((int)value), "System.UInt32" => value,
        _ => throw new ArgumentOutOfRangeException(nameof(name)),
    };
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate uint NativeCall(long value, ref int count, long incoming);
}
