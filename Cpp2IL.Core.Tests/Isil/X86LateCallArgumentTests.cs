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
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86LateCallArgumentTests
{
    [Test]
    public void LateSignatureResolutionKeepsFloatingInputsConstantsAndReferenceWrites()
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var output = new ByRefTypeAnalysisContext(app.SystemTypes.SystemSingleType);
        var count = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var target = Context(app, "Target", [output, app.SystemTypes.SystemSingleType, app.SystemTypes.SystemInt32Type, count]);
        var targetBytes = Hex("f3 0f 11 09 45 01 01 c3");
        Start(target, targetBytes, 64); Finish(target);
        var callerBytes = Hex("48 83 ec 28 4d 89 c1 49 c7 c0 07 00 00 00 e8 2d 00 00 00 48 83 c4 28 c3");
        var caller = Context(app, "Run", [output, app.SystemTypes.SystemSingleType, count]);
        // The native target is intentionally unavailable until after SSA copies
        // and constants have replaced the guessed register arguments.
        Start(caller, callerBytes, 0);
        SsaSimplifier.Run(caller);
        var call = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
        Assert.That(call.NativeArgumentRegisters, Is.Not.Null);
        Assert.That(call.Operands[4], Is.TypeOf<Immediate>(), string.Join(Environment.NewLine, caller.ControlFlowGraph.Instructions));
        Assert.That(((Immediate)call.Operands[4]).Value, Is.EqualTo(7));
        app.MethodsByAddress[64] = [target];
        try { Finish(caller); }
        finally { app.MethodsByAddress.Remove(64); }

        var assembly = new AssemblyDefinition("LateArguments" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("LateArguments.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var targetDefinition = Definition(target); owner.Methods.Add(targetDefinition); target.PutExtraData("AsmResolverMethod", targetDefinition);
        IlGenerator.GenerateIl(target, targetDefinition);
        var callerDefinition = Definition(caller); owner.Methods.Add(callerDefinition); IlGenerator.GenerateIl(caller, callerDefinition);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(target.AnalysisWarnings, Is.Empty); Assert.That(caller.AnalysisWarnings, Is.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream);
        var binary = stream.ToArray();
        // SysV: RDI=output, XMM0=value, RSI=count. Forward to Windows slots.
        var bridge = Hex("0f 28 c8 49 89 f0 48 89 f9 e9 32 00 00 00");
        var code = bridge.Concat(Pad(bridge.Length)).Concat(callerBytes).Concat(Pad(callerBytes.Length)).Concat(targetBytes).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.CodeAddress);
        foreach (var image in new[] { binary, Recompile(binary) })
        {
            var run = Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var bits in new[] { 0, int.MinValue, 1, 0x7f800000, unchecked((int)0xff800000), 0x7fc01234, 0x3f800000 })
            foreach (var initial in new[] { 0, -1, int.MaxValue })
            {
                var value = BitConverter.Int32BitsToSingle(bits); var nativeOutput = -123f; var nativeCount = initial;
                native(ref nativeOutput, value, ref nativeCount);
                object[] arguments = [-123f, value, initial]; run.Invoke(null, arguments);
                Assert.That(BitConverter.SingleToInt32Bits((float)arguments[0]), Is.EqualTo(BitConverter.SingleToInt32Bits(nativeOutput)));
                Assert.That(BitConverter.SingleToInt32Bits((float)arguments[0]), Is.EqualTo(bits));
                Assert.That(arguments[2], Is.EqualTo(nativeCount));
                Assert.That(arguments[2], Is.EqualTo(unchecked(initial + 7)));
            }
        }
    }

    [TestCase("reordered")]
    [TestCase("missing")]
    [TestCase("extra")]
    public void IncompleteOrReorderedNativeIdentitiesCannotProveAnArgumentLayout(string invalid)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var target = Context(app, "Target", [app.SystemTypes.SystemSingleType]);
        var call = new Instruction(0, OpCode.CallVoid, target);
        var resolver = new X64CallingConventionResolver(); resolver.AddUnmanagedArguments(call, app, 64);
        for (var index = 1; index < call.Operands.Count; index++) call.SetOperand(index, new Immediate(123));
        if (invalid == "reordered") call.NativeArgumentRegisters!.Reverse();
        else if (invalid == "missing") call.NativeArgumentRegisters!.RemoveAt(0);
        else call.NativeArgumentRegisters!.Add("rax");
        var before = call.Operands.ToArray();
        Assert.That(resolver.HasRawArgumentLayout(call, app), Is.False);
        resolver.RemapRawArguments(call, target);
        Assert.That(call.Operands.ToArray(), Is.EqualTo(before));
        var caller = Context(app, "Run", []);
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]);
        Assert.That(() => CallArgumentTrimmer.Run(caller), Throws.TypeOf<DecompilerException>());
        Assert.That(call.Operands.ToArray(), Is.EqualTo(before));
    }

    private static void Start(MethodAnalysisContext context, byte[] bytes, ulong address)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var native = new List<Native.Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) native.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, native));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context);
    }

    private static void Finish(MethodAnalysisContext context)
    {
        IntegerSliceRecovery.Run(context.ControlFlowGraph!); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); CallResultRecovery.Run(context); IntegerCallArgumentRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); SsaForm.Remove(context);
        CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
    }

    private static InjectedMethodAnalysisContext Context(ApplicationAnalysisContext app, string name, TypeAnalysisContext[] parameters)
        => new(app.SystemTypes.SystemObjectType, name, app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, parameters);
    private static MethodDefinition Definition(MethodAnalysisContext context)
        => new(context.Name, IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), context.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature()).ToArray()));
    private static byte[] Recompile(byte[] binary)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("LateArguments.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("LateArguments.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("LateArgumentsSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source); return output.ToArray();
    }
    private static IEnumerable<byte> Pad(int length) => Enumerable.Repeat((byte)0x90, 64 - length);
    private static byte[] Hex(string text) => Convert.FromHexString(text.Replace(" ", ""));
    private delegate void NativeCall(ref float output, float value, ref int count);
}
