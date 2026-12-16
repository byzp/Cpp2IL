using System;
using System.IO;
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
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeVoidResultTests
{
    private const long NativeResult = 0x1234567890abcdef;

    [TestCase("producer")]
    [TestCase("register")]
    [TestCase("width")]
    public void AnUnprovenReturnSlotCannotBeBoundToTheCall(string change)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target",
            change == "width" ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type, MethodAttributes.Static, []);
        var slot = new LocalVariable("slot", new Register(null, change == "register" ? "rdx" : "rax"));
        var call = new Instruction(0, OpCode.CallVoid, target);
        var unknown = new Instruction(1, OpCode.UnknownValue, slot, new StringLiteral("return register of a void call"))
        { NativeValueProducer = change == "producer" ? new Instruction(3, OpCode.CallVoid, target) : call };
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type, MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([call, unknown, new Instruction(2, OpCode.Return, slot)]) };
        CallResultRecovery.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(unknown.OpCode, Is.EqualTo(OpCode.UnknownValue));
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    public void NativeReturnBitsAreUnknownUntilOverwrittenOrBoundToARealSignature(bool overwritten, bool lateSignature)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native differential tests require an x64 Linux or Windows host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var assembly = new AssemblyDefinition("NativeReturns" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var count = new FieldDefinition("Count", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Int32); owner.Fields.Add(count);
        var targetDefinition = new MethodDefinition("Target", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(lateSignature ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.Void));
        owner.Methods.Add(targetDefinition); targetDefinition.CilMethodBody = new CilMethodBody();
        var il = targetDefinition.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
        if (lateSignature) il.Add(CilOpCodes.Ldc_I8, NativeResult);
        il.Add(CilOpCodes.Ret);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        app.MethodsByAddress[16] = [target];
        var caller = Convert.FromHexString(overwritten ? "E80B000000B82A000000C3" : "E80B000000C3");
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, []) { ParameterOperands = [] };
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(caller));
        var native = new System.Collections.Generic.List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)caller.Length) native.Add(decoder.Decode());
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.UnknownValue), Is.True);
        StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        if (lateSignature)
        {
            target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemInt64Type,
                MethodAttributes.Public | MethodAttributes.Static, []);
            app.MethodsByAddress[16] = [target];
        }
        target.PutExtraData("AsmResolverMethod", targetDefinition);
        MetadataResolver.ResolveAll(context); CallResultRecovery.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64)); owner.Methods.Add(method);
        var pointer = Marshal.AllocHGlobal(8);
        try
        {
            var program = caller.Concat(Enumerable.Repeat((byte)0x90, 16 - caller.Length))
                .Concat(Convert.FromHexString("48B9")).Concat(BitConverter.GetBytes(pointer.ToInt64()))
                .Concat(Convert.FromHexString("FF0148B8")).Concat(BitConverter.GetBytes(NativeResult)).Concat(new byte[] { 0xc3 }).ToArray();
            using var cpu = new X86PointerMemoryTests.NativeProgram(program);
            var runNative = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
            Marshal.WriteInt32(pointer, 0);
            var expected = runNative();
            Assert.That(expected, Is.EqualTo(overwritten ? 42 : NativeResult));
            Assert.That(Marshal.ReadInt32(pointer), Is.EqualTo(1));
            if (!overwritten && !lateSignature)
            {
                Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>().With.Message.Contains("return register of a void call"));
                return;
            }
            Assert.That(context.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.UnknownValue), Is.False,
                "a full dword write ignores the old register, and a real 64-bit signature supplies the return value");
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
            var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
            using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
            var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
            var compilation = CSharpCompilation.Create("NativeReturnSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
                new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var output = new MemoryStream(); var emit = compilation.Emit(output);
            Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
            foreach (var loaded in new[] { Assembly.Load(bytes), Assembly.Load(output.ToArray()) })
            {
                var type = loaded.GetType("Tests.Calls")!;
                Assert.That(type.GetMethod("Run")!.Invoke(null, null), Is.EqualTo(expected));
                Assert.That(type.GetField("Count")!.GetValue(null), Is.EqualTo(1), "the original void call's effects remain");
            }
        }
        finally { Marshal.FreeHGlobal(pointer); }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeCall();
}
