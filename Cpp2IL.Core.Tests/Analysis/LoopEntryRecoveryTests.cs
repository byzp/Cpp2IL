using System;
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
using Cpp2IL.Core.Tests.Isil;

namespace Cpp2IL.Core.Tests.Analysis;

public class LoopEntryRecoveryTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void AnEntryLoopUsesItsIncomingArgumentsThroughCilAndUnchangedCSharp(bool gcd)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native loop comparison requires an x64 Windows or Linux host");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        // The GCD bytes are the complete original GPUInstancer native method.
        var bytes = Convert.FromHexString((gcd
            ? "44 8b ca 8b c1 85 d2 74 0f 99 45 33 c0 41 f7 f9 41 8b c9 e9 e8 ff ff ff c3"
            : "48 85 d2 74 09 48 83 c1 07 48 ff ca eb f2 48 89 c8 c3").Replace(" ", ""));
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new System.Collections.Generic.List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var valueType = gcd ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", valueType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [valueType, valueType]);
        context.RawBytes = new BinarySlice(bytes);
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        context.ParameterOperands = [Reg("rcx"), Reg("rdx"), Reg("r8")];
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
        Assert.That(context.ControlFlowGraph.EntryBlock.Instructions.Any(instruction => instruction.OpCode == OpCode.Move), Is.True,
            "The loop's initial merged values must still be assigned on entry");
        var assembly = new AssemblyDefinition("EntryLoop" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("EntryLoop.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "EntryLoop", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var signatureType = gcd ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Int64;
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(signatureType, [signatureType, signatureType]));
        type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        var runs = new[] { binary, recompiled }.Select(image => System.Reflection.Assembly.Load(image).GetType("Tests.EntryLoop")!.GetMethod("Run")!).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        if (gcd)
        {
            var original = Marshal.GetDelegateForFunctionPointer<Native32>(cpu.Address);
            var recovered = runs.Select(run => (Func<int, int, int>)run.CreateDelegate(typeof(Func<int, int, int>))).ToArray();
            var values = new[] { 0, 1, 2, 3, 7, 63, 64, 127, 128, 32767, int.MaxValue, -1, -2, -9, -32768 };
            foreach (var a in values)
            foreach (var b in values)
            foreach (var run in recovered) Assert.That(run(a, b), Is.EqualTo(original(a, b)), $"GCD({a},{b})");
        }
        else
        {
            var original = Marshal.GetDelegateForFunctionPointer<Native64>(cpu.Address);
            var recovered = runs.Select(run => (Func<long, long, long>)run.CreateDelegate(typeof(Func<long, long, long>))).ToArray();
            foreach (var start in new[] { 0L, 1, -1, long.MinValue, long.MaxValue })
            foreach (var count in Enumerable.Range(0, 13))
            foreach (var run in recovered)
            {
                Assert.That(run(start, count), Is.EqualTo(original(start, count)), $"Entry loop({start},{count})");
                Assert.That(run(start, count), Is.EqualTo(unchecked(start + 7 * count)));
            }
        }
    }

    [Test]
    public void MutableRegisterVersionsDoNotReplaceTheSignatureArgumentBinding()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var argument = new LocalVariable("argument", Reg("rcx"), app.SystemTypes.SystemInt64Type) { ParameterIndex = 0 };
        var current = new LocalVariable("current", new Register(null, "rcx", 1), app.SystemTypes.SystemInt64Type);
        var copy = new Instruction(0, OpCode.Move, current, argument);
        var cfg = new ISILControlFlowGraph([copy, new Instruction(1, OpCode.Return, current)]);
        CopyCoalescer.Run(cfg);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(copy.Operands[0], Is.SameAs(current));
        Assert.That(copy.Operands[1], Is.SameAs(argument));
        Assert.That(current.ParameterIndex, Is.Null);
        Assert.That(argument.ParameterIndex, Is.EqualTo(0));
    }

    private static Register Reg(string name) => new(null, name);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int Native32(int first, int second);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Native64(long first, long second);
}
