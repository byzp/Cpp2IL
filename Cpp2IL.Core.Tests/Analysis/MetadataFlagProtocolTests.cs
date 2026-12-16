using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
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
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class MetadataFlagProtocolTests
{
    private const ulong Flag = 0x1000;
    private const ulong Initializer = 0x200;

    [TestCase(1, "48 89 cb")]
    [TestCase(2, "48 89 cb")]
    [TestCase(4, "90 48 8d 19")]
    public void FindsSharedStorageAcrossSavedParametersAndRepeatedInitializationGroups(int groups, string save)
    {
        var (bytes, length) = Program(groups, save);
        var native = Decode(bytes[..length]);
        var before = native.ToArray();
        Assert.That(MetadataInitializationFlagRecovery.Find(native, Initializer), Is.EqualTo(Flag));
        Assert.That(native, Is.EqualTo(before), "storage discovery preserves every original instruction");
        var app = TestGameLoader.LoadSimple2019Game();
        MetadataInitializationFlagRecovery.Install(app, [Flag]);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Static, [app.SystemTypes.SystemInt64Type]);
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
        var calls = context.ControlFlowGraph.Instructions.Where(instruction => instruction.IsCall).ToArray();
        var fences = context.ControlFlowGraph.Instructions.Where(instruction => instruction.OpCode is OpCode.AtomicOr or OpCode.MemoryBarrier).ToArray();
        var instructions = context.ControlFlowGraph.Instructions.ToArray();
        MetadataInitializationFlagRecovery.Resolve(context);
        Assert.That(context.ControlFlowGraph.Instructions, Is.EqualTo(instructions));
        Assert.That(context.ControlFlowGraph.Instructions.Where(instruction => instruction.IsCall), Is.EqualTo(calls));
        Assert.That(context.ControlFlowGraph.Instructions.Where(instruction => instruction.OpCode is OpCode.AtomicOr or OpCode.MemoryBarrier), Is.EqualTo(fences));
        Assert.That(calls.Length, Is.EqualTo(groups));
        Assert.That(fences.Length, Is.EqualTo(groups));
        var fields = context.ControlFlowGraph.Instructions.SelectMany(instruction => instruction.Operands).OfType<FieldReference>().ToArray();
        Assert.That(fields.Length, Is.EqualTo(2));
        Assert.That(fields[0].Field, Is.SameAs(fields[1].Field));
    }

    [TestCase("48 01 cb")]
    [TestCase("48 31 db")]
    [TestCase("f9")]
    [TestCase("9f 48 89 cb")]
    [TestCase("65 48 8b 19")]
    public void InterveningFlagChangesReadsAndSegmentLoadsStayUnproven(string save)
    {
        var (bytes, length) = Program(1, save);
        Assert.That(MetadataInitializationFlagRecovery.Find(Decode(bytes[..length]), Initializer), Is.Zero);
    }

    [TestCase("first fence")]
    [TestCase("last fence")]
    [TestCase("wrong initializer")]
    [TestCase("HLE")]
    public void EveryGroupMustHaveItsOwnCanonicalCallAndFullFence(string change)
    {
        var (bytes, length) = Program(2, "48 89 cb");
        var body = Decode(bytes[..length]);
        var calls = body.Select((instruction, index) => (instruction, index)).Where(pair => pair.instruction.Mnemonic == Native.Mnemonic.Call).ToArray();
        var fences = body.Select((instruction, index) => (instruction, index)).Where(pair => pair.instruction.HasLockPrefix).ToArray();
        if (change == "wrong initializer") body[calls[1].index] = Native.Instruction.CreateBranch(Native.Code.Call_rel32_64, Initializer + 1);
        else if (change == "HLE") { var fence = body[fences[1].index]; fence.HasXacquirePrefix = true; body[fences[1].index] = fence; }
        else body[fences[change == "first fence" ? 0 : 1].index] = Native.Instruction.Create(Native.Code.Nopd);
        Assert.That(MetadataInitializationFlagRecovery.Find(body, Initializer), Is.Zero);
    }

    [TestCase("48 89 cb")]
    [TestCase("90 48 8d 19")]
    public void SavedArgumentsGuardPublicationAndCallEffectsMatchNativeCilAndUnchangedCSharp(string save)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var (program, length) = Program(1, save);
        var nativeBody = Decode(program[..length]);
        var app = TestGameLoader.LoadSimple2019Game();
        Assert.That(MetadataInitializationFlagRecovery.Find(nativeBody, Initializer), Is.EqualTo(Flag));
        MetadataInitializationFlagRecovery.Install(app, [Flag]);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var state = app.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var assembly = new AssemblyDefinition("MetadataGuard" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.BeforeFieldInit,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var count = new FieldDefinition("Count", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Int32); owner.Fields.Add(count);
        var targetDefinition = new MethodDefinition("Touch", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.IntPtr])); owner.Methods.Add(targetDefinition);
        targetDefinition.CilMethodBody = new CilMethodBody();
        var il = targetDefinition.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count); il.Add(CilOpCodes.Ret);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Touch", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemIntPtrType]);
        target.PutExtraData("AsmResolverMethod", targetDefinition);
        app.MethodsByAddress[Initializer] = [target];
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt64Type])
        { ParameterOperands = [new Register(null, "rcx")] };
        context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, nativeBody));
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); CallResultRecovery.Run(context); LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
        Assert.That(context.ControlFlowGraph.Instructions.Count(instruction => instruction.OpCode == OpCode.MemoryBarrier), Is.EqualTo(1));
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.ConditionalJump), Is.True);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Int64])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var definitions = new[] { state, assembly };
        var binaries = definitions.Select(MetadataInitializationFlagRecoveryTests.Serialize).ToArray();
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile(definitions, binaries);
        foreach (var images in new[] { binaries, recompiled })
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(program, writableDataSize: 64);
            var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
            var loader = new AssemblyLoadContext("Guard" + Guid.NewGuid().ToString("N"), true);
            var loadedState = loader.LoadFromStream(new MemoryStream(images[0]));
            loader.Resolving += (_, name) => name.Name == loadedState.GetName().Name ? loadedState : null;
            var caller = loader.LoadFromStream(new MemoryStream(images[1])).GetType(owner.FullName)!;
            foreach (var value in new[] { 0L, 7L, -1L, long.MinValue, long.MaxValue })
            {
                Assert.That(caller.GetMethod("Run")!.Invoke(null, [value]), Is.EqualTo(native(value)));
                Assert.That(caller.GetField("Count")!.GetValue(null), Is.EqualTo(Marshal.ReadInt32(cpu.CodeAddress + (int)Flag + 16)));
                Assert.That(Marshal.ReadByte(cpu.CodeAddress + (int)Flag), Is.EqualTo(1));
                Assert.That(caller.GetField("Count")!.GetValue(null), Is.EqualTo(1), "the published guard skips later initialization calls");
            }
            loader.Unload();
        }
        app.MethodsByAddress.Remove(Initializer);
    }

    private static (byte[] Bytes, int CallerLength) Program(int groups, string save)
    {
        var bytes = new List<byte>();
        void Emit(string hex) => bytes.AddRange(Convert.FromHexString(hex.Replace(" ", "")));
        void Rip(string prefix, ulong address, string suffix = "")
        {
            var start = bytes.Count; Emit(prefix); var length = bytes.Count - start + 4 + suffix.Replace(" ", "").Length / 2;
            bytes.AddRange(BitConverter.GetBytes(unchecked((int)(address - (ulong)(start + length))))); Emit(suffix);
        }
        Emit("53 48 83 ec 20"); Rip("80 3d", Flag, "00"); Emit(save);
        Emit("75 00"); var bypass = bytes.Count - 1;
        for (var group = 0; group < groups; group++)
        {
            Rip("48 8d 0d", Flag + 16 + (ulong)group * 8);
            Rip("e8", Initializer); Emit("f0 83 0c 24 00");
        }
        Rip("c6 05", Flag, "01"); bytes[bypass] = checked((byte)(bytes.Count - bypass - 1));
        Emit("48 89 d8 48 83 c4 20 5b c3"); var length = bytes.Count;
        while (bytes.Count < (int)Initializer) bytes.Add(0x90);
        Emit("ff 01 c3");
        return (bytes.ToArray(), length);
    }
    private static List<Native.Instruction> Decode(byte[] bytes)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        var body = new List<Native.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeCall(long value);
}
