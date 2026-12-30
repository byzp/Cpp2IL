using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class StreamedScalarStackStorageTests
{
    [TestCase(9)]
    [TestCase(12)]
    [TestCase(13)]
    public void ExactNativeByteExtentsAreRegisteredBeforeStreamingAndKeepTheirBitsInCSharp(int size)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("ScalarStream", new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        var program = Program(size);
        var first = RawMethod(app, owner, "Run", program); var second = RawMethod(app, owner, "Again", program);
        owner.Methods.Add(first); owner.Methods.Add(second);
        var directory = Path.Combine(Path.GetTempPath(), "Cpp2ILScalarStream" + Guid.NewGuid().ToString("N"));
        try
        {
            new Output().DoOutput(app, directory);
            var binary = File.ReadAllBytes(Path.Combine(directory, "ScalarStream.dll"));
            var module = ModuleDefinition.FromBytes(binary);
            var storage = module.TopLevelTypes.Single(type => type.Name!.ToString().StartsWith("NativeScalarStackBytes_"));
            Assert.That(storage.ClassLayout!.ClassSize, Is.EqualTo(size));
            Assert.That(storage.ClassLayout.PackingSize, Is.EqualTo(1));
            Assert.That(first.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo("Recovered"));
            Assert.That(second.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo("Recovered"));
            var rebuilt = NativeScalarStackStorageTests.Recompile(binary);
            using var cpu = new X86PointerMemoryTests.NativeProgram(program);
            var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
            var loaders = new List<AssemblyLoadContext>();
            try
            {
                var methods = new[] { binary, rebuilt }.SelectMany(bytes =>
                {
                    var loader = new AssemblyLoadContext("ScalarStream" + Guid.NewGuid().ToString("N"), true); loaders.Add(loader);
                    var type = loader.LoadFromStream(new MemoryStream(bytes)).GetType("Tests.Calls")!;
                    return new[] { "Run", "Again" }.Select(name => (NativeCall)type.GetMethod(name)!.CreateDelegate(typeof(NativeCall))).ToArray();
                }).ToArray();
                long[] values = [0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdefL];
                var shift = (size - 8) * 8; var mask = (1UL << shift) - 1;
                foreach (var x in values) foreach (var y in values)
                {
                    var expected = unchecked((long)(((ulong)y & mask) | ((ulong)x << shift)));
                    Assert.That(native(null, x, y), Is.EqualTo(expected));
                    foreach (var run in methods) Assert.That(run(null, x, y), Is.EqualTo(expected));
                }
            }
            finally { foreach (var loader in loaders) loader.Unload(); }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PreparationRestoresAnalysisStateIncludingWhenNativeStackBindingFails(bool failure)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var program = failure ? Convert.FromHexString("4883EC28488D4C2408488B04D14883C428C3") : Program(12);
        var method = RawMethod(app, app.SystemTypes.SystemObjectType, "Run", program);
        var converted = new List<Instruction> { new(0, OpCode.Return) };
        var graph = new ISILControlFlowGraph(converted); var dominators = new DominatorInfo(graph);
        var parameters = new List<IOperand> { new Immediate(123) }; var warnings = new List<string> { "existing warning" };
        var sizes = new Dictionary<string, int> { ["existing"] = 17 };
        var buffers = new Dictionary<string, TypeAnalysisContext> { ["existing"] = app.SystemTypes.SystemInt64Type };
        var stackAccesses = new Dictionary<string, List<StackOffset>> { ["existing"] = [new StackOffset(8) { WidthBits = 64 }] };
        method.ConvertedIsil = converted; method.ControlFlowGraph = graph; method.DominatorInfo = dominators;
        method.ParameterOperands = parameters; method.AnalysisWarnings = warnings;
        method.PutExtraData(NativeScalarStackStorage.SizesKey, sizes); method.PutExtraData(NativeStackReturnBuffers.TypesKey, buffers);
        method.PutExtraData(StackAnalyzer.StackSlotAccessesKey, stackAccesses);
        if (failure) Assert.That(() => NativeScalarStackStorage.CollectSizes(method), Throws.TypeOf<DecompilerException>().With.Message.Contains("indexed"));
        else Assert.That(NativeScalarStackStorage.CollectSizes(method), Is.EqualTo(new[] { 12 }));
        Assert.That(method.ConvertedIsil, Is.SameAs(converted)); Assert.That(method.ControlFlowGraph, Is.SameAs(graph));
        Assert.That(method.DominatorInfo, Is.SameAs(dominators)); Assert.That(method.ParameterOperands, Is.SameAs(parameters));
        Assert.That(method.AnalysisWarnings, Is.SameAs(warnings)); Assert.That(warnings, Is.EqualTo(new[] { "existing warning" }));
        Assert.That(method.GetExtraData<Dictionary<string, int>>(NativeScalarStackStorage.SizesKey), Is.SameAs(sizes));
        Assert.That(method.GetExtraData<Dictionary<string, TypeAnalysisContext>>(NativeStackReturnBuffers.TypesKey), Is.SameAs(buffers));
        Assert.That(method.GetExtraData<Dictionary<string, List<StackOffset>>>(StackAnalyzer.StackSlotAccessesKey), Is.SameAs(stackAccesses));
    }

    [Test]
    public void AnUnpreparedExtentCannotAddATypedefDuringStreaming()
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var module = app.AssembliesByName["Assembly-CSharp"].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!.ManifestModule!;
        NativeScalarStackTypes.Prepare(app, _ => false);
        var count = module.TopLevelTypes.Count;
        Assert.That(() => NativeScalarStackTypes.Get(module, 12), Throws.TypeOf<DecompilerException>().With.Message.Contains("not prepared"));
        Assert.That(module.TopLevelTypes.Count, Is.EqualTo(count));
    }

    private static byte[] Program(int size) => Convert.FromHexString("4883EC284C8944240848895424" + (size).ToString("X2") + "488B4424084883C428C3");
    private static NativeMethod RawMethod(ApplicationAnalysisContext app, TypeAnalysisContext owner, string name, byte[] bytes) => new(owner, name,
        app.SystemTypes.SystemInt64Type, [new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType), app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type])
        { RawBytes = new BinarySlice(bytes) };
    private sealed class NativeMethod(TypeAnalysisContext owner, string name, TypeAnalysisContext result, TypeAnalysisContext[] parameters)
        : InjectedMethodAnalysisContext(owner, name, result, MethodAttributes.Public | MethodAttributes.Static, parameters)
    {
        public override ulong UnderlyingPointer => 0x1000;
    }
    private sealed class Output : AsmResolverDllOutputFormatIlRecovery
    {
        protected override List<AssemblyDefinition> PrepareAssemblies(ApplicationAnalysisContext app) =>
            base.PrepareAssemblies(app).Where(assembly => assembly.Name == "ScalarStream").ToList();
        protected override void FillMethodBody(AsmResolver.DotNet.MethodDefinition definition, MethodAnalysisContext context)
        {
            var count = definition.DeclaringModule!.TopLevelTypes.Count;
            base.FillMethodBody(definition, context);
            Assert.That(definition.DeclaringModule.TopLevelTypes.Count, Is.EqualTo(count), "Body filling must not introduce a late storage typedef");
        }
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeCall(byte* pointer, long x, long y);
}
