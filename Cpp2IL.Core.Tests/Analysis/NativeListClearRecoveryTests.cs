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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeListClearRecoveryTests
{
    private static readonly byte[] NativeBody = Convert.FromHexString("FF411CC7411800000000C3");
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(true, true, true)]
    public void InlinedClearPreservesNativeStorageAndIteratorInvalidationInUnchangedCSharp(bool beforeMask, bool afterMask, bool resolvedFields)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var fixture = Fixture(beforeMask, afterMask, resolvedFields);
        var clear = Find(fixture.Type);
        Assert.That(clear, Is.Not.Null, string.Join("; ", fixture.Type.GenericType.Fields.Select(field => field.Name + ":" + field.FieldType.FullName + ":" + field.IsStatic))
            + "; value=" + app.SystemTypes.SystemInt32Type.IsValueType + "; token=" + MetadataValueProof.IsClosedClassToken(app.SystemTypes.SystemInt32Type)
            + "; impl=" + fixture.Target.BaseMethodContext.ImplAttributes + "; flags=" + fixture.Target.Attributes
            + "; pointer-size=" + app.Binary.PointerSizeBytes + "; element=" + ReferenceEquals(((SzArrayTypeAnalysisContext)fixture.Type.GenericType.Fields.Single(field => field.Name == "_items").FieldType).ElementType, fixture.Type.GenericType.GenericParameters[0]));
        NativeListClearRecovery.Run(fixture.Context, _ => clear);
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Count(instruction => instruction.IsCall), Is.EqualTo(1));
        Assert.That(fixture.Load.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(fixture.Context.ControlFlowGraph.Instructions.SelectMany(instruction => instruction.Operands).OfType<MemoryOperand>(), Is.Empty);
        var assembly = new AssemblyDefinition("InlineClear" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("InlineClear.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [fixture.Type.ToTypeSignature()])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(fixture.Context, method);
        Assert.That(fixture.Context.AnalysisWarnings, Is.Empty); Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var rebuilt = Recompile(binary);
        using var cpu = new X86PointerMemoryTests.NativeProgram(NativeBody);
        var native = Marshal.GetDelegateForFunctionPointer<NativeClear>(cpu.Address);
        var storage = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var image in new[] { binary, rebuilt })
            {
                var run = (Action<List<int>>)System.Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Action<List<int>>));
                Assert.Throws<NullReferenceException>(() => run(null!));
                foreach (var count in new[] { 0, 1, 4 })
                foreach (var seed in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
                {
                    var list = new List<int>(4); for (var index = 0; index < count; index++) list.Add(unchecked((int)0x87654321) + index);
                    var flags = BindingFlags.NonPublic | BindingFlags.Instance;
                    var version = typeof(List<int>).GetField("_version", flags)!; version.SetValue(list, seed);
                    var items = typeof(List<int>).GetField("_items", flags)!; var originalArray = (int[])items.GetValue(list)!;
                    var originalBits = (int[])originalArray.Clone(); var iterator = list.GetEnumerator();
                    var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 37 + 11)).ToArray();
                    BitConverter.GetBytes(count).CopyTo(before, 0x18); BitConverter.GetBytes(seed).CopyTo(before, 0x1c); Marshal.Copy(before, 0, storage, 64);
                    native(storage); run(list);
                    Assert.That(list.Count, Is.EqualTo(Marshal.ReadInt32(storage, 0x18)));
                    Assert.That(version.GetValue(list), Is.EqualTo(Marshal.ReadInt32(storage, 0x1c)));
                    Assert.That(items.GetValue(list), Is.SameAs(originalArray)); Assert.That(originalArray, Is.EqualTo(originalBits));
                    Assert.Throws<InvalidOperationException>(() => iterator.MoveNext());
                    var expected = (byte[])before.Clone(); BitConverter.GetBytes(0).CopyTo(expected, 0x18); BitConverter.GetBytes(unchecked(seed + 1)).CopyTo(expected, 0x1c);
                    var actual = new byte[64]; Marshal.Copy(storage, actual, 0, 64); Assert.That(actual, Is.EqualTo(expected));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [Test]
    public void OnlyTheCompleteOriginalNativeOperationProvesThePublicMethod()
    {
        Assert.That(NativeListClearRecovery.Match(NativeBody, out var version, out var size), Is.True);
        Assert.That(version, Is.EqualTo(0x1c)); Assert.That(size, Is.EqualTo(0x18));
        for (var index = 0; index < NativeBody.Length; index++)
        {
            var changed = (byte[])NativeBody.Clone(); changed[index] ^= 1;
            Assert.That(NativeListClearRecovery.Match(changed, out _, out _), Is.False, "changed native operation " + index);
        }
        Assert.That(NativeListClearRecovery.Match(NativeBody.AsSpan(0, 10), out _, out _), Is.False);
        var swapped = (byte[])NativeBody.Clone(); (swapped[2], swapped[5]) = (swapped[5], swapped[2]);
        Assert.That(Find(Fixture(false, false, false).Type, swapped), Is.Null, "the actual metadata field roles must match");
    }

    [TestCase("unknown type")]
    [TestCase("reference element")]
    [TestCase("reference-containing value")]
    [TestCase("wide access")]
    [TestCase("wrong receiver")]
    [TestCase("clobbered receiver")]
    [TestCase("wrong increment")]
    [TestCase("wrong count")]
    [TestCase("escaped old version")]
    [TestCase("escaped new version")]
    [TestCase("redefined old version")]
    [TestCase("intervening fence")]
    [TestCase("intervening call")]
    [TestCase("count bypass")]
    public void UnprovenEffectsAndPathsCannotBecomeClear(string reason)
    {
        var fixture = Fixture(false, false, false);
        var body = fixture.Context.ControlFlowGraph!.Instructions.ToList();
        if (reason == "unknown type") fixture.Receiver.Type = null;
        if (reason is "reference element" or "reference-containing value")
        {
            var element = reason == "reference element" ? app.SystemTypes.SystemObjectType
                : new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.KeyValuePair`2")!,
                    [app.SystemTypes.SystemStringType, app.SystemTypes.SystemInt32Type]);
            fixture.Receiver.Type = new GenericInstanceTypeAnalysisContext(fixture.Type.GenericType, [element]);
        }
        if (reason == "wide access") { var memory = (MemoryOperand)fixture.Load.Operands[1]; memory.WidthBits = 64; fixture.Load.SetOperand(1, memory); }
        if (reason == "wrong receiver") fixture.Count.SetOperand(0, Memory(new LocalVariable("other", new Register(null, "other"), fixture.Type), 0x18));
        if (reason == "clobbered receiver") { fixture.Load.SetOperand(0, fixture.Receiver); fixture.Add.SetOperand(1, fixture.Receiver); }
        if (reason == "wrong increment") fixture.Add.SetOperand(2, new Immediate(2));
        if (reason == "wrong count") fixture.Count.SetOperand(1, new Immediate(1));
        if (reason.StartsWith("escaped", StringComparison.Ordinal))
        {
            var observer = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "ObserveVersion", app.SystemTypes.SystemVoidType,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt32Type]);
            body.Insert(body.Count - 1, new Instruction(-1, OpCode.CallVoid, observer,
                reason == "escaped old version" ? fixture.Load.Operands[0] : fixture.Add.Operands[0]));
        }
        if (reason == "redefined old version") body.Insert(0, new Instruction(-1, OpCode.Move, fixture.Load.Operands[0], new Immediate(0)));
        if (reason is "intervening fence" or "intervening call") body.Insert(body.IndexOf(fixture.Count),
            reason == "intervening fence" ? new Instruction(-1, OpCode.MemoryBarrier) : new Instruction(-1, OpCode.CallVoid, fixture.Target, fixture.Receiver));
        if (reason == "count bypass") body.Insert(body.IndexOf(fixture.Count), new Instruction(-1, OpCode.ConditionalJump, body[^1], new Immediate(1)));
        for (var index = 0; index < body.Count; index++) body[index].Index = index;
        fixture.Context.ControlFlowGraph = new ISILControlFlowGraph(body);
        NativeListClearRecovery.Run(fixture.Context, type => Find(type));
        Assert.That(fixture.Load.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(fixture.Count.OpCode, Is.EqualTo(OpCode.Move));
    }

    [Test]
    public void TheOriginalMetadataInitializerAndItsFenceRemainBeforeTheClear()
    {
        var fixture = Fixture(true, true, false); var result = new LocalVariable("metadata", new Register(null, "metadata"));
        var call = new Instruction(-1, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"), result, new Immediate(0x12345678));
        var fence = new Instruction(-1, OpCode.MemoryBarrier);
        var body = new[] { call, fence }.Concat(fixture.Context.ControlFlowGraph!.Instructions).ToList();
        for (var index = 0; index < body.Count; index++) body[index].Index = index;
        fixture.Context.ControlFlowGraph = new ISILControlFlowGraph(body);
        NativeListClearRecovery.Run(fixture.Context, type => Find(type));
        Assert.That(fixture.Load.OpCode, Is.EqualTo(OpCode.CallVoid)); Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(fixture.Context.ControlFlowGraph.Instructions.Take(2), Is.EqualTo(new[] { call, fence }));
    }

    [TestCase("overridable")]
    [TestCase("private")]
    [TestCase("synchronized")]
    [TestCase("pinvoke")]
    public void AnUnprovenManagedMethodContractCannotReplaceTheNativeOperation(string kind)
    {
        var fixture = Fixture(false, false, false); var method = fixture.Target.BaseMethodContext;
        var attributes = method.OverrideAttributes; var implementation = method.OverrideImplAttributes;
        try
        {
            if (kind == "overridable") method.Attributes = (method.Attributes | System.Reflection.MethodAttributes.Virtual) & ~System.Reflection.MethodAttributes.Final;
            if (kind == "private") method.Attributes = (method.Attributes & ~System.Reflection.MethodAttributes.MemberAccessMask) | System.Reflection.MethodAttributes.Private;
            if (kind == "pinvoke") method.Attributes |= System.Reflection.MethodAttributes.PinvokeImpl;
            if (kind == "synchronized") method.ImplAttributes |= MethodImplAttributes.Synchronized;
            Assert.That(Find(fixture.Type), Is.Null);
        }
        finally { method.OverrideAttributes = attributes; method.OverrideImplAttributes = implementation; }
    }

    [Test]
    public void AClosedReferenceFreeValueElementRetainsTheExactConstructedPublicMethod()
    {
        var list = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var pair = new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.KeyValuePair`2")!,
            [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemSingleType]);
        var type = new GenericInstanceTypeAnalysisContext(list, [pair]);
        var clear = Find(type);
        Assert.That(clear, Is.Not.Null);
        Assert.That(((ConcreteGenericMethodAnalysisContext)clear!.Method).TypeGenericParameters.Single(), Is.SameAs(pair));
    }

    [TestCase(0, true)]
    [TestCase(1, true)]
    [TestCase(5, true)]
    [TestCase(6, false)]
    public void EveryDirectWrapperMustLeadToTheCompleteNativeBody(int wrappers, bool expected)
    {
        var fixture = Fixture(false, false, false); var bodies = new Dictionary<ulong, byte[]>();
        for (var index = 0; index < wrappers; index++)
        {
            var bytes = new byte[5]; bytes[0] = 0xe9; BitConverter.GetBytes(0x100 - 5).CopyTo(bytes, 1);
            bodies[0x1000UL + (ulong)index * 0x100] = bytes;
        }
        bodies[0x1000UL + (ulong)wrappers * 0x100] = NativeBody;
        var clear = NativeListClearRecovery.Find(fixture.Type, [(0x1000, fixture.Target)],
            (address, length) => bodies.TryGetValue(address, out var bytes) && bytes.Length >= length ? bytes.Take(length).ToArray() : null);
        Assert.That(clear != null, Is.EqualTo(expected));
    }

    private (InjectedMethodAnalysisContext Context, GenericInstanceTypeAnalysisContext Type, LocalVariable Receiver,
        ConcreteGenericMethodAnalysisContext Target, Instruction Load, Instruction Add, Instruction Count) Fixture(bool beforeMask, bool afterMask, bool resolved)
    {
        var list = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var type = new GenericInstanceTypeAnalysisContext(list, [app.SystemTypes.SystemInt32Type]);
        var target = new ConcreteGenericMethodAnalysisContext(list.Methods.Single(method => method.Name == "Clear" && method.Parameters.Count == 0), type.GenericArguments, []);
        var receiver = new LocalVariable("list", new Register(null, "list"), type) { ParameterIndex = 0 };
        var loaded = new LocalVariable("old", new Register(null, "old")); var before = new LocalVariable("before", new Register(null, "before"));
        var added = new LocalVariable("added", new Register(null, "added")); var after = new LocalVariable("after", new Register(null, "after"));
        IOperand Field(int offset, string name) => resolved
            ? new FieldReference(new ConcreteGenericFieldAnalysisContext(list.Fields.Single(field => field.Name == name), type), receiver, offset) : Memory(receiver, offset);
        var load = new Instruction(0, OpCode.Move, loaded, Field(0x1c, "_version")); var body = new List<Instruction> { load };
        if (beforeMask) body.Add(new Instruction(-1, OpCode.And, before, loaded, new Immediate(uint.MaxValue)));
        var add = new Instruction(-1, OpCode.Add, added, beforeMask ? before : loaded, new Immediate(1)); body.Add(add);
        if (afterMask) body.Add(new Instruction(-1, OpCode.And, after, added, new Immediate(uint.MaxValue)));
        body.Add(new Instruction(-1, OpCode.Move, Field(0x1c, "_version"), afterMask ? after : added));
        var count = new Instruction(-1, OpCode.Move, Field(0x18, "_size"), new Immediate(0)); body.Add(count); body.Add(new Instruction(-1, OpCode.Return));
        for (var index = 0; index < body.Count; index++) body[index].Index = index;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [type])
        { ControlFlowGraph = new ISILControlFlowGraph(body), Locals = [receiver, loaded, before, added, after], ParameterLocals = [receiver] };
        return (context, type, receiver, target, load, add, count);
    }

    private NativeListClearRecovery.Clear? Find(GenericInstanceTypeAnalysisContext type, byte[]? body = null)
    {
        var list = type.GenericType; var target = new ConcreteGenericMethodAnalysisContext(list.Methods.Single(method => method.Name == "Clear" && method.Parameters.Count == 0), type.GenericArguments, []);
        return NativeListClearRecovery.Find(type, [(0x1000, target)], (_, length) => (body ?? NativeBody).Take(length).ToArray());
    }

    private static MemoryOperand Memory(LocalVariable receiver, int offset) => new(receiver, addend: offset) { WidthBits = 32 };

    internal static byte[] Recompile(byte[] binary)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("InlineClear.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("InlineClear.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        Assert.That(source, Does.Contain(".Clear()").And.Not.Contain("_version").And.Not.Contain("_size"));
        var compilation = CSharpCompilation.Create("InlineClearSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeClear(nint storage);
}
