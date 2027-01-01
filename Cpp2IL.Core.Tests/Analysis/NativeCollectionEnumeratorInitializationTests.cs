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
using LibCpp2IL.BinaryStructures;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using NativeDecoder = Iced.Intel.Decoder;
using NativeReader = Iced.Intel.ByteArrayCodeReader;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeCollectionEnumeratorInitializationTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false, false, false)]
    [TestCase(false, false, true, false)]
    [TestCase(false, true, true, false)]
    [TestCase(true, false, false, false)]
    [TestCase(true, false, true, false)]
    [TestCase(true, true, true, false)]
    [TestCase(true, false, true, true)]
    [TestCase(true, true, true, true)]
    [TestCase(true, false, true, false, true)]
    [TestCase(true, false, true, true, true)]
    public void CompleteInitializationPreservesNativeStateAndUnchangedCSharp(bool dictionary, bool resolved, bool split, bool scalarKey, bool wordZeros = false)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var fixture = Fixture(dictionary, resolved, split, scalarKey);
        if (wordZeros) AddWordZeros(fixture);
        Assert.That(NativeCollectionEnumeratorInitialization.Run(fixture.Context, _ => fixture.Plan), Is.True);
        Assert.That(fixture.Read.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Count(instruction => instruction.IsCall), Is.EqualTo(1));
        var assembly = new AssemblyDefinition("EnumeratorInit" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("EnumeratorInit.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(fixture.Plan.Enumerator.ToTypeSignature(), [fixture.Plan.Collection.ToTypeSignature()]));
        owner.Methods.Add(emitted);
        IlGenerator.GenerateIlDirect(fixture.Context, emitted);
        Assert.That(fixture.Context.AnalysisWarnings, Is.Empty);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var original = Relocate(dictionary, out _, out _);
        using var cpu = new X86PointerMemoryTests.NativeProgram(original.Concat(new byte[] { 0x0f, 0x0b }).ToArray(), writableDataSize: 1024 * 1024);
        var native = Marshal.GetDelegateForFunctionPointer<NativeGetEnumerator>(cpu.Address);
        var source = Marshal.AllocHGlobal(64); var destination = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var binary in new[] { image, Recompile(image) })
            {
                var run = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
                var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]));
                Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
                foreach (var seed in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
                foreach (var count in new[] { 0, 1, 3 })
                foreach (var incremental in new[] { false, true })
                {
                    object collection;
                    if (scalarKey)
                    {
                        var values = new Dictionary<int, object>();
                        for (var index = 0; index < count; index++) values.Add(index, new object());
                        collection = values;
                    }
                    else if (dictionary)
                    {
                        var values = new Dictionary<object, object>();
                        for (var index = 0; index < count; index++) values.Add(new object(), new object());
                        collection = values;
                    }
                    else collection = Enumerable.Range(0, count).Select(_ => new object()).ToList();
                    var flags = BindingFlags.Instance | BindingFlags.NonPublic;
                    var version = collection.GetType().GetField("_version", flags)!;
                    version.SetValue(collection, version.FieldType == typeof(uint) ? (object)unchecked((uint)seed) : seed);
                    var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 31 + 7)).ToArray();
                    Marshal.Copy(before, 0, source, before.Length); Marshal.Copy(before, 0, destination, before.Length);
                    Marshal.WriteInt32(source, fixture.Plan.CollectionVersion.Offset, seed);
                    Marshal.WriteInt32(cpu.CodeAddress + 4096, incremental ? 1 : 0);
                    var card = ((ulong)destination.ToInt64() >> 12) & 0x1fffff;
                    var word = cpu.CodeAddress + 4104 + (int)(card >> 6) * 8;
                    Marshal.WriteInt64(word, 0);
                    Assert.That(native(destination, source), Is.EqualTo(destination));
                    var actual = run.Invoke(null, [collection])!;
                    var enumType = actual.GetType();
                    Assert.That(enumType.GetField(dictionary ? "_dictionary" : "_list", flags)!.GetValue(actual), Is.SameAs(collection));
                    Assert.That(Marshal.ReadIntPtr(destination), Is.EqualTo(source));
                    Assert.That(enumType.GetField("_index", flags)!.GetValue(actual), Is.EqualTo(Marshal.ReadInt32(destination, fixture.Plan.Index.Offset)));
                    Assert.That(unchecked((int)Convert.ToInt64(enumType.GetField("_version", flags)!.GetValue(actual))),
                        Is.EqualTo(Marshal.ReadInt32(destination, fixture.Plan.Version.Offset)));
                    var current = enumType.GetField("_current", flags)!.GetValue(actual);
                    if (dictionary)
                    {
                        Assert.That(current!.GetType().GetProperty("Key")!.GetValue(current), scalarKey ? Is.EqualTo(0) : Is.Null);
                        Assert.That(current.GetType().GetProperty("Value")!.GetValue(current), Is.Null);
                        Assert.That(enumType.GetField("_getEnumeratorRetType", flags)!.GetValue(actual), Is.EqualTo(Marshal.ReadInt32(destination, 32)));
                    }
                    else Assert.That(current, Is.Null);
                    var expected = (byte[])before.Clone();
                    Array.Clear(expected, 0, dictionary ? 40 : 24);
                    BitConverter.GetBytes(source.ToInt64()).CopyTo(expected, 0);
                    BitConverter.GetBytes(seed).CopyTo(expected, fixture.Plan.Version.Offset);
                    if (dictionary) BitConverter.GetBytes(2).CopyTo(expected, 32);
                    var result = new byte[64]; Marshal.Copy(destination, result, 0, result.Length);
                    Assert.That(result, Is.EqualTo(expected));
                    Assert.That((ulong)Marshal.ReadInt64(word), Is.EqualTo(incremental ? 1UL << (int)(card & 63) : 0UL));
                    if (scalarKey) ((Dictionary<int, object>)collection).Add(100, new object());
                    else if (dictionary) ((Dictionary<object, object>)collection).Add(new object(), new object());
                    else ((List<object>)collection).Add(new object());
                    var invalidated = Assert.Throws<TargetInvocationException>(() => enumType.GetMethod("MoveNext")!.Invoke(actual, null));
                    Assert.That(invalidated!.InnerException, Is.TypeOf<InvalidOperationException>());
                    GC.KeepAlive(collection);
                }
            }
        }
        finally { Marshal.FreeHGlobal(source); Marshal.FreeHGlobal(destination); }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void CompleteNativeMethodIncludesTheGcRetryLoopAndNullArm(bool dictionary)
    {
        var body = Relocate(dictionary, out var barrier, out var callBytes);
        Assert.That(NativeCollectionEnumeratorInitialization.Match(body, 0x1000, dictionary, barrier, out var target), Is.True);
        Assert.That(target, Is.EqualTo(0x1000UL + (ulong)body.Length));
        for (var index = 0; index < body.Length; index++)
        {
            if (callBytes.Contains(index)) continue; // The caller verifies the resolved exception constructor separately.
            var changed = (byte[])body.Clone(); changed[index] ^= 1;
            Assert.That(NativeCollectionEnumeratorInitialization.Match(changed, 0x1000, dictionary, barrier, out _), Is.False, "native byte " + index);
        }
        Assert.That(NativeCollectionEnumeratorInitialization.Match(body[..^1], 0x1000, dictionary, barrier, out _), Is.False);
        Assert.That(NativeCollectionEnumeratorInitialization.Match(body, 0x1000, dictionary, barrier with { FlagAddress = barrier.FlagAddress + 1 }, out _), Is.False);
        Assert.That(NativeCollectionEnumeratorInitialization.Match(body, 0x1000, dictionary, barrier with { BitmapAddress = barrier.BitmapAddress + 1 }, out _), Is.False);
    }

    [TestCase("missing current")]
    [TestCase("partial current")]
    [TestCase("wrong index")]
    [TestCase("wrong owner")]
    [TestCase("wrong version")]
    [TestCase("escaped version")]
    [TestCase("observed initializer")]
    [TestCase("late reset")]
    [TestCase("intervening fence")]
    [TestCase("intervening call")]
    [TestCase("alternate entry")]
    [TestCase("conditional path")]
    public void UnprovenInitializationAndEffectsCannotBecomeAPublicCall(string reason)
    {
        var fixture = Fixture(false, false, true);
        var body = fixture.Context.ControlFlowGraph!.Instructions.ToList();
        if (reason == "missing current") body.Remove(fixture.Current);
        if (reason == "partial current") { var memory = (MemoryOperand)fixture.Current.Operands[0]; memory.WidthBits = 32; fixture.Current.SetOperand(0, memory); }
        if (reason == "wrong index") fixture.Index.SetOperand(1, new Immediate(1));
        if (reason == "wrong owner") fixture.Owner.SetOperand(1, new LocalVariable("other", new Register(null, "other"), app.SystemTypes.SystemObjectType));
        if (reason == "wrong version") fixture.Version.SetOperand(1, new Immediate(1));
        var observer = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [reason == "observed initializer" ? new ByRefTypeAnalysisContext(fixture.Plan.Enumerator) : app.SystemTypes.SystemInt32Type]);
        if (reason == "escaped version") body.Insert(body.Count - 1, new Instruction(-1, OpCode.CallVoid, observer, fixture.Read.Operands[0]));
        if (reason == "observed initializer") body.Insert(body.IndexOf(fixture.Read), new Instruction(-1, OpCode.CallVoid, observer, new AddressOf(fixture.Local)));
        if (reason == "late reset") body.Insert(body.IndexOf(fixture.Copy), new Instruction(-1, OpCode.Move, fixture.Local, new VectorZeroLiteral()));
        if (reason is "intervening fence" or "intervening call") body.Insert(body.IndexOf(fixture.Read), reason == "intervening fence"
            ? new Instruction(-1, OpCode.MemoryBarrier) : new Instruction(-1, OpCode.CallVoid, observer, new Immediate(0)));
        if (reason == "alternate entry") body.Insert(0, new Instruction(-1, OpCode.ConditionalJump, fixture.Read, new Immediate(1)));
        if (reason == "conditional path") body.Insert(body.IndexOf(fixture.Read), new Instruction(-1, OpCode.ConditionalJump, fixture.Copy, new Immediate(1)));
        for (var index = 0; index < body.Count; index++) body[index].Index = index;
        fixture.Context.ControlFlowGraph = new ISILControlFlowGraph(body);
        Assert.That(NativeCollectionEnumeratorInitialization.Run(fixture.Context, _ => fixture.Plan), Is.False, reason);
        Assert.That(fixture.Read.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase("missing proof")]
    [TestCase("different target")]
    [TestCase("native buffer")]
    [TestCase("raw registers")]
    public void ManagedCallProofCannotBypassAnotherNativeCall(string reason)
    {
        var fixture = Fixture(false, false, true);
        Assert.That(NativeCollectionEnumeratorInitialization.Run(fixture.Context, _ => fixture.Plan), Is.True);
        if (reason == "missing proof") fixture.Read.ManagedCallTarget = null;
        if (reason == "different target") fixture.Read.SetOperand(0, new ConcreteGenericMethodAnalysisContext(
            ((ConcreteGenericMethodAnalysisContext)fixture.Plan.Method).BaseMethodContext, fixture.Plan.Enumerator.GenericArguments, []));
        if (reason == "native buffer") { fixture.Read.AddOperands([new AddressOf(fixture.Local)]); fixture.Read.HasNativeReturnBuffer = true; }
        if (reason == "raw registers") fixture.Read.NativeArgumentRegisters = ["rcx"];
        var module = new ModuleDefinition("Proof.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(fixture.Plan.Enumerator.ToTypeSignature(), [fixture.Plan.Collection.ToTypeSignature()]));
        owner.Methods.Add(emitted);
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIlDirect(fixture.Context, emitted));
    }

    private sealed record Input(InjectedMethodAnalysisContext Context, NativeCollectionEnumeratorInitialization.Initialization Plan,
        LocalVariable Local, Instruction Owner, Instruction Index, Instruction Version, Instruction Current, Instruction Read, Instruction Copy);

    private static void AddWordZeros(Input fixture)
    {
        fixture.Index.SetOperand(0, new MemoryOperand(fixture.Local, addend: 8) { WidthBits = 64 });
        var block = fixture.Context.ControlFlowGraph!.FindBlockByInstruction(fixture.Read)!;
        block.Instructions.Insert(block.Instructions.IndexOf(fixture.Read), new Instruction(-1, OpCode.Move,
            new MemoryOperand(fixture.Local, addend: 32) { WidthBits = 64 }, new Immediate(0)));
    }

    [Test]
    public void OpenGenericInitializationPreservesIdentityMutationAndCollectionThroughCSharp()
    {
        var fixture = Fixture(true, false, true);
        AddWordZeros(fixture);
        var key = new GenericParameterTypeAnalysisContext("TKey", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, fixture.Context);
        var value = new GenericParameterTypeAnalysisContext("TValue", 1, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, fixture.Context);
        fixture.Context.GenericParameters.AddRange([key, value]);
        var type = new GenericInstanceTypeAnalysisContext(fixture.Plan.Enumerator.GenericType, [key, value]);
        var collection = new GenericInstanceTypeAnalysisContext(fixture.Plan.Collection.GenericType, [key, value]);
        fixture.Local.Type = type;
        ((LocalVariable)fixture.Copy.Operands[0]).Type = type;
        ((LocalVariable)fixture.Owner.Operands[1]).Type = collection;
        fixture.Context.Parameters[0].ParameterType = collection;
        fixture.Context.ReturnType = type;
        var context = new OpenGenericSharedMethodAnalysisContext(fixture.Context, 1)
        {
            ControlFlowGraph = fixture.Context.ControlFlowGraph,
            Locals = fixture.Context.Locals,
            ParameterLocals = fixture.Context.ParameterLocals,
        };
        var plan = NativeCollectionEnumeratorInitialization.Layout(type, context);
        Assert.That(plan, Is.Not.Null);
        Assert.That(NativeCollectionEnumeratorInitialization.Run(context, _ => plan), Is.True);
        var assembly = new AssemblyDefinition("OpenEnumerator" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("OpenEnumerator.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(type.ToTypeSignature(), [collection.ToTypeSignature()]));
        emitted.GenericParameters.Add(new GenericParameter("TKey"));
        emitted.GenericParameters.Add(new GenericParameter("TValue"));
        emitted.Signature!.GenericParameterCount = 2;
        emitted.Signature.Attributes |= CallingConventionAttributes.Generic;
        owner.Methods.Add(emitted);
        IlGenerator.GenerateIlDirect(context, emitted);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var binary in new[] { image, Recompile(image) })
        {
            var run = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.MakeGenericMethod(typeof(string), typeof(object));
            var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]));
            Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
            var marker = new object();
            var values = new Dictionary<string, object> { [new string('k', 3)] = marker };
            var actual = (Dictionary<string, object>.Enumerator)run.Invoke(null, [values])!;
            var flags = BindingFlags.Instance | BindingFlags.NonPublic;
            Assert.That(actual.GetType().GetField("_dictionary", flags)!.GetValue(actual), Is.SameAs(values));
            Assert.That(actual.Current.Key, Is.Null);
            Assert.That(actual.Current.Value, Is.Null);
            GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
            Assert.That(actual.MoveNext(), Is.True);
            Assert.That(actual.Current.Key, Is.SameAs(values.Keys.Single()));
            Assert.That(actual.Current.Value, Is.SameAs(marker));
            values.Add("later", new object());
            Assert.Throws<System.InvalidOperationException>(() => actual.MoveNext());
        }
    }

    [TestCase("shared storage")]
    [TestCase("nonzero word")]
    [TestCase("missing final kind")]
    [TestCase("observed storage")]
    public void WordInitializationRequiresCompletePrivateState(string reason)
    {
        var fixture = Fixture(true, false, true);
        AddWordZeros(fixture);
        var graph = fixture.Context.ControlFlowGraph!;
        if (reason == "shared storage") fixture.Local.Register.IsStorage = false;
        if (reason == "nonzero word") fixture.Index.SetOperand(1, new Immediate(1));
        if (reason == "missing final kind")
            foreach (var block in graph.Blocks) block.Instructions.RemoveAll(instruction => instruction is { OpCode: OpCode.Move,
                Operands: [MemoryOperand { Addend: 32, WidthBits: 32 }, Immediate { Value: 2 }] });
        if (reason == "observed storage")
        {
            var block = graph.FindBlockByInstruction(fixture.Read)!;
            block.Instructions.Insert(block.Instructions.IndexOf(fixture.Read), new Instruction(-1, OpCode.Move,
                new LocalVariable("observed", new Register(null, "observed")), new AddressOf(fixture.Local)));
        }
        Assert.That(NativeCollectionEnumeratorInitialization.Run(fixture.Context, _ => fixture.Plan), Is.False);
        Assert.That(fixture.Read.OpCode, Is.EqualTo(OpCode.Move));
    }

    private Input Fixture(bool dictionary, bool resolved, bool split, bool scalarKey = false)
    {
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName(dictionary
            ? "System.Collections.Generic.Dictionary`2+Enumerator" : "System.Collections.Generic.List`1+Enumerator")!;
        var type = new GenericInstanceTypeAnalysisContext(definition, dictionary
            ? [scalarKey ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType] : [app.SystemTypes.SystemObjectType]);
        var plan = NativeCollectionEnumeratorInitialization.Layout(type);
        var debugCollection = app.AssembliesByName["mscorlib"].GetTypeByFullName(dictionary ? "System.Collections.Generic.Dictionary`2" : "System.Collections.Generic.List`1")!;
        Assert.That(plan, Is.Not.Null, type.FullName + "; " + string.Join("; ", type.GenericType.Fields.Select(field => field.Name + ":" + field.FieldType.FullName))
            + "; offsets=" + string.Join("; ", new[] { 0, 8, 12, 16, 32 }.Select(offset => offset + ":" + GenericInstanceFieldLayout.FindFieldAtOffset(type, offset)?.Name))
            + "; methods=" + string.Join("; ", debugCollection.Methods.Where(method => method.Name == "GetEnumerator").Select(method => method.FullNameWithSignature + ":" + method.Attributes + ":" + method.ImplAttributes))
            + "; version=" + GenericInstanceFieldLayout.FindFieldAtOffset(new GenericInstanceTypeAnalysisContext(debugCollection, type.GenericArguments), dictionary ? 44 : 28)?.Name);
        var collection = new LocalVariable("collection", new Register(null, "collection"), plan!.Collection) { ParameterIndex = 0 };
        var local = new LocalVariable("enumerator", new Register(null, "enum") { IsStorage = true }, type);
        var version = new LocalVariable("version", new Register(null, "version"), app.SystemTypes.SystemInt32Type);
        var result = new LocalVariable("result", new Register(null, "result"), type);
        IOperand Field(FieldAnalysisContext field, LocalVariable receiver) => resolved ? new FieldReference(field, receiver, field.Offset)
            : new MemoryOperand(receiver, addend: field.Offset) { WidthBits = ReferenceEquals(field, plan.Current) ? plan.CurrentSize * 8 : ReferenceEquals(field, plan.Owner) ? 64 : 32 };
        var owner = new Instruction(-1, OpCode.Move, Field(plan.Owner, local), collection);
        var index = new Instruction(-1, OpCode.Move, Field(plan.Index, local), new Immediate(0));
        var read = new Instruction(-1, OpCode.Move, version, Field(plan.CollectionVersion, collection));
        var store = new Instruction(-1, OpCode.Move, Field(plan.Version, local), version);
        var current = new Instruction(-1, OpCode.Move, Field(plan.Current, local), dictionary ? new VectorZeroLiteral() : new Immediate(0));
        var copy = new Instruction(-1, OpCode.Move, result, local);
        var body = new List<Instruction> { new(-1, OpCode.Move, local, new VectorZeroLiteral()), owner };
        if (split) body.Add(new(-1, OpCode.Jump, index));
        body.AddRange([index, read, store, current]);
        if (plan.ReturnKind is { } kind) body.Add(new(-1, OpCode.Move, Field(kind, local), new Immediate(2)));
        body.Add(copy); body.Add(new(-1, OpCode.Return, result));
        for (var sequence = 0; sequence < body.Count; sequence++) body[sequence].Index = sequence;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", type,
            MethodAttributes.Public | MethodAttributes.Static, [plan.Collection])
        { ControlFlowGraph = new ISILControlFlowGraph(body), Locals = [collection, local, version, result], ParameterLocals = [collection] };
        return new(context, plan, local, owner, index, store, current, read, copy);
    }

    private static byte[] Relocate(bool dictionary, out WriteBarrierRecovery.BarrierInfo barrier, out HashSet<int> callBytes)
    {
        var body = (byte[])(dictionary ? NativeCollectionEnumeratorInitialization.DictionaryBody : NativeCollectionEnumeratorInitialization.ListBody).Clone();
        var decoder = NativeDecoder.Create(64, new NativeReader(body)); decoder.IP = 0x1000;
        var globals = 0; callBytes = [];
        while (decoder.IP < 0x1000UL + (ulong)body.Length)
        {
            var instruction = decoder.Decode(); var constants = decoder.GetConstantOffsets(instruction);
            var offset = (int)(instruction.IP - 0x1000); var next = (int)(instruction.NextIP - 0x1000);
            if (instruction.IsIPRelativeMemoryOperand)
                BitConverter.GetBytes((++globals == 1 ? 4096 : 4104) - next).CopyTo(body, offset + constants.DisplacementOffset);
            if (instruction.Mnemonic == Iced.Intel.Mnemonic.Call)
            {
                BitConverter.GetBytes(body.Length - next).CopyTo(body, offset + constants.ImmediateOffset);
                for (var index = 0; index < constants.ImmediateSize; index++) callBytes.Add(offset + constants.ImmediateOffset + index);
            }
        }
        barrier = new(0x2000, 0x2008); return body;
    }

    private static byte[] Recompile(byte[] binary)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("EnumeratorInit.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("EnumeratorInit.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        Assert.That(source, Does.Contain(".GetEnumerator()").And.Not.Contain("_list").And.Not.Contain("_dictionary").And.Not.Contain("_version"));
        var compilation = CSharpCompilation.Create("EnumeratorInitSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeGetEnumerator(nint destination, nint collection);
}
