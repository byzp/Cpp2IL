using System;
using System.Collections.Generic;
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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReferenceListClearRecoveryTests
{
    private static readonly byte[] NativeBody = Convert.FromHexString("448B4118FF411CC74118000000004585C07E0E488B49104533C933D2E9DF0F0000C3");
    private ApplicationAnalysisContext app = null!;
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, true, false)]
    [TestCase(true, true, true)]
    public void CompleteClearPreservesReferencesAndVersionInNativeCilAndUnchangedCSharp(bool resolved, bool insertCount, bool maskedVersion)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var fixture = Fixture(resolved, insertCount, maskedVersion);
        var clear = Find(fixture.Type);
        Assert.That(clear, Is.Not.Null);
        NativeListClearRecovery.Run(fixture.Context, _ => clear);
        Assert.That(fixture.Load.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Count(instruction => instruction.IsCall), Is.EqualTo(1));
        Assert.That(fixture.Context.ControlFlowGraph.FindBlockByInstruction(fixture.Branch)!.Successors.Count, Is.EqualTo(1));
        var assembly = new AssemblyDefinition("ReferenceClear" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReferenceClear.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [fixture.Type.ToTypeSignature()])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(fixture.Context, method);
        Assert.That(fixture.Context.AnalysisWarnings, Is.Empty); Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeListClearRecoveryTests.Recompile(binary);
        var executable = (byte[])NativeBody.Clone(); BitConverter.GetBytes(1).CopyTo(executable, 29);
        // Relocate only the tail call to a raw pointer-slot clear for native
        // storage comparison. The registered-body proof uses the real target.
        executable = executable.Concat(Convert.FromHexString("4883C12048C701000000004883C10841FFC875F0C3")).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(executable);
        var native = Marshal.GetDelegateForFunctionPointer<NativeClear>(cpu.Address);
        var storage = Marshal.AllocHGlobal(64); var arrayStorage = Marshal.AllocHGlobal(96);
        try
        {
            foreach (var image in new[] { binary, rebuilt })
            {
                var run = (Action<List<object>>)System.Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Action<List<object>>));
                Assert.Throws<NullReferenceException>(() => run(null!));
                foreach (var count in new[] { int.MinValue, -1, 0, 1, 4, 8 })
                foreach (var seed in new[] { 0, -1, int.MinValue, int.MaxValue })
                {
                    var list = new List<object>(8);
                    var items = (object[])typeof(List<object>).GetField("_items", Private)!.GetValue(list)!;
                    var references = Enumerable.Range(0, 8).Select(index => index == 2 ? null! : new object()).ToArray();
                    Array.Copy(references, items, 8);
                    typeof(List<object>).GetField("_size", Private)!.SetValue(list, count);
                    typeof(List<object>).GetField("_version", Private)!.SetValue(list, seed);
                    var iterator = list.GetEnumerator();
                    var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 37 + 11)).ToArray();
                    BitConverter.GetBytes((long)arrayStorage).CopyTo(before, 0x10); BitConverter.GetBytes(count).CopyTo(before, 0x18); BitConverter.GetBytes(seed).CopyTo(before, 0x1c);
                    Marshal.Copy(before, 0, storage, 64);
                    var originalArray = Enumerable.Range(0, 96).Select(index => (byte)(index * 17 + 7)).ToArray(); Marshal.Copy(originalArray, 0, arrayStorage, 96);
                    native(storage); run(list);
                    Assert.That(list.Count, Is.EqualTo(Marshal.ReadInt32(storage, 0x18)));
                    Assert.That(typeof(List<object>).GetField("_version", Private)!.GetValue(list), Is.EqualTo(Marshal.ReadInt32(storage, 0x1c)));
                    Assert.That(typeof(List<object>).GetField("_items", Private)!.GetValue(list), Is.SameAs(items));
                    for (var index = 0; index < items.Length; index++) Assert.That(items[index], Is.SameAs(index < count ? null : references[index]));
                    Assert.Throws<InvalidOperationException>(() => iterator.MoveNext());
                    var expected = (byte[])before.Clone(); BitConverter.GetBytes(0).CopyTo(expected, 0x18); BitConverter.GetBytes(unchecked(seed + 1)).CopyTo(expected, 0x1c);
                    var actual = new byte[64]; Marshal.Copy(storage, actual, 0, 64); Assert.That(actual, Is.EqualTo(expected));
                    var expectedArray = (byte[])originalArray.Clone(); if (count > 0) Array.Clear(expectedArray, 32, count * 8);
                    var actualArray = new byte[96]; Marshal.Copy(arrayStorage, actualArray, 0, 96); Assert.That(actualArray, Is.EqualTo(expectedArray));
                }
                foreach (var count in new[] { 0, 1, 9 })
                foreach (var nullArray in new[] { false, true })
                {
                    List<object> Corrupt()
                    {
                        var list = new List<object>(8);
                        typeof(List<object>).GetField("_size", Private)!.SetValue(list, count);
                        typeof(List<object>).GetField("_version", Private)!.SetValue(list, int.MaxValue);
                        if (nullArray) typeof(List<object>).GetField("_items", Private)!.SetValue(list, null);
                        return list;
                    }
                    var original = Corrupt(); var recovered = Corrupt();
                    Exception? originalFailure = null, recoveredFailure = null;
                    try { original.Clear(); } catch (Exception failure) { originalFailure = failure; }
                    try { run(recovered); } catch (Exception failure) { recoveredFailure = failure; }
                    Assert.That(recoveredFailure?.GetType(), Is.EqualTo(originalFailure?.GetType()));
                    Assert.That(recovered.Count, Is.EqualTo(original.Count));
                    Assert.That(typeof(List<object>).GetField("_version", Private)!.GetValue(recovered), Is.EqualTo(typeof(List<object>).GetField("_version", Private)!.GetValue(original)));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); Marshal.FreeHGlobal(arrayStorage); }
    }

    [Test]
    public void EveryNativeInstructionFieldRoleAndArrayTargetMustMatch()
    {
        Assert.That(NativeListClearRecovery.MatchReference(NativeBody, 0x1000, out var version, out var size, out var items, out var target), Is.True);
        Assert.That((version, size, items, target), Is.EqualTo((0x1c, 0x18, 0x10, 0x2000UL)));
        var type = Fixture(false, false, false).Type;
        Assert.That(Find(type), Is.Not.Null);
        for (var index = 0; index < NativeBody.Length; index++)
        {
            var body = (byte[])NativeBody.Clone(); body[index] ^= 1;
            Assert.That(Find(type, body), Is.Null, "changed native instruction " + index);
        }
        Assert.That(NativeListClearRecovery.MatchReference(NativeBody.AsSpan(0, 33), 0x1000, out _, out _, out _, out _), Is.False);
    }

    [Test]
    public void TheElementIndependentRegisteredReferenceBodyCanProveAnotherClosedReferenceElement()
    {
        var type = new GenericInstanceTypeAnalysisContext(Fixture(false, false, false).Type.GenericType, [app.SystemTypes.SystemStringType]);
        var clear = Find(type);
        Assert.That(clear, Is.Not.Null);
        Assert.That(((ConcreteGenericMethodAnalysisContext)clear!.Method).TypeGenericParameters.Single(), Is.SameAs(app.SystemTypes.SystemStringType));
        var value = new GenericInstanceTypeAnalysisContext(type.GenericType, [app.SystemTypes.SystemInt32Type]);
        Assert.That(Find(value), Is.Null);
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void AZeroHiddenMetadataSlotRequiresRawOrAlreadyRemappedManagedArguments(bool valid, bool remapped)
    {
        var f = Fixture(true, true, true);
        f.ArrayCall.AddOperands([new Immediate(0)]);
        f.ArrayCall.NativeArgumentRegisters = remapped ? null : valid ? ["rcx", "rdx", "r8", "r9"] : ["rdx", "rcx", "r8", "r9"];
        NativeListClearRecovery.Run(f.Context, _ => Find(f.Type));
        Assert.That(f.Load.OpCode, Is.EqualTo(valid ? OpCode.CallVoid : OpCode.IntegerInsert));
    }

    [TestCase("wrong count")]
    [TestCase("wrong version")]
    [TestCase("wrong increment")]
    [TestCase("wrong branch")]
    [TestCase("unsigned predicate")]
    [TestCase("wrong array")]
    [TestCase("wrong clear index")]
    [TestCase("wrong clear length")]
    [TestCase("wrong clear target")]
    [TestCase("hidden call")]
    [TestCase("fence")]
    [TestCase("escaping old count")]
    [TestCase("escaping version")]
    [TestCase("redefined count")]
    [TestCase("arm bypass")]
    [TestCase("receiver clobber")]
    [TestCase("wide count")]
    [TestCase("local storage")]
    [TestCase("nonzero metadata")]
    [TestCase("extra native argument")]
    public void PartialOperationsSideEffectsAndAlternatePathsAreRejected(string reason)
    {
        var f = Fixture(false, false, false); var body = f.Body;
        // The builder resolves instruction targets to blocks. Restore the
        // original target before rebuilding the modified native fixture.
        f.Branch.SetOperand(0, body[^1]);
        if (reason == "wrong count") f.Count.SetOperand(1, new Immediate(1));
        if (reason == "wrong version") f.Version.SetOperand(0, Memory(f.Receiver, 0x18, 32));
        if (reason == "wrong increment") f.Add.SetOperand(2, new Immediate(2));
        if (reason == "wrong branch") f.Branch.SetOperand(0, f.ArrayLoad);
        if (reason == "unsigned predicate") f.Sign.SetOperand(4, new Immediate(1));
        if (reason == "wrong array") f.ArrayLoad.SetOperand(1, Memory(f.Receiver, 0x20, 64));
        if (reason == "wrong clear index") f.ArrayCall.SetOperand(2, new Immediate(1));
        if (reason == "wrong clear length") f.ArrayCall.SetOperand(3, new Immediate(1));
        if (reason == "wrong clear target") f.ArrayCall.SetOperand(0, f.Target);
        if (reason is "hidden call" or "fence") body.Insert(body.IndexOf(f.Count), reason == "fence"
            ? new Instruction(-1, OpCode.MemoryBarrier) : new Instruction(-1, OpCode.CallVoid, f.Target, f.Receiver));
        if (reason.StartsWith("escaping", StringComparison.Ordinal)) body.Insert(body.Count - 1,
            new Instruction(-1, OpCode.Move, Memory(f.Receiver, 0x18, 32), reason == "escaping old count" ? f.Load.Operands[0] : f.Add.Operands[0]));
        if (reason == "redefined count") body.Insert(0, new Instruction(-1, OpCode.Move, f.Load.Operands[0], new Immediate(0)));
        if (reason == "arm bypass") body.Insert(0, new Instruction(-1, OpCode.ConditionalJump, f.ArrayLoad, new Immediate(1)));
        if (reason == "receiver clobber") f.Load.SetOperand(0, f.Receiver);
        if (reason is "wide count" or "local storage")
        { var memory = (MemoryOperand)f.Load.Operands[1]; memory.WidthBits = reason == "wide count" ? 64 : 32; memory.IsLocalStorage = reason == "local storage"; f.Load.SetOperand(1, memory); }
        if (reason is "nonzero metadata" or "extra native argument")
        {
            f.ArrayCall.AddOperands([new Immediate(reason == "nonzero metadata" ? 1 : 0)]);
            f.ArrayCall.NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9"];
            if (reason == "extra native argument") f.ArrayCall.AddOperands([new Immediate(0)]);
        }
        Build(f.Context, body);
        NativeListClearRecovery.Run(f.Context, _ => Find(f.Type));
        Assert.That(f.Load.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(f.ArrayCall.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    private NativeListClearRecovery.Clear? Find(GenericInstanceTypeAnalysisContext type, byte[]? changed = null)
    {
        var array = ArrayClear(); var address = array.UnderlyingPointer - 0x1000;
        var body = changed ?? NativeBody;
        var target = new ConcreteGenericMethodAnalysisContext(type.GenericType.Methods.Single(method => method.Name == "Clear" && method.Parameters.Count == 0), [app.SystemTypes.SystemObjectType], []);
        return NativeListClearRecovery.Find(type, [(address, target)], (_, length) => body.Take(length).ToArray());
    }

    private MethodAnalysisContext ArrayClear() => app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Array")!.Methods.Single(method => method.Name == "Clear" && method.Parameters.Count == 3);

    private FixtureData Fixture(bool resolved, bool insertCount, bool maskedVersion)
    {
        var list = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var type = new GenericInstanceTypeAnalysisContext(list, [app.SystemTypes.SystemObjectType]);
        var receiver = new LocalVariable("list", new Register(null, "list"), type) { ParameterIndex = 0 };
        var locals = new List<LocalVariable> { receiver };
        LocalVariable Local(string name, TypeAnalysisContext? type = null) { var local = new LocalVariable(name, new Register(null, name), type ?? app.SystemTypes.SystemInt64Type); locals.Add(local); return local; }
        IOperand Field(string name, int offset, int width) => resolved
            ? new FieldReference(new ConcreteGenericFieldAnalysisContext(list.Fields.Single(field => field.Name == name), type), receiver, offset) : Memory(receiver, offset, width);
        var old = Local("old"); var version = Local("version"); var projected = Local("projected"); var added = Local("added"); var stored = Local("stored");
        var zero = Local("zero", app.SystemTypes.SystemBooleanType); var overflow = Local("overflow", app.SystemTypes.SystemBooleanType); var sign = Local("sign", app.SystemTypes.SystemBooleanType);
        var negative = Local("negative", app.SystemTypes.SystemBooleanType); var condition = Local("condition", app.SystemTypes.SystemBooleanType);
        var array = Local("array", app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Array")); var length = Local("length");
        var load = insertCount ? new Instruction(-1, OpCode.IntegerInsert, old, receiver, Field("_size", 0x18, 32), new Immediate(32), new Immediate(0))
            : new Instruction(-1, OpCode.Move, old, Field("_size", 0x18, 32));
        var versionLoad = new Instruction(-1, OpCode.Move, version, Field("_version", 0x1c, 32));
        var add = new Instruction(-1, OpCode.Add, added, maskedVersion ? projected : version, new Immediate(1));
        var versionStore = new Instruction(-1, OpCode.Move, Field("_version", 0x1c, 32), maskedVersion ? stored : added);
        var count = new Instruction(-1, OpCode.Move, Field("_size", 0x18, 32), new Immediate(0));
        var signTest = new Instruction(-1, OpCode.IntegerTestFlag, sign, old, old, new Immediate(32), new Immediate(3));
        var join = new Instruction(-1, OpCode.Return);
        var branch = new Instruction(-1, OpCode.ConditionalJump, join, condition);
        var arrayLoad = new Instruction(-1, OpCode.Move, array, Field("_items", 0x10, 64));
        var arrayCall = new Instruction(-1, OpCode.CallVoid, ArrayClear(), array, new Immediate(0), length);
        var body = new List<Instruction> { load, versionLoad };
        if (maskedVersion) body.Add(new Instruction(-1, OpCode.IntegerExtract, projected, version, new Immediate(32), new Immediate(0), new Immediate(0)));
        body.Add(add);
        if (maskedVersion) body.Add(new Instruction(-1, OpCode.IntegerExtract, stored, added, new Immediate(32), new Immediate(0), new Immediate(0)));
        body.AddRange([versionStore, count,
            new Instruction(-1, OpCode.IntegerTestFlag, zero, old, old, new Immediate(32), new Immediate(0)),
            new Instruction(-1, OpCode.IntegerTestFlag, overflow, old, old, new Immediate(32), new Immediate(2)), signTest,
            new Instruction(-1, OpCode.CheckNotEqual, negative, sign, overflow), new Instruction(-1, OpCode.Or, condition, negative, zero), branch, arrayLoad,
            new Instruction(-1, OpCode.IntegerExtract, length, old, new Immediate(32), new Immediate(0), new Immediate(0)), arrayCall, join]);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [type]) { Locals = locals, ParameterLocals = [receiver] };
        Build(context, body);
        return new FixtureData(context, type, receiver, new ConcreteGenericMethodAnalysisContext(list.Methods.Single(method => method.Name == "Clear" && method.Parameters.Count == 0), type.GenericArguments, []),
            body, load, versionStore, add, count, signTest, branch, arrayLoad, arrayCall);
    }

    private static void Build(MethodAnalysisContext context, List<Instruction> body)
    { for (var index = 0; index < body.Count; index++) body[index].Index = index; context.ControlFlowGraph = new ISILControlFlowGraph(body); }
    private static MemoryOperand Memory(LocalVariable receiver, int offset, int width) => new(receiver, addend: offset) { WidthBits = width };
    private sealed record FixtureData(InjectedMethodAnalysisContext Context, GenericInstanceTypeAnalysisContext Type, LocalVariable Receiver, ConcreteGenericMethodAnalysisContext Target,
        List<Instruction> Body, Instruction Load, Instruction Version, Instruction Add, Instruction Count, Instruction Sign, Instruction Branch, Instruction ArrayLoad, Instruction ArrayCall);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeClear(nint storage);
}
