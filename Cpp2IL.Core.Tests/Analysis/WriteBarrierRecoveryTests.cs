using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Iced.Intel;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using Register = Cpp2IL.Core.ISIL.Register;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class WriteBarrierRecoveryTests
{
    private const ulong FlagAddress = 0x187FC56C8;
    private const ulong BitmapAddress = 0x18803B060;
    private static readonly WriteBarrierRecovery.BarrierInfo Runtime = new(FlagAddress, BitmapAddress);
    private const string HelperHex = "83 3d 31 31 bb 07 00 4c 8b c1 74 35 49 c1 e8 0c 48 8d 0d b9 8a c2 07 41 81 e0 ff ff 1f 00 41 8b c0 48 c1 e8 06 41 83 e0 3f 48 8d 14 c1 0f 0d 0a 48 8b 02 48 8b c8 4c 0f ab c1 f0 48 0f b1 0a 75 ef c3 cc";

    [Test]
    public void NativeRuntimeHelperProvesBothGlobalAddresses()
    {
        var body = Convert.FromHexString(HelperHex.Replace(" ", ""));
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(body)); decoder.IP = 0x180412590;
        var instructions = new List<Iced.Intel.Instruction>();
        while (decoder.IP < 0x180412590UL + (ulong)body.Length) instructions.Add(decoder.Decode());
        Assert.That(WriteBarrierRecovery.MatchRuntimeHelper(instructions), Is.EqualTo(Runtime));

        // Keep the flag comparison but corrupt the page mask, atomicity or retry edge.
        foreach (var offset in new[] { 26, 57, 63, 16, 41, 51 })
        {
            var corrupt = (byte[])body.Clone(); corrupt[offset] ^= offset is 16 or 41 or 51 ? (byte)8 : (byte)1;
            decoder = Decoder.Create(64, new ByteArrayCodeReader(corrupt)); decoder.IP = 0x180412590;
            instructions.Clear(); while (decoder.IP < 0x180412590UL + (ulong)body.Length) instructions.Add(decoder.Decode());
            Assert.That(WriteBarrierRecovery.MatchRuntimeHelper(instructions), Is.EqualTo(new WriteBarrierRecovery.BarrierInfo(0, 0)), $"corrupt helper byte {offset}");
        }
        var trap = instructions.ToList();
        decoder = Decoder.Create(64, new ByteArrayCodeReader(body)); decoder.IP = 0x180412590;
        trap.Clear(); while (decoder.IP < 0x180412590UL + (ulong)body.Length) trap.Add(decoder.Decode());
        trap.Insert(4, new Iced.Intel.Instruction { Code = Code.Int3 });
        Assert.That(WriteBarrierRecovery.MatchRuntimeHelper(trap), Is.EqualTo(new WriteBarrierRecovery.BarrierInfo(0, 0)));
    }

    [TestCase(0, false)]
    [TestCase(1, false)]
    [TestCase(2, false)]
    [TestCase(0, true)]
    [TestCase(1, true)]
    [TestCase(2, true)]
    public void NativeBarrierBecomesManagedStoreWithSameValuesAndExceptions(int guard, bool indexed)
    {
        var (context, _, _) = Build(guard, indexed);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(context.AppContext);
        WriteBarrierRecovery.Run(context.ControlFlowGraph!, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.CompareExchange), Is.False);
        Assert.That(context.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>(), Is.Empty);
        VerifyManagedStore(context);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NativeDwordCopiesOfMaskedPagesKeepTheOriginalStoreAndExceptions(bool indexed)
    {
        var (context, _, _) = Build(1, indexed);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(context.AppContext);
        InsertPageTemporary(context, 32, 0);
        WriteBarrierRecovery.Run(context.ControlFlowGraph!, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.CompareExchange), Is.False);
        Assert.That(context.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>(), Is.Empty);
        VerifyManagedStore(context);
    }

    [TestCase(16, 0)]
    [TestCase(8, 0)]
    [TestCase(32, 8)]
    public void TruncatingOrOffsetPageTemporariesCannotEraseTheAtomicUpdate(int width, int offset)
    {
        var (context, exchange, guard) = Build(1, true);
        InsertPageTemporary(context, width, offset);
        WriteBarrierRecovery.Run(context.ControlFlowGraph!, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Contain(exchange));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.ConditionalJump));
    }

    [TestCase("no initializer", true)]
    [TestCase("initialized", true)]
    [TestCase("uninitialized", false)]
    [TestCase("dynamic owner", false)]
    [TestCase("other owner", false)]
    [TestCase("narrow read", false)]
    [TestCase("wrong offset", false)]
    [TestCase("indexed read", false)]
    [TestCase("escaping storage", false)]
    [TestCase("application read", false)]
    [TestCase("other field", false)]
    public void OnlyExactInitializedMetadataReadsCanDisappearInsideTheGcRegion(string kind, bool recovered)
    {
        var (context, exchange, guard) = Build(1, true);
        var app = context.AppContext;
        var type = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "BarrierStaticOwner",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemObjectType, FieldAttributes.Static, type);
        type.Fields.Add(field);
        if (kind is "initialized" or "uninitialized")
            type.Methods.Add(new InjectedMethodAnalysisContext(type, ".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static, []));
        var owner = new LocalVariable("classOwner", new Register(null, "classOwner"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var storage = new LocalVariable("staticStorage", new Register(null, "staticStorage"), new StaticFieldStorageTypeAnalysisContext(type, type.DeclaringAssembly));
        var read = new Instruction(9, OpCode.Move, storage, new MemoryOperand(owner,
            kind == "indexed read" ? context.ParameterLocals[0] : null, kind == "wrong offset" ? 0xc0 : 0xb8,
            kind == "indexed read" ? 8 : 0) { WidthBits = kind == "narrow read" ? 32 : 64 });
        var page = context.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.ShiftRight && i.Operands[2] is Immediate { Value: 12 });
        var block = context.ControlFlowGraph.FindBlockByInstruction(page)!;
        block.Instructions.Insert(0, new Instruction(8, OpCode.Move, owner, kind == "dynamic owner"
            ? new MemoryOperand(context.ParameterLocals[0]) { WidthBits = 64 } : kind == "other owner" ? app.SystemTypes.SystemObjectType : type));
        block.Instructions.Insert(1, read);
        page.SetOperand(1, storage);
        InsertPageTemporary(context, 32, 0);
        context.Locals.AddRange([owner, storage]);
        Instruction? initializer = null;
        if (kind == "initialized")
        {
            initializer = new Instruction(4, OpCode.RunClassConstructor, type);
            var guardBlock = context.ControlFlowGraph.FindBlockByInstruction(guard)!;
            guardBlock.Instructions.Insert(guardBlock.Instructions.IndexOf(guard), initializer);
        }
        var merge = context.ControlFlowGraph.FindBlockByInstruction(guard)!.Successors.Single(b => b.Instructions.Any(i => i.OpCode == OpCode.Return));
        if (kind == "escaping storage") merge.Instructions[^1].SetOperands(storage);
        if (kind == "application read") block.Instructions.Insert(2, new Instruction(9, OpCode.Move,
            new LocalVariable("applicationValue", new Register(null, "applicationValue")), new MemoryOperand(storage) { WidthBits = 64 }));
        if (kind == "other field")
        {
            var other = new InjectedFieldAnalysisContext("Other", app.SystemTypes.SystemObjectType, FieldAttributes.Static, app.SystemTypes.SystemObjectType);
            merge.Instructions[^1].SetOperands(new FieldReference(other, storage, 0));
        }
        var store = context.ControlFlowGraph.Instructions.First(i => i.Operands[0] is ArrayAccess);
        if (kind == "no initializer") new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        WriteBarrierRecovery.Run(context, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions.Contains(exchange), Is.EqualTo(!recovered));
        Assert.That(context.ControlFlowGraph.Instructions.Contains(read), Is.EqualTo(!recovered));
        Assert.That(guard.OpCode, Is.EqualTo(recovered ? OpCode.Jump : OpCode.ConditionalJump));
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(store), "the original application store must survive");
        if (initializer != null) Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(initializer));
        if (kind == "no initializer") VerifyManagedStore(context);
    }

    private static void InsertPageTemporary(MethodAnalysisContext context, int width, int offset)
    {
        var word = context.ControlFlowGraph!.Instructions.Single(instruction => instruction.OpCode == OpCode.ShiftRight
            && instruction.Operands[2] is Immediate { Value: 6 });
        var block = context.ControlFlowGraph.FindBlockByInstruction(word)!;
        var temporary = new LocalVariable("nativeDwordPage", new Register(null, "nativeDwordPage"), context.AppContext.SystemTypes.SystemInt64Type);
        // MOV EAX clears the old native class pointer and retains the masked
        // page. The surrounding full-width extraction/insertion come from SHR.
        var extracted = new LocalVariable("nativePageBits", new Register(null, "nativePageBits"), context.AppContext.SystemTypes.SystemInt64Type);
        var stored = new LocalVariable("nativePageCopy", new Register(null, "nativePageCopy"), context.AppContext.SystemTypes.SystemInt64Type);
        var index = block.Instructions.IndexOf(word);
        block.Instructions.Insert(index++, new Instruction(12, OpCode.IntegerInsert, temporary, context.AppContext.SystemTypes.SystemObjectType,
            word.Operands[1], Imm(width), Imm(offset)));
        block.Instructions.Insert(index++, new Instruction(12, OpCode.IntegerExtract, extracted, temporary, Imm(64), Imm(0), Imm(0)));
        block.Instructions.Insert(index, new Instruction(12, OpCode.IntegerInsert, stored, temporary, extracted, Imm(64), Imm(0)));
        word.SetOperand(1, stored);
        word.OpCode = OpCode.ShiftRightUnsigned;
        context.Locals.AddRange([temporary, extracted, stored]);
    }

    private static void VerifyManagedStore(MethodAnalysisContext context)
    {
        var module = new ModuleDefinition("Barrier.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var assembly = new AssemblyDefinition("Barrier" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0)); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Barrier", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var definition = new MethodDefinition("Store", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [new SzArrayTypeSignature(module.CorLibTypeFactory.Object), module.CorLibTypeFactory.Object]));
        type.Methods.Add(definition); IlGenerator.GenerateIl(context, definition);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var stream = new MemoryStream(); assembly.WriteManifest(stream);
        foreach (var loaded in LoadAndCompile(stream.ToArray()))
        {
            var store = loaded.GetType("Tests.Barrier")!.GetMethod("Store")!;
            var array = new object?[1];
            foreach (var value in new object?[] { new object(), "原始值", null })
            {
                Assert.That(store.Invoke(null, [array, value]), Is.SameAs(value));
                Assert.That(array[0], Is.SameAs(value));
                GC.Collect(); GC.WaitForPendingFinalizers();
                Assert.That(array[0], Is.SameAs(value));
            }
            var nullFailure = Assert.Throws<TargetInvocationException>(() => store.Invoke(null, [null, new object()]));
            Assert.That(nullFailure!.InnerException, Is.TypeOf<NullReferenceException>());
            var boundsFailure = Assert.Throws<TargetInvocationException>(() => store.Invoke(null, [Array.Empty<object>(), new object()]));
            Assert.That(boundsFailure!.InnerException, Is.TypeOf<IndexOutOfRangeException>());
        }
    }

    [TestCase("other-flag")]
    [TestCase("nonzero-compare")]
    [TestCase("test-mask")]
    [TestCase("mixed-phi")]
    [TestCase("other-bitmap")]
    [TestCase("wrong-page")]
    [TestCase("wrong-bit")]
    [TestCase("arbitrary-store")]
    [TestCase("arbitrary-load")]
    [TestCase("arbitrary-array-load")]
    [TestCase("escaping-phi")]
    [TestCase("escaping-return")]
    [TestCase("escaping-memory")]
    [TestCase("escaping-address")]
    public void SimilarApplicationCodeMustNotBeDeleted(string mismatch)
    {
        var (context, exchange, guard) = Build(1, true, mismatch);
        var blocks = context.ControlFlowGraph!.Blocks.Count;
        WriteBarrierRecovery.Run(context.ControlFlowGraph, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(exchange));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.ConditionalJump));
        Assert.That(context.ControlFlowGraph.Blocks, Has.Count.EqualTo(blocks));
    }

    [Test]
    public void LocalsUsedInsideNestedAddressesRemainLiveForTheProofAndDeadCodeElimination()
    {
        var pointer = new LocalVariable("pointer", new Register(null, "pointer"));
        var definition = new Instruction(0, OpCode.Move, pointer, Imm(123));
        var graph = new ISILControlFlowGraph([
            definition, new Instruction(1, OpCode.Return, new AddressOf(new MemoryOperand(pointer) { WidthBits = 64 })),
        ]);
        DeadCodeEliminator.Run(graph);
        Assert.That(definition.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(DeadCodeEliminator.UsedLocals(graph.Instructions.Last(i => i.OpCode == OpCode.Return)), Does.Contain(pointer));
    }

    [Test]
    public void OnlyProvenUnusedNativeArgumentRegistersCanStopKeepingBarrierResultsLive()
    {
        var (context, exchange, _) = Build(1, true, "escaping-phi");
        var merge = context.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Any(i => i.OpCode == OpCode.Phi));
        var result = merge.Instructions.Single(i => i.OpCode == OpCode.Phi).Operands[0];
        var actualMethod = new InjectedMethodAnalysisContext(context.AppContext.SystemTypes.SystemObjectType, "ActualCall",
            context.AppContext.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, []);
        merge.Instructions.Insert(merge.Instructions.Count - 1, new Instruction(50, OpCode.CallVoid, actualMethod, result));
        merge.Instructions[^1].SetOperands(context.ParameterLocals[1]);
        WriteBarrierRecovery.Run(context.ControlFlowGraph, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(exchange), "an observed incoming value must be preserved until the actual signature is known");
        CallArgumentTrimmer.Run(context);
        WriteBarrierRecovery.Run(context.ControlFlowGraph, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Not.Contain(exchange));
        Assert.That(context.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.CallVoid).Operands, Has.Count.EqualTo(1));
    }

    [Test]
    public void MergePhiKeepsTheSameApplicationValueAfterRemovingBarrierEdges()
    {
        var (context, exchange, _) = Build(1, true, "equivalent-phi");
        WriteBarrierRecovery.Run(context.ControlFlowGraph!, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Not.Contain(exchange));
        var phi = context.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Phi);
        Assert.That(phi.Operands, Has.Count.EqualTo(2));
        Assert.That(phi.Operands[1], Is.SameAs(context.ParameterLocals[1]));
    }

    private static (MethodAnalysisContext Context, Instruction Exchange, Instruction Guard) Build(int guardKind, bool indexed, string? mismatch = null)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var arrayType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType);
        var array = Local("array", arrayType); array.ParameterIndex = 0;
        var value = Local("value", app.SystemTypes.SystemObjectType); value.ParameterIndex = 1;
        var pointer = Local("pointer", new ByRefTypeAnalysisContext(app.SystemTypes.SystemObjectType));
        var flag = Local("flag"); var zero = Local("zero"); var condition = Local("condition");
        var page = Local("page"); var masked = Local("masked"); var word = Local("word"); var bit = Local("bit");
        var bitmapBase = Local("bitmapBase"); var offset = Local("offset"); var address = Local("address");
        var old = Local("old"); var bitMask = Local("bitMask"); var replacement = Local("replacement"); var observed = Local("observed");
        var equal = Local("equal"); var retry = Local("retry"); var inverted = Local("inverted");
        var store = new ArrayAccess(array, Imm(0));
        var merge = new Instruction(50, OpCode.Return, mismatch == "escaping-return" ? observed
            : mismatch == "escaping-address" ? new AddressOf(new MemoryOperand(observed) { WidthBits = 64 }) : store);
        var guard = new Instruction(5, OpCode.ConditionalJump, merge, guardKind == 2 ? inverted : condition);
        var bitmap = mismatch == "other-bitmap" ? BitmapAddress + 8 : BitmapAddress;
        var memory = indexed
            ? new MemoryOperand(bitmapBase, word, 0x462E0, 8) { WidthBits = 64 }
            : new MemoryOperand(address, addend: 0x462E0) { WidthBits = 64 };
        var load = new Instruction(20, OpCode.Move, old, memory);
        var exchange = new Instruction(23, OpCode.CompareExchange, observed, memory, replacement, old, Imm(64));
        var body = new List<Instruction>
        {
            new(0, OpCode.Move, store, value),
            new(1, OpCode.Move, pointer, new AddressOf(store)),
            new(2, OpCode.Move, flag, new MemoryOperand(addend: (long)(mismatch == "other-flag" ? FlagAddress + 4 : FlagAddress)) { WidthBits = 32 }),
            new(3, OpCode.Move, zero, Imm(mismatch == "nonzero-compare" ? 1 : 0)),
            new(4, guardKind == 0 || mismatch == "nonzero-compare" ? OpCode.IntegerCompareFlag : OpCode.IntegerTestFlag,
                condition, flag, guardKind == 0 || mismatch == "nonzero-compare" ? zero : mismatch == "test-mask" ? Imm(1) : flag, Imm(32), Imm((int)IntegerFlag.Zero)),
        };
        if (mismatch == "mixed-phi")
        {
            var mixed = Local("mixed");
            body[4].SetOperand(2, mixed);
            body.Insert(4, new Instruction(4, OpCode.Phi, mixed, flag, value));
        }
        if (guardKind == 2) body.Add(new Instruction(4, OpCode.Not, inverted, condition));
        body.Add(guard);
        body.AddRange([
            new Instruction(10, OpCode.ShiftRight, page, pointer, Imm(mismatch == "wrong-page" ? 11 : 12)),
            new Instruction(11, OpCode.And, masked, page, Imm(0x1FFFFF)),
            new Instruction(12, OpCode.ShiftRight, word, masked, Imm(6)),
            new Instruction(13, OpCode.And, bit, masked, Imm(mismatch == "wrong-bit" ? 31 : 63)),
            new Instruction(14, OpCode.Move, bitmapBase, Imm(unchecked((long)bitmap) - 0x462E0)),
        ]);
        if (!indexed)
        {
            body.Add(new Instruction(15, OpCode.Multiply, offset, word, Imm(8)));
            body.Add(new Instruction(16, OpCode.Add, address, bitmapBase, offset));
        }
        body.AddRange([
            load, new Instruction(21, OpCode.ShiftLeft, bitMask, Imm(1), bit),
            new Instruction(22, OpCode.Or, replacement, old, bitMask), exchange,
            new Instruction(24, OpCode.IntegerCompareFlag, equal, old, observed, Imm(64), Imm((int)IntegerFlag.Zero)),
            new Instruction(25, OpCode.Not, retry, equal), new Instruction(26, OpCode.ConditionalJump, load, retry),
        ]);
        if (mismatch == "arbitrary-store") body.Insert(body.IndexOf(exchange), new Instruction(22, OpCode.Move, new ArrayAccess(array, Imm(1)), value));
        if (mismatch == "arbitrary-array-load") body.Insert(body.IndexOf(exchange), new Instruction(22, OpCode.Move, Local("read"), new ArrayAccess(array, Imm(1))));
        if (mismatch == "arbitrary-load") body.Insert(body.IndexOf(exchange), new Instruction(22, OpCode.Move, Local("read"), new MemoryOperand(pointer) { WidthBits = 64 }));
        if (mismatch == "escaping-memory")
        {
            body.Add(new Instruction(40, OpCode.Move, Local("escapedRead"), new MemoryOperand(observed) { WidthBits = 64 }));
            body.Add(new Instruction(41, OpCode.Jump, merge));
        }
        Instruction? mergePhi = null;
        if (mismatch is "escaping-phi" or "equivalent-phi")
        {
            var phiResult = Local("phiResult");
            mergePhi = new Instruction(49, OpCode.Phi, phiResult, value, value);
            guard.SetOperand(0, mergePhi);
            merge.SetOperands(phiResult);
            body.Add(mergePhi);
        }
        body.Add(merge);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Store", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, [arrayType, app.SystemTypes.SystemObjectType])
        {
            Locals = [array, value, pointer, flag, zero, condition, page, masked, word, bit, bitmapBase, offset, address, old, bitMask, replacement, observed, equal, retry, inverted],
            ParameterLocals = [array, value], ControlFlowGraph = new ISILControlFlowGraph(body),
        };
        if (mergePhi != null)
        {
            var mergeBlock = context.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(mergePhi));
            mergePhi.SetOperands(mergePhi.Operands[0]);
            foreach (var predecessor in mergeBlock.Predecessors)
                mergePhi.AddOperands([predecessor.Instructions.Contains(guard) || mismatch == "equivalent-phi" ? value : observed]);
        }
        return (context, exchange, guard);
    }

    private static Assembly[] LoadAndCompile(byte[] bytes)
    {
        var direct = Assembly.Load(bytes);
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Barrier.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Barrier.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("BarrierSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary).WithAllowUnsafe(true));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics));
        return [direct, Assembly.Load(output.ToArray())];
    }
}
