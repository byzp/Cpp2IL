using System;
using System.Collections.Generic;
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
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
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

    [TestCase(32)]
    [TestCase(64)]
    public void AFullZeroRegisterWriteEnablesTheProvenGuardWithoutReadingItsOldValue(int width)
    {
        var (context, exchange, guard) = Build(0, true);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(context.AppContext);
        var zero = context.ControlFlowGraph!.Instructions.Single(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [LocalVariable { Name: "zero" }, Immediate] });
        zero.OpCode = OpCode.IntegerInsert;
        zero.SetOperands(zero.Operands[0], new LocalVariable("unavailableOld", new Register(null, "oldRax")), Imm(0), Imm(width), Imm(0));
        ConstantFolder.Run(context);
        SsaSimplifier.Run(context);
        WriteBarrierRecovery.Run(context.ControlFlowGraph, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Not.Contain(exchange));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.Jump));
        VerifyManagedStore(context);
    }

    [TestCase(8, 0)]
    [TestCase(16, 0)]
    [TestCase(32, 8)]
    public void AnUnprovenPartialZeroWriteCannotBecomeTheRuntimeZeroComparison(int width, int offset)
    {
        var (context, exchange, guard) = Build(0, true);
        var zero = context.ControlFlowGraph!.Instructions.Single(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [LocalVariable { Name: "zero" }, Immediate] });
        zero.OpCode = OpCode.IntegerInsert;
        zero.SetOperands(zero.Operands[0], new LocalVariable("unavailableOld", new Register(null, "oldRax")), Imm(0), Imm(width), Imm(offset));
        ConstantFolder.Run(context);
        SsaSimplifier.Run(context);
        WriteBarrierRecovery.Run(context.ControlFlowGraph, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(exchange));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.ConditionalJump));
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

    [TestCase(false)]
    [TestCase(true)]
    public void FullDwordFlagLoadsRetainTheProvenRuntimeGuard(bool indexed)
    {
        var (context, _, _) = Build(1, indexed);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(context.AppContext);
        var load = context.ControlFlowGraph!.Instructions.Single(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [_, MemoryOperand { IsConstant: true, WidthBits: 32 }] });
        load.OpCode = OpCode.IntegerInsert;
        load.SetOperands(load.Operands[0], Imm(unchecked((long)0x12345678ffffffff)), load.Operands[1], Imm(32), Imm(0));
        WriteBarrierRecovery.Run(context.ControlFlowGraph, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.CompareExchange), Is.False);
        Assert.That(context.ControlFlowGraph.Instructions.SelectMany(instruction => instruction.Operands).OfType<MemoryOperand>(), Is.Empty);
        VerifyManagedStore(context);
    }

    [TestCase(8, 0)]
    [TestCase(16, 0)]
    [TestCase(32, 8)]
    public void PartialOrShiftedFlagWritesCannotEraseTheNativeRuntimeUpdate(int width, int offset)
    {
        var (context, exchange, guard) = Build(1, true);
        var load = context.ControlFlowGraph!.Instructions.Single(instruction => instruction is
            { OpCode: OpCode.Move, Operands: [_, MemoryOperand { IsConstant: true, WidthBits: 32 }] });
        load.OpCode = OpCode.IntegerInsert;
        load.SetOperands(load.Operands[0], Imm(0x10000), load.Operands[1], Imm(width), Imm(offset));
        WriteBarrierRecovery.Run(context.ControlFlowGraph, Runtime);
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(exchange));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.ConditionalJump));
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

    [TestCase(32, false)]
    [TestCase(32, true)]
    [TestCase(64, false)]
    [TestCase(64, true)]
    public void LogicalPageSlicesPreserveTheManagedStoreValuesAndFaults(int width, bool indexed)
    {
        var (context, exchange, _) = Build(1, indexed);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(context.AppContext);
        InsertLogicalPageSlices(context, width, 0);
        WriteBarrierRecovery.Run(context.ControlFlowGraph!, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Not.Contain(exchange));
        Assert.That(context.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>(), Is.Empty);
        VerifyManagedStore(context);
    }

    [TestCase(8, 0)]
    [TestCase(16, 0)]
    [TestCase(32, 8)]
    [TestCase(64, 1)]
    public void PageSlicesThatLoseAnyOfTheTwentyOnePageBitsCannotEraseTheAtomicUpdate(int width, int offset)
    {
        var (context, exchange, guard) = Build(1, true);
        InsertLogicalPageSlices(context, width, offset);
        WriteBarrierRecovery.Run(context.ControlFlowGraph!, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Contain(exchange));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.ConditionalJump));
    }

    [TestCase("flags")]
    [TestCase("page")]
    [TestCase("application write")]
    public void LogicalPageSlicesCannotHideObservedFlagsPageBitsOrApplicationWrites(string effect)
    {
        var (context, exchange, guard) = Build(1, true);
        var flag = InsertLogicalPageSlices(context, 32, 0);
        if (effect is "flags" or "page")
        {
            var result = effect == "flags" ? flag : context.ControlFlowGraph!.Instructions.Single(i =>
                i is { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: 0x1FFFFF }] }).Destination!;
            context.ControlFlowGraph!.Instructions.Last(i => i.OpCode == OpCode.Return).SetOperands(result);
        }
        else
        {
            var block = context.ControlFlowGraph!.FindBlockByInstruction(exchange)!;
            block.Instructions.Insert(0, new Instruction(19, OpCode.Move,
                new ArrayAccess(context.ParameterLocals[0], Imm(1)), context.ParameterLocals[1]));
        }
        WriteBarrierRecovery.Run(context.ControlFlowGraph!, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Contain(exchange));
        Assert.That(guard.OpCode, Is.EqualTo(OpCode.ConditionalJump));
        Assert.That(context.ControlFlowGraph.Instructions.First().Destination, Is.TypeOf<ArrayAccess>());
    }

    private static LocalVariable InsertLogicalPageSlices(MethodAnalysisContext context, int pageWidth, int pageOffset)
    {
        LocalVariable Local(string name)
        {
            var local = new LocalVariable(name, new Register(null, name), context.AppContext.SystemTypes.SystemInt64Type);
            context.Locals.Add(local);
            return local;
        }
        LocalVariable? zero = null;
        foreach (var logical in context.ControlFlowGraph!.Instructions.Where(i =>
            i is { OpCode: OpCode.And, Operands: [_, _, Immediate { Value: 0x1FFFFF or 63 }] }).ToArray())
        {
            var isPage = ((Immediate)logical.Operands[2]).Value == 0x1FFFFF;
            var width = isPage ? pageWidth : 32;
            var offset = isPage ? pageOffset : 0;
            var source = logical.Operands[1];
            var destination = logical.Operands[0];
            var bits = Local(isPage ? "pageBits" : "bitBits");
            var result = Local(isPage ? "logicalPage" : "logicalBit");
            var flag = Local(isPage ? "pageZero" : "bitZero");
            var block = context.ControlFlowGraph.FindBlockByInstruction(logical)!;
            var index = block.Instructions.IndexOf(logical);
            block.Instructions.Insert(index, new Instruction(logical.Index, OpCode.IntegerExtract, bits, source, Imm(width), Imm(offset), Imm(0)));
            logical.SetOperands(result, bits, logical.Operands[2]);
            block.Instructions.Insert(index + 2, new Instruction(logical.Index, OpCode.IntegerInsert, destination, source, result, Imm(width), Imm(offset)));
            block.Instructions.Insert(index + 3, new Instruction(logical.Index, OpCode.IntegerTestFlag, flag, result, result, Imm(width), Imm((int)IntegerFlag.Zero)));
            if (isPage) zero = flag;
        }
        return zero!;
    }

    [TestCase("earlier write", true)]
    [TestCase("late write", false)]
    [TestCase("other field", false)]
    [TestCase("other owner", false)]
    [TestCase("no write", false)]
    public void OnlyAnEarlierWriteToTheSameFieldCanProveTheGcAddressAddsNoFault(string kind, bool recovered)
    {
        var (context, exchange, guard) = Build(1, true);
        var cfg = context.ControlFlowGraph!;
        var app = context.AppContext;
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "BarrierOwner",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemObjectType, FieldAttributes.Public, owner, 16);
        var other = new InjectedFieldAnalysisContext("Other", app.SystemTypes.SystemObjectType, FieldAttributes.Public, owner, 24);
        owner.Fields.AddRange([field, other]);
        context.ParameterLocals[0].Type = owner;
        var reference = new FieldReference(field, context.ParameterLocals[0], 16);
        var store = cfg.Instructions.First();
        store.SetOperand(0, kind == "other field" ? new FieldReference(other, context.ParameterLocals[0], 24)
            : kind == "other owner" ? new FieldReference(field, new LocalVariable("otherOwner", new Register(null, "otherOwner"), owner), 16) : reference);
        var address = cfg.Instructions.Single(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, AddressOf] });
        address.SetOperand(1, new AddressOf(reference));
        cfg.FindBlockByInstruction(address)!.Instructions.Remove(address);
        var page = cfg.Instructions.Single(i => i.OpCode == OpCode.ShiftRight && i.Operands[2] is Immediate { Value: 12 });
        var region = cfg.FindBlockByInstruction(page)!;
        region.Instructions.Insert(0, address);
        if (kind == "late write")
        {
            cfg.FindBlockByInstruction(store)!.Instructions.Remove(store);
            region.Instructions.Insert(1, store);
        }
        if (kind == "no write")
        {
            store.OpCode = OpCode.Nop;
            store.SetOperands();
        }
        cfg.Instructions.Last(i => i.OpCode == OpCode.Return).SetOperands(reference);
        InsertLogicalPageSlices(context, 32, 0);
        WriteBarrierRecovery.Run(cfg, Runtime);
        Assert.That(cfg.Instructions.Contains(exchange), Is.EqualTo(!recovered));
        Assert.That(cfg.Instructions.Contains(address), Is.EqualTo(!recovered));
        Assert.That(guard.OpCode, Is.EqualTo(recovered ? OpCode.Jump : OpCode.ConditionalJump));
        if (kind != "no write") Assert.That(cfg.Instructions, Does.Contain(store), "the application write must remain");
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

    [TestCase("no initializer", true)]
    [TestCase("initialized", true)]
    [TestCase("own initializer", true)]
    [TestCase("uninitialized", false)]
    [TestCase("late initializer", false)]
    [TestCase("conditional initializer", false)]
    [TestCase("other initializer", false)]
    [TestCase("other owner", false)]
    [TestCase("raw owner", false)]
    [TestCase("instance field", false)]
    [TestCase("literal field", false)]
    [TestCase("escaping return", false)]
    [TestCase("escaping call", false)]
    [TestCase("escaping phi", false)]
    [TestCase("escaping memory", false)]
    [TestCase("escaping address", false)]
    public void OnlyInitializedStaticFieldAddressesConfinedToGcBookkeepingCanDisappear(string kind, bool recovered)
    {
        var (context, exchange, guard, _, address, store, initializer) = BuildStaticFieldBarrier(kind);
        var cfg = context.ControlFlowGraph!;
        WriteBarrierRecovery.Run(context, Runtime);
        Assert.That(cfg.Instructions.Contains(exchange), Is.EqualTo(!recovered));
        Assert.That(cfg.Instructions.Contains(address), Is.EqualTo(!recovered));
        Assert.That(guard.OpCode, Is.EqualTo(recovered ? OpCode.Jump : OpCode.ConditionalJump));
        Assert.That(cfg.Instructions, Does.Contain(store), "the application reference write must remain");
        if (initializer != null)
            Assert.That(cfg.Instructions, Does.Contain(initializer), "initialization must keep its original position and effects");
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    public void RecoveredStaticStoresKeepReferenceIdentityAndOneTimeInitializationInIlAndCSharp(bool throws, bool ownInitializer)
    {
        var (context, exchange, _, owner, _, store, _) = BuildStaticFieldBarrier(ownInitializer ? "own initializer" : "initialized");
        var app = context.AppContext;
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var assembly = new AssemblyDefinition("StaticBarrier" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Barrier.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var target = new TypeDefinition("Tests", "StaticBarrier", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var effects = new TypeDefinition("Tests", "Effects", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(target); module.TopLevelTypes.Add(effects);
        owner.PutExtraData("AsmResolverType", target);
        var value = new FieldDefinition("Value", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Object);
        target.Fields.Add(value); owner.Fields.Single().PutExtraData("AsmResolverField", value);
        var count = new FieldDefinition("Count", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        var seed = new FieldDefinition("Seed", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, module.CorLibTypeFactory.Object);
        effects.Fields.Add(count); effects.Fields.Add(seed);
        var cctor = new MethodDefinition(".cctor", IlAttributes.MethodAttributes.Private | IlAttributes.MethodAttributes.Static
            | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        target.Methods.Add(cctor);
        if (ownInitializer)
        {
            var effectsContext = new InjectedTypeAnalysisContext(owner.DeclaringAssembly, "Tests", "Effects", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            effectsContext.PutExtraData("AsmResolverType", effects);
            var countContext = effectsContext.InjectFieldContext("Count", app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static);
            var seedContext = effectsContext.InjectFieldContext("Seed", app.SystemTypes.SystemObjectType, FieldAttributes.Public | FieldAttributes.Static);
            countContext.PutExtraData("AsmResolverField", count); seedContext.PutExtraData("AsmResolverField", seed);
            var effectsLocal = new LocalVariable("effects", new Register(null, "effects"), new StaticFieldStorageTypeAnalysisContext(effectsContext, owner.DeclaringAssembly));
            var countReference = new FieldReference(countContext, effectsLocal, 0);
            var increment = new LocalVariable("increment", new Register(null, "increment"), app.SystemTypes.SystemInt32Type);
            var block = context.ControlFlowGraph!.FindBlockByInstruction(store)!;
            block.Instructions.Insert(0, new Instruction(0, OpCode.Add, increment, countReference, Imm(1)));
            block.Instructions.Insert(1, new Instruction(0, OpCode.Move, countReference, increment));
            store.SetOperand(1, new FieldReference(seedContext, effectsLocal, 0));
            context.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Return).SetOperands();
            context.Locals.AddRange([effectsLocal, increment]);
        }
        else
        {
            cctor.CilMethodBody = new CilMethodBody();
            var il = cctor.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
            if (throws)
            {
                var failure = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
                il.Add(CilOpCodes.Ldstr, "original initializer failure"); il.Add(CilOpCodes.Newobj, failure); il.Add(CilOpCodes.Throw);
            }
            else il.Add(CilOpCodes.Ret);
        }
        WriteBarrierRecovery.Run(context, Runtime);
        Assert.That(context.ControlFlowGraph!.Instructions, Does.Not.Contain(exchange));
        Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(store));
        var generated = cctor;
        if (!ownInitializer)
        {
            var caller = new TypeDefinition("Tests", "Caller", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(caller);
            generated = new MethodDefinition("Store", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, [new SzArrayTypeSignature(module.CorLibTypeFactory.Object), module.CorLibTypeFactory.Object]));
            caller.Methods.Add(generated);
        }
        IlGenerator.GenerateIl(context, generated);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var output = new MemoryStream(); assembly.WriteManifest(output);
        foreach (var loaded in LoadAndCompile(output.ToArray()))
        {
            var runtimeEffects = loaded.GetType("Tests.Effects")!;
            var runtimeCount = runtimeEffects.GetField("Count")!;
            var runtimeValue = loaded.GetType("Tests.StaticBarrier")!.GetField("Value")!;
            var original = new object(); runtimeEffects.GetField("Seed")!.SetValue(null, original);
            if (ownInitializer)
            {
                Assert.That(runtimeValue.GetValue(null), Is.SameAs(original));
                runtimeEffects.GetField("Seed")!.SetValue(null, new object());
                Assert.That(runtimeValue.GetValue(null), Is.SameAs(original), "a completed initializer must not run again");
                Assert.That(runtimeCount.GetValue(null), Is.EqualTo(1));
                continue;
            }
            var run = loaded.GetType("Tests.Caller")!.GetMethod("Store")!;
            foreach (var reference in new object?[] { original, "original reference", null })
            {
                if (throws)
                {
                    var failure = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null, reference]));
                    Assert.That(failure!.InnerException, Is.TypeOf<TypeInitializationException>());
                    Assert.That(failure.InnerException!.InnerException, Is.TypeOf<InvalidOperationException>());
                    Assert.That(failure.InnerException.InnerException!.Message, Is.EqualTo("original initializer failure"));
                }
                else
                {
                    Assert.That(run.Invoke(null, [null, reference]), Is.SameAs(reference));
                    Assert.That(runtimeValue.GetValue(null), Is.SameAs(reference));
                    GC.Collect(); GC.WaitForPendingFinalizers();
                    Assert.That(runtimeValue.GetValue(null), Is.SameAs(reference));
                    VerifyNativeStaticStore(reference);
                }
                Assert.That(runtimeCount.GetValue(null), Is.EqualTo(1), "both successful and failed initializers run exactly once");
            }
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private unsafe delegate long NativeStaticStore(long* arguments);

    private static unsafe void VerifyNativeStaticStore(object? value)
    {
        Assert.That(RuntimeInformation.ProcessArchitecture, Is.EqualTo(Architecture.X64));
        // Windows register ABI; the complete caller writes the application slot,
        // then performs the same guarded page/bitmap/atomic-retry bookkeeping.
        using var program = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(
            "4989CA498B0A498B520848891141837A100074324C8BC149C1E80C4181E0FFFF1F00418BC048C1E8064183E03F4D8B5A18498D14C3"
            + "488B024C8BC84D0FABC1F04C0FB10A75EF498B0A488B01C3"));
        var call = Marshal.GetDelegateForFunctionPointer<NativeStaticStore>(program.Address);
        var handle = value == null ? default : GCHandle.Alloc(value);
        try
        {
            var token = value == null ? 0 : GCHandle.ToIntPtr(handle).ToInt64();
            long slot = 0;
            var bitmap = new ulong[0x8000];
            fixed (ulong* cards = bitmap)
            {
                long* arguments = stackalloc long[4]; arguments[0] = (long)&slot; arguments[1] = token; arguments[3] = (long)cards;
                foreach (var enabled in new[] { 0, 1 })
                {
                    arguments[2] = enabled;
                    Assert.That(call(arguments), Is.EqualTo(token));
                    Assert.That(slot, Is.EqualTo(token));
                    var page = ((ulong)&slot >> 12) & 0x1fffff;
                    Assert.That(cards[page >> 6], Is.EqualTo(enabled == 0 ? 0UL : 1UL << (int)(page & 63)));
                    if (token != 0) Assert.That(GCHandle.FromIntPtr((IntPtr)slot).Target, Is.SameAs(value));
                }
            }
        }
        finally { if (handle.IsAllocated) handle.Free(); }
    }

    private static (MethodAnalysisContext Context, Instruction Exchange, Instruction Guard, TypeAnalysisContext Owner,
        Instruction Address, Instruction Store, Instruction? Initializer) BuildStaticFieldBarrier(string kind)
    {
        var (context, exchange, guard) = Build(1, true);
        var app = context.AppContext;
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "StaticBarrier",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var attributes = FieldAttributes.Public | FieldAttributes.Static;
        if (kind == "instance field") attributes &= ~FieldAttributes.Static;
        if (kind == "literal field") attributes |= FieldAttributes.Literal;
        var field = owner.InjectFieldContext("Value", app.SystemTypes.SystemObjectType, attributes);
        if (kind != "no initializer")
            owner.Methods.Add(new InjectedMethodAnalysisContext(owner, ".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static, []));
        var storage = new LocalVariable("storage", new Register(null, "storage"), kind == "raw owner"
            ? app.SystemTypes.SystemInt64Type : new StaticFieldStorageTypeAnalysisContext(
                kind == "other owner" ? app.SystemTypes.SystemObjectType : owner, owner.DeclaringAssembly));
        var reference = new FieldReference(field, storage, 0);
        var cfg = context.ControlFlowGraph!;
        var store = cfg.Instructions.First(); store.SetOperand(0, reference);
        var address = cfg.Instructions.Single(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, AddressOf] });
        address.SetOperand(1, new AddressOf(reference));
        cfg.FindBlockByInstruction(address)!.Instructions.Remove(address);
        var page = cfg.Instructions.Single(i => i is { OpCode: OpCode.ShiftRight, Operands: [_, _, Immediate { Value: 12 }] });
        var region = cfg.FindBlockByInstruction(page)!;
        var bits = new LocalVariable("addressBits", new Register(null, "addressBits"), app.SystemTypes.SystemInt64Type);
        region.Instructions.Insert(0, address);
        region.Instructions.Insert(1, new Instruction(9, OpCode.IntegerExtract, bits, address.Destination!, Imm(64), Imm(0), Imm(0)));
        page.SetOperand(1, bits);
        InsertPageTemporary(context, 32, 0);
        context.Locals.AddRange([storage, bits]);
        var merge = cfg.FindBlockByInstruction(guard)!.Successors.Single(b => b.Instructions.Any(i => i.OpCode == OpCode.Return));
        merge.Instructions[^1].SetOperands(reference);
        Instruction? initializer = null;
        if (kind is "initialized" or "late initializer" or "conditional initializer" or "other initializer")
        {
            initializer = new Instruction(4, OpCode.RunClassConstructor, kind == "other initializer" ? app.SystemTypes.SystemObjectType : owner);
            if (kind == "late initializer") merge.Instructions.Insert(0, initializer);
            else if (kind == "conditional initializer") region.Instructions.Insert(0, initializer);
            else
            {
                var block = cfg.FindBlockByInstruction(store)!;
                block.Instructions.Insert(block.Instructions.IndexOf(store), initializer);
            }
        }
        if (kind == "own initializer")
            context = new InjectedMethodAnalysisContext(owner, ".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static, [])
                { ControlFlowGraph = cfg, Locals = context.Locals, ParameterLocals = [] };
        var pointer = (LocalVariable)address.Destination!;
        if (kind == "escaping return") merge.Instructions[^1].SetOperands(pointer);
        if (kind == "escaping call")
        {
            var call = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemVoidType,
                MethodAttributes.Static, [pointer.Type!]);
            merge.Instructions.Insert(0, new Instruction(40, OpCode.CallVoid, call, pointer));
        }
        if (kind == "escaping phi")
        {
            var result = new LocalVariable("observedAddress", new Register(null, "observedAddress"), pointer.Type);
            var phi = new Instruction(40, OpCode.Phi, result);
            foreach (var predecessor in merge.Predecessors)
                phi.AddOperands([predecessor.Instructions.Contains(guard) ? context.ParameterLocals[1] : pointer]);
            merge.Instructions.Insert(0, phi); merge.Instructions[^1].SetOperands(result); context.Locals.Add(result);
        }
        if (kind == "escaping memory")
            merge.Instructions[^1].SetOperands(new MemoryOperand(pointer) { WidthBits = 64 });
        if (kind == "escaping address")
            merge.Instructions[^1].SetOperands(new AddressOf(new MemoryOperand(pointer) { WidthBits = 64 }));
        return (context, exchange, guard, owner, address, store, initializer);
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
