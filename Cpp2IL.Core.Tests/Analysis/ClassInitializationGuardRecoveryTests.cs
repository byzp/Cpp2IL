using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ClassInitializationGuardRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase("normal", true)]
    [TestCase("direct", true)]
    [TestCase("zero flag", true)]
    [TestCase("observed status", true)]
    [TestCase("different phi", false)]
    [TestCase("same phi", true)]
    [TestCase("offset", false)]
    [TestCase("width", false)]
    [TestCase("dynamic type", false)]
    [TestCase("constructor type", false)]
    [TestCase("extra store", false)]
    [TestCase("extra load", false)]
    [TestCase("extra call", false)]
    [TestCase("escaped value", false)]
    [TestCase("alternate entry", false)]
    [TestCase("cycle", false)]
    public void OriginalConstructorEffectsAndAllMergeValuesMustSurvive(string kind, bool recovered)
    {
        var type = app.SystemTypes.SystemObjectType;
        var klass = new LocalVariable("class", new Register(null, "class"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var status = new LocalVariable("status", new Register(null, "status"), app.SystemTypes.SystemInt32Type);
        var condition = new LocalVariable("condition", new Register(null, "condition"), app.SystemTypes.SystemBooleanType);
        var temporary = new LocalVariable("temporary", new Register(null, "temporary"), app.SystemTypes.SystemInt32Type);
        var memory = new MemoryOperand(klass, addend: kind == "offset" ? 0xdc : 0xe0) { WidthBits = kind == "width" ? 64 : 32 };
        var read = new Instruction(1, OpCode.Move, status, memory);
        var constructor = new Instruction(4, OpCode.RunClassConstructor, kind == "constructor type" ? app.SystemTypes.SystemStringType : type);
        var merge = new Instruction(7, OpCode.Return, kind is "observed status" ? status : kind == "escaped value" ? temporary : Imm(7));
        var instructions = new List<Instruction>
        {
            new(0, OpCode.Move, klass, kind == "dynamic type" ? new MemoryOperand(new LocalVariable("object", new Register(null, "object"), type)) : type),
            read, new(2, kind == "zero flag" ? OpCode.IntegerCompareFlag : OpCode.CheckNotEqual,
                kind == "zero flag" ? [condition, status, Imm(0), Imm(32), Imm((int)IntegerFlag.Zero)] : [condition, kind == "direct" ? memory : status, Imm(0)]),
            new(3, OpCode.ConditionalJump, merge, condition), constructor,
            new(5, OpCode.Move, temporary, Imm(7)), new(6, OpCode.Jump, merge), merge,
        };
        if (kind == "zero flag")
        {
            // An extra boolean inversion makes the taken edge the completed path.
            var nonzero = new LocalVariable("nonzero", new Register(null, "nonzero"), app.SystemTypes.SystemBooleanType);
            instructions.Insert(3, new Instruction(20, OpCode.Not, nonzero, condition)); instructions[4].SetOperand(1, nonzero);
        }
        if (kind == "extra store") instructions.Insert(5, new Instruction(30, OpCode.Move, new MemoryOperand(addend: 0x1234), Imm(1)));
        if (kind == "extra load") instructions.Insert(5, new Instruction(30, OpCode.Move, temporary, new ArrayLength(new LocalVariable("array", new Register(null, "array")))));
        if (kind == "extra call") instructions.Insert(5, new Instruction(30, OpCode.CallVoid, Imm(0x1234)));
        var method = new InjectedMethodAnalysisContext(type, "Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        var cfg = method.ControlFlowGraph;
        var originalBlock = cfg.FindBlockByInstruction(constructor)!;
        if (kind is "different phi" or "same phi")
        {
            var block = cfg.FindBlockByInstruction(merge)!;
            var phi = new LocalVariable("phi", new Register(null, "phi"), app.SystemTypes.SystemInt32Type);
            block.Instructions.Insert(0, new Instruction(40, OpCode.Phi, new List<IOperand> { phi }.Concat(block.Predecessors
                .Select(p => ReferenceEquals(p, cfg.FindBlockByInstruction(instructions.First(i => i.OpCode == OpCode.ConditionalJump)))
                    ? (IOperand)Imm(kind == "different phi" ? 8 : 7) : temporary)).ToList()));
            merge.SetOperand(0, phi);
        }
        if (kind == "alternate entry")
        {
            var alternate = new Block { ID = 100, Successors = [originalBlock], Instructions = [new Instruction(50, OpCode.Jump, originalBlock)] };
            originalBlock.Predecessors.Add(alternate); cfg.Blocks.Add(alternate);
        }
        if (kind == "cycle") { originalBlock.Successors[0].Predecessors.Remove(originalBlock); originalBlock.Successors = [originalBlock]; }
        ClassInitializationGuardRecovery.Run(method, 0xe0);
        Assert.That(!ReferenceEquals(cfg.FindBlockByInstruction(constructor), originalBlock), Is.EqualTo(recovered));
        Assert.That(cfg.Instructions.Count(i => ReferenceEquals(i, constructor)), Is.EqualTo(1), "never erase or duplicate initialization");
        if (kind == "observed status") Assert.That(read.OpCode, Is.EqualTo(OpCode.Move), "keep the value captured before initialization");
        if (kind == "same phi") Assert.That(cfg.FindBlockByInstruction(merge)!.Instructions.Single(i => i.OpCode == OpCode.Phi).Operands, Has.Count.EqualTo(2));
    }

    [TestCase("normal", true)]
    [TestCase("narrow", false)]
    [TestCase("dynamic", false)]
    [TestCase("observed", false)]
    [TestCase("other owner", false)]
    [TestCase("uninitialized", false)]
    [TestCase("initialized", true)]
    [TestCase("own constructor", true)]
    [TestCase("other constructor", false)]
    public void StaticStoragePointersDisappearOnlyAfterExactFieldResolutionAndNoOtherReads(string kind, bool removed)
    {
        var type = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "StaticOwner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Static, type); type.Fields.Add(field);
        if (kind is "uninitialized" or "initialized" or "own constructor" or "other constructor")
            type.Methods.Add(new InjectedMethodAnalysisContext(type, ".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static, []));
        var owner = new LocalVariable("owner", new Register(null, "owner"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var storage = new LocalVariable("storage", new Register(null, "storage"), new StaticFieldStorageTypeAnalysisContext(type, type.DeclaringAssembly));
        var load = new Instruction(1, OpCode.Move, storage, new MemoryOperand(owner, addend: 0xb8) { WidthBits = kind == "narrow" ? 32 : 64 });
        var method = new InjectedMethodAnalysisContext(kind == "other constructor" ? app.SystemTypes.SystemObjectType : type,
            kind is "own constructor" or "other constructor" ? ".cctor" : "Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, owner, kind == "dynamic" ? new MemoryOperand(new LocalVariable("object", new Register(null, "object")))
                : kind == "other owner" ? app.SystemTypes.SystemObjectType : type), load,
            new Instruction(2, OpCode.Return, kind == "observed" ? storage : new FieldReference(field, storage, 0)),
        ]) };
        if (kind == "initialized") method.ControlFlowGraph!.FindBlockByInstruction(load)!.Instructions.Insert(1, new Instruction(20, OpCode.RunClassConstructor, type));
        StaticStorageReadRecovery.Run(method);
        Assert.That(load.OpCode == OpCode.Nop, Is.EqualTo(removed));
    }

    [TestCase(true, true)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    public void TailReturnClassInitializationGuardFoldsIntoUnconditionalInitializer(bool sameReturn, bool voidReturn)
    {
        var type = app.SystemTypes.SystemObjectType;
        var klass = new LocalVariable("class", new Register(null, "class"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var status = new LocalVariable("status", new Register(null, "status"), app.SystemTypes.SystemInt32Type);
        var zf = new LocalVariable("zf", new Register(null, "zf"), app.SystemTypes.SystemBooleanType);
        var nonzero = new LocalVariable("nonzero", new Register(null, "nonzero"), app.SystemTypes.SystemBooleanType);
        var constructor = new Instruction(5, OpCode.RunClassConstructor, type);
        var initRet = voidReturn ? new Instruction(6, OpCode.Return) : new Instruction(6, OpCode.Return, Imm(7));
        var mergeRet = voidReturn ? new Instruction(7, OpCode.Return) : new Instruction(7, OpCode.Return, Imm(sameReturn ? 7 : 9));
        var instructions = new List<Instruction>
        {
            new(0, OpCode.Move, klass, type),
            new(1, OpCode.Move, status, new MemoryOperand(klass, addend: 0xe0) { WidthBits = 32 }),
            new(2, OpCode.IntegerCompareFlag, zf, status, Imm(0), Imm(32), Imm((int)IntegerFlag.Zero)),
            new(3, OpCode.Not, nonzero, zf),
            new(4, OpCode.ConditionalJump, mergeRet, nonzero),
            constructor,
            initRet,
            mergeRet,
        };
        var method = new InjectedMethodAnalysisContext(type, "Run", voidReturn ? app.SystemTypes.SystemVoidType : app.SystemTypes.SystemInt32Type, MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        var cfg = method.ControlFlowGraph;
        var originalBlock = cfg.FindBlockByInstruction(constructor)!;
        ClassInitializationGuardRecovery.Run(method, 0xe0);
        var expectRecovered = voidReturn || sameReturn;
        Assert.That(!ReferenceEquals(cfg.FindBlockByInstruction(constructor), originalBlock), Is.EqualTo(expectRecovered));
        Assert.That(cfg.Instructions.Count(i => ReferenceEquals(i, constructor)), Is.EqualTo(1));
        if (expectRecovered)
            Assert.That(cfg.Instructions.Any(i => i.Operands.OfType<MemoryOperand>().Any(m => m.Addend == 0xe0)), Is.False);
    }

    [Test]
    public void PrimitiveStaticFieldsSuchAsIntPtrZeroResolveThroughStaticStorage()
    {
        var intPtr = app.SystemTypes.SystemIntPtrType;
        var zeroField = intPtr.Fields.FirstOrDefault(f => f.IsStatic && f.Name == "Zero");
        Assert.That(zeroField, Is.Not.Null);
        var storage = new LocalVariable("storage", new Register(null, "storage"), new StaticFieldStorageTypeAnalysisContext(intPtr, intPtr.DeclaringAssembly));
        var dest = new LocalVariable("zero", new Register(null, "zero"));
        var load = new Instruction(0, OpCode.Move, dest, new MemoryOperand(storage, addend: zeroField!.Offset) { WidthBits = 64 });
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", intPtr, MethodAttributes.Static, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([load, new Instruction(1, OpCode.Return, dest)]),
            Locals = [storage, dest],
        };
        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.True);
        Assert.That(load.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)load.Operands[1]).Field, Is.SameAs(zeroField));
    }

    [Test]
    public void ProducerRefinementOverridesBroadObjectParameterTypeOnSingleDefLocals()
    {
        var corlib = app.AssembliesByName["mscorlib"];
        var holder = new InjectedTypeAnalysisContext(corlib, "Tests", "Holder", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var target = new InjectedTypeAnalysisContext(corlib, "Tests", "Target", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Instance", target, FieldAttributes.Public | FieldAttributes.Static, holder, 0);
        holder.Fields.Add(field);

        var sink = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "TakeObject", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType]);

        var klass = new LocalVariable("klass", new Register(null, "klass"));
        var storage = new LocalVariable("storage", new Register(null, "storage"));
        var loaded = new LocalVariable("loaded", new Register(null, "loaded"));

        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        {
            Locals = [klass, storage, loaded],
            ControlFlowGraph = new ISILControlFlowGraph([
                new(0, OpCode.Move, klass, holder),
                new(1, OpCode.Move, storage, new MemoryOperand(klass, addend: 0xb8) { WidthBits = 64 }),
                new(2, OpCode.Move, loaded, new MemoryOperand(storage, addend: 0) { WidthBits = 64 }),
                new(3, OpCode.CallVoid, sink, loaded),
                new(4, OpCode.Return),
            ]),
        };

        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(loaded.Type, Is.SameAs(target), "static field producer type must refine broad System.Object call parameter");
    }

    [Test]
    public void ZeroProvenBranchEdgeFoldsIntegerExtractOnReferenceLocal()
    {
        var obj = new LocalVariable("obj", new Register(null, "rax"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var zf = new LocalVariable("zf", new Register(null, "zf"), app.SystemTypes.SystemBooleanType);
        var retBits = new LocalVariable("retBits", new Register(null, "retBits"), app.SystemTypes.SystemInt64Type);

        var extract = new Instruction(2, OpCode.IntegerExtract, retBits, obj, Imm(8), Imm(0), Imm(0));
        var nonZeroRet = new Instruction(4, OpCode.Return, Imm(1));
        var entry = new Block { ID = 0 };
        var guard = new Block { ID = 1, Instructions = [
            new(0, OpCode.IntegerTestFlag, zf, obj, obj, Imm(64), Imm(0)),
            new(1, OpCode.ConditionalJump, nonZeroRet, new LocalVariable("notZf", new Register(null, "notZf"), app.SystemTypes.SystemBooleanType)),
        ] };
        var notZf = (LocalVariable)guard.Instructions[1].Operands[1];
        guard.Instructions.Insert(1, new Instruction(10, OpCode.Not, notZf, zf));

        var zeroBlock = new Block { ID = 2, Instructions = [extract, new(3, OpCode.Return, retBits)] };
        var nonZeroBlock = new Block { ID = 3, Instructions = [nonZeroRet] };
        var exit = new Block { ID = 4 };

        entry.Successors = [guard]; guard.Predecessors = [entry];
        guard.Successors = [zeroBlock, nonZeroBlock]; zeroBlock.Predecessors = [guard]; nonZeroBlock.Predecessors = [guard];
        zeroBlock.Successors = [exit]; nonZeroBlock.Successors = [exit]; exit.Predecessors = [zeroBlock, nonZeroBlock];

        var cfg = new ISILControlFlowGraph([]);
        cfg.Blocks.Clear();
        cfg.Blocks.AddRange([entry, guard, zeroBlock, nonZeroBlock, exit]);
        cfg.EntryBlock = entry;
        cfg.ExitBlock = exit;

        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Check", app.SystemTypes.SystemBooleanType,
            MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [obj],
            Locals = [obj, zf, notZf, retBits],
            ControlFlowGraph = cfg,
        };

        Assert.That(IntegerSliceRecovery.Run(method), Is.True);
        Assert.That(extract.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(extract.Operands[1], Is.TypeOf<Immediate>());
        Assert.That(((Immediate)extract.Operands[1]).Value, Is.EqualTo(0));
    }

    private static Immediate Imm(long value) => new(value);
}
