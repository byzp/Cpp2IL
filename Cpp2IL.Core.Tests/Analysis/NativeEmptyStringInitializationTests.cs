using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.Loader;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeEmptyStringInitializationTests
{
    private const ulong Slot = 0x2000, Flag = 0x1000;
    private ApplicationAnalysisContext app = null!;
    private InjectedTypeAnalysisContext owner = null!;
    private MethodAnalysisContext getter = null!;
    private MethodAnalysisContext instanceGetter = null!;

    [SetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        MetadataInitializationFlagRecovery.Install(app, [Flag]);
        owner = app.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName].InjectType("Tests", "Calls",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.BeforeFieldInit);
        getter = owner.InjectMethodContext("Getter", app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static);
        instanceGetter = owner.InjectMethodContext("InstanceGetter", app.SystemTypes.SystemStringType, MethodAttributes.Public);
        NativeEmptyStringGetterRecovery.Install(app, [(getter, Slot, 0, MetadataInitializationFlagRecovery.GetField(app, Flag)!),
            (instanceGetter, Slot, 0, MetadataInitializationFlagRecovery.GetField(app, Flag)!)]);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OrdinaryInitializerAndGetterShareNativeSlotAndCacheThroughUnchangedCSharp(bool reload)
    {
        var context = owner.InjectMethodContext(reload ? "Reload" : "Captured", app.SystemTypes.SystemStringType,
            MethodAttributes.Public | MethodAttributes.Static, app.SystemTypes.SystemStringType);
        var result = Value("result");
        var ignored = Value("ignored"); ignored.ParameterIndex = 0;
        var call = Call(reload ? null : result, new Immediate((long)Slot), ignored);
        context.Locals = [result, ignored];
        context.ControlFlowGraph = new ISILControlFlowGraph(reload
            ? [call, new Instruction(1, OpCode.MemoryBarrier), new Instruction(2, OpCode.Move, result, Memory()), new Instruction(3, OpCode.Return, result)]
            : [call, new Instruction(1, OpCode.Return, result)]);
        NativeEmptyStringInitializationRecovery.Run(context);
        Assert.That(call.Operands[0], Is.TypeOf<InjectedMethodAnalysisContext>());
        Assert.That(call.Operands.Count, Is.EqualTo(reload ? 1 : 2));
        Assert.That(context.ControlFlowGraph.Instructions.First(instruction => instruction.IsCall), Is.SameAs(call));
        if (reload)
        {
            Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.MemoryBarrier), Is.True);
            Assert.That(context.ControlFlowGraph.Instructions.Single(instruction => instruction.OpCode == OpCode.Move).Operands[1], Is.TypeOf<FieldReference>());
        }
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var emitter = new Emitter();
        emitter.Fill(getter);
        emitter.Fill(instanceGetter);
        foreach (var initializer in owner.DeclaringAssembly.Types.SelectMany(type => type.Methods).Where(method => method.Name.StartsWith("InitializeSlot_")))
            emitter.Fill(initializer);
        IlGenerator.GenerateIl(context, context.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var assembly = owner.DeclaringAssembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        foreach (var bytes in new[] { binary, rebuilt })
        {
            var loader = new AssemblyLoadContext("Initializer" + Guid.NewGuid().ToString("N"), true);
            var loaded = loader.LoadFromStream(new MemoryStream(bytes));
            var run = loaded.GetType(owner.FullName)!.GetMethod(context.Name)!;
            var get = loaded.GetType(owner.FullName)!.GetMethod("Getter")!;
            var fields = loaded.GetType("Cpp2ILInjected.EmptyStringMetadata")!;
            var slot = fields.GetField("Slot_2000")!; var cache = fields.GetField("Literal_0")!;
            var flag = loaded.GetType("Cpp2ILInjected.MetadataInitializationFlags")!.GetField("Flag_1000")!;
            Assert.That(run.Invoke(null, ["unused"]), Is.SameAs(string.Empty));
            Assert.That(slot.GetValue(null), Is.SameAs(string.Empty)); Assert.That(cache.GetValue(null), Is.SameAs(string.Empty));
            Assert.That(flag.GetValue(null), Is.EqualTo((byte)0), "the caller owns its separate guard publication");
            Assert.That(get.Invoke(null, null), Is.SameAs(string.Empty)); Assert.That(flag.GetValue(null), Is.EqualTo((byte)1));
            var existing = new string('x', 3); var cached = new string('c', 2);
            slot.SetValue(null, existing); cache.SetValue(null, cached);
            Assert.That(run.Invoke(null, [null]), Is.SameAs(existing));
            Assert.That(slot.GetValue(null), Is.SameAs(existing)); Assert.That(cache.GetValue(null), Is.SameAs(cached));
            slot.SetValue(null, null);
            Assert.That(run.Invoke(null, [null]), Is.SameAs(cached)); Assert.That(slot.GetValue(null), Is.SameAs(cached));
            slot.SetValue(null, null); cache.SetValue(null, null);
            Parallel.For(0, 128, _ => Assert.That(run.Invoke(null, [null]), Is.SameAs(string.Empty)));
            Assert.That(slot.GetValue(null), Is.SameAs(cache.GetValue(null)));
            loader.Unload();
        }
    }

    [Test]
    public void ACompleteInstanceGetterKeepsItsBodyWithoutIntroducingAReceiverRead()
    {
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var emitter = new Emitter(); emitter.Fill(getter); emitter.Fill(instanceGetter);
        foreach (var initializer in owner.DeclaringAssembly.Types.SelectMany(type => type.Methods).Where(method => method.Name.StartsWith("InitializeSlot_")))
            emitter.Fill(initializer);
        var assembly = owner.DeclaringAssembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        foreach (var bytes in new[] { binary, rebuilt })
        {
            var loader = new AssemblyLoadContext("InstanceGetter" + Guid.NewGuid().ToString("N"), true);
            var loaded = loader.LoadFromStream(new MemoryStream(bytes));
            var type = loaded.GetType(owner.FullName)!;
            var method = type.GetMethod(instanceGetter.Name)!;
            var direct = new DynamicMethod("Direct", typeof(string), [typeof(object)], loaded.ManifestModule, true);
            var il = direct.GetILGenerator(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Castclass, type); il.Emit(OpCodes.Call, method); il.Emit(OpCodes.Ret);
            var run = (Func<object?, string?>)direct.CreateDelegate(typeof(Func<object, string>));
            Assert.That(run(null), Is.SameAs(string.Empty));
            Assert.That(run(System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type)), Is.SameAs(string.Empty));
            var existing = new string('x', 3);
            loaded.GetType("Cpp2ILInjected.EmptyStringMetadata")!.GetField("Slot_2000")!.SetValue(null, existing);
            Assert.That(run(null), Is.SameAs(existing));
            loader.Unload();
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AReloadNeedsInitializationOnEveryIncomingPath(bool initializeOtherPath)
    {
        var context = Context("Branch"); var value = Value("result"); var condition = Value("condition");
        var load = new Instruction(4, OpCode.Move, value, Memory());
        var other = initializeOtherPath ? Call(null, new Immediate((long)Slot)) : new Instruction(3, OpCode.Nop); other.Index = 3;
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.ConditionalJump, other, condition), Call(null, new Immediate((long)Slot)), new Instruction(2, OpCode.Jump, load),
            other, load, new Instruction(5, OpCode.Return, value)]);
        NativeEmptyStringInitializationRecovery.Run(context);
        Assert.That(load.Operands[1], initializeOtherPath ? Is.TypeOf<FieldReference>() : Is.TypeOf<MemoryOperand>());
        MetadataResolver.ResolveAll(context);
        Assert.That(load.Operands[1], initializeOtherPath ? Is.TypeOf<FieldReference>() : Is.TypeOf<MemoryOperand>(),
            "an encoded, unproven native pointer must not become an interned literal");
    }

    [TestCase("call")]
    [TestCase("indirect call")]
    [TestCase("constructor")]
    [TestCase("class initializer")]
    [TestCase("byte write")]
    [TestCase("overlap write")]
    [TestCase("indirect write")]
    public void UnprovenEffectsInvalidateInitializedSlotFacts(string effect)
    {
        var context = Context("Effects"); var result = Value("result");
        var instruction = effect switch
        {
            "call" => new Instruction(1, OpCode.CallVoid, new StringLiteral("Unknown")),
            "indirect call" => new Instruction(1, OpCode.IndirectCall, new Immediate(0x1234), result),
            "constructor" => new Instruction(1, OpCode.Newobj, result, app.SystemTypes.SystemObjectType),
            "class initializer" => new Instruction(1, OpCode.RunClassConstructor, app.SystemTypes.SystemObjectType),
            "byte write" => new Instruction(1, OpCode.Move, Memory(8), new Immediate(0)),
            "overlap write" => new Instruction(1, OpCode.Move, new MemoryOperand(null, null, (long)Slot - 4) { WidthBits = 64 }, new Immediate(0)),
            _ => new Instruction(1, OpCode.Move, new MemoryOperand(Value("pointer"), null, 0) { WidthBits = 64 }, new Immediate(0)),
        };
        var load = new Instruction(2, OpCode.Move, result, Memory());
        context.ControlFlowGraph = new ISILControlFlowGraph([Call(null, new Immediate((long)Slot)), instruction, load, new Instruction(3, OpCode.Return, result)]);
        NativeEmptyStringInitializationRecovery.Run(context);
        Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [TestCase("unknown slot")]
    [TestCase("interior")]
    [TestCase("dynamic address")]
    [TestCase("effectful argument")]
    [TestCase("wrong register")]
    [TestCase("hidden result")]
    [TestCase("virtual")]
    [TestCase("numeric result")]
    [TestCase("other initializer")]
    public void UnprovenCallsKeepAllOriginalOperands(string change)
    {
        var context = Context("Unproven"); var result = Value("result");
        var call = Call(result, new Immediate((long)Slot));
        switch (change)
        {
            case "unknown slot": call.SetOperand(2, new Immediate(0x1234)); break;
            case "interior": call.SetOperand(2, new Immediate((long)Slot + 1)); break;
            case "dynamic address": call.SetOperand(2, Value("address")); break;
            case "effectful argument": call.AddOperands([Memory()]); break;
            case "wrong register": call.NativeArgumentRegisters = ["rdx"]; break;
            case "hidden result": call.HasNativeReturnBuffer = true; break;
            case "virtual": call.IsVirtualCall = true; break;
            case "numeric result": result.Type = app.SystemTypes.SystemInt64Type; break;
            case "other initializer": call.SetOperand(0, new StringLiteral("il2cpp_codegen_initialize_method")); break;
        }
        var operands = call.Operands.ToArray(); var registers = call.NativeArgumentRegisters;
        context.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]);
        NativeEmptyStringInitializationRecovery.Run(context);
        Assert.That(call.Operands, Is.EqualTo(operands)); Assert.That(call.NativeArgumentRegisters, Is.SameAs(registers));
    }

    [Test]
    public void SlotReadsBeforeInitializationAndNarrowReadsRemainNative()
    {
        var context = Context("Reads"); var before = new Instruction(0, OpCode.Move, Value("before"), Memory());
        var narrow = new Instruction(2, OpCode.Move, Value("narrow"), Memory(32));
        var after = new Instruction(3, OpCode.Move, Value("after"), Memory());
        context.ControlFlowGraph = new ISILControlFlowGraph([before, Call(null, new Immediate((long)Slot)), narrow, after, new Instruction(4, OpCode.Return)]);
        NativeEmptyStringInitializationRecovery.Run(context); MetadataResolver.ResolveAll(context);
        Assert.That(before.Operands[1], Is.TypeOf<MemoryOperand>()); Assert.That(narrow.Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(after.Operands[1], Is.TypeOf<FieldReference>());
    }

    private MethodAnalysisContext Context(string name) => owner.InjectMethodContext(name, app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static);
    private static LocalVariable Value(string name) => new(name, new Register(null, name));
    private static MemoryOperand Memory(int width = 64) => new(null, null, (long)Slot) { WidthBits = width };
    private static Instruction Call(LocalVariable? result, params IOperand[] arguments)
    {
        var call = result == null ? new Instruction(0, OpCode.CallVoid, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"))
            : new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"), result);
        call.AddOperands(arguments); return call;
    }
    private sealed class Emitter : AsmResolverDllOutputFormatIlRecovery
    {
        internal void Fill(MethodAnalysisContext context) => FillMethodBody(context.GetExtraData<MethodDefinition>("AsmResolverMethod")!, context);
    }
}
