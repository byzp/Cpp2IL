using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NonNullReceiverProofTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void GuardedIncomingCopiesKeepPrivateCallEffectsAndNullTimingInCilAndCSharp(bool useFieldRead)
    {
        var fixture = new Fixture(useFieldRead ? "read" : "guard");
        var target = fixture.Target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        var field = fixture.Seed.GetExtraData<FieldDefinition>("AsmResolverField")!;
        var count = fixture.Count.GetExtraData<FieldDefinition>("AsmResolverField")!;
        target.CilMethodBody = new CilMethodBody();
        var il = target.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, field); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ret);
        RecoveredMethodAccessors.Prepare(fixture.App);
        var method = fixture.Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        IlGenerator.GenerateIl(fixture.Context, method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Assembly.Load(bytes);
            var owner = loaded.GetType("Tests.Owner")!;
            var first = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(owner);
            var second = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(owner);
            owner.GetField("Seed")!.SetValue(first, 19); owner.GetField("Seed")!.SetValue(second, 41);
            var trace = owner.GetField("Count")!;
            var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var choose in new[] { false, true })
            foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue })
            {
                trace.SetValue(null, 0);
                object[] arguments = [first, second, choose, value];
                Assert.That(run.Invoke(null, arguments), Is.EqualTo(unchecked(value + 1 + (choose ? 41 : 19))));
                Assert.That(arguments[3], Is.EqualTo(unchecked(value + 1)));
                Assert.That(trace.GetValue(null), Is.EqualTo(1));
            }
            foreach (var choose in new[] { false, true })
            {
                trace.SetValue(null, 0);
                var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [choose ? first : null, choose ? null : second, choose, 5]));
                Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                Assert.That(trace.GetValue(null), Is.EqualTo(0), "the selected incoming path faults before entering the private method");
            }
            Assert.That(owner.GetMethod("Update", BindingFlags.NonPublic | BindingFlags.Instance)!.IsPrivate, Is.True);
        }
    }

    [TestCase("unchecked")]
    [TestCase("stale")]
    [TestCase("escaped")]
    [TestCase("loop null")]
    [TestCase("loop unchecked entry")]
    public void AnUnprovenIncomingValueCannotMoveThePrivateCallsNullFault(string reason)
    {
        var fixture = new Fixture(reason);
        Assert.That(NonNullReceiverProof.Prove(fixture.Context, fixture.Call, fixture.Receiver), Is.False);
        RecoveredMethodAccessors.Prepare(fixture.App);
        Assert.That(() => RecoveredMethodAccessors.GetDescriptor(fixture.Target,
            fixture.Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!, false, fixture.Context, fixture.Call),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("non-null receiver timing"));
    }

    [Test]
    public void ALoopKeepsItsCheckedReceiverOnlyWhenEveryBackedgePreservesIt()
    {
        var fixture = new Fixture("loop checked");
        Assert.That(NonNullReceiverProof.Prove(fixture.Context, fixture.Call, fixture.Receiver), Is.True);
    }

    private sealed class Fixture
    {
        internal readonly ApplicationAnalysisContext App;
        internal readonly AssemblyAnalysisContext Assembly;
        internal readonly MethodAnalysisContext Context, Target;
        internal readonly FieldAnalysisContext Seed, Count;
        internal readonly LocalVariable Receiver;
        internal readonly Instruction Call;

        internal Fixture(string kind)
        {
            App = TestGameLoader.LoadSimple2019Game();
            Assembly = App.InjectAssembly("ReceiverMerge" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var owner = Assembly.InjectType("Tests", "Owner", App.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Seed = owner.InjectFieldContext("Seed", App.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            Count = owner.InjectFieldContext("Count", App.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static);
            var reference = new ByRefTypeAnalysisContext(App.SystemTypes.SystemInt32Type);
            Target = owner.InjectMethodContext("Update", App.SystemTypes.SystemInt32Type, MethodAttributes.Private, reference);
            var calls = Assembly.InjectType("Tests", "Calls", App.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Context = calls.InjectMethodContext("Run", App.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
                owner, owner, App.SystemTypes.SystemBooleanType, reference);
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(App);
            var first = new LocalVariable("first", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
            var second = new LocalVariable("second", new Register(null, "rdx"), owner) { ParameterIndex = 1 };
            var choose = new LocalVariable("choose", new Register(null, "r8"), App.SystemTypes.SystemBooleanType) { ParameterIndex = 2 };
            var input = new LocalVariable("input", new Register(null, "r9"), reference) { ParameterIndex = 3 };
            Receiver = new LocalVariable("receiver", new Register(null, "rdi"), owner);
            var result = new LocalVariable("result", new Register(null, "rax"), App.SystemTypes.SystemInt32Type);
            Call = new Instruction(10, OpCode.Call, Target, result, Receiver, input);
            var condition = new LocalVariable("null", new Register(null, "ZF"), App.SystemTypes.SystemBooleanType);
            var fail = new Instruction(13, OpCode.Throw, new Immediate(0));
            var secondCheck = new Instruction(5, OpCode.IntegerTestFlag, condition, second, second, new Immediate(64), new Immediate((int)IntegerFlag.Zero));
            var body = new System.Collections.Generic.List<Instruction> { new(0, OpCode.ConditionalJump, secondCheck, choose) };
            if (kind == "read") body.Add(new Instruction(1, OpCode.Move, new LocalVariable("seed", new Register(null, "seed"), App.SystemTypes.SystemInt32Type), new FieldReference(Seed, first, Seed.Offset)));
            else if (kind is not ("unchecked" or "loop unchecked entry")) body.Add(new Instruction(1, OpCode.NullCheck, first));
            if (kind == "escaped") body.Add(new Instruction(2, OpCode.Move, new LocalVariable("address", new Register(null, "address"), new ByRefTypeAnalysisContext(owner)), new AddressOf(first)));
            body.Add(new Instruction(3, OpCode.Move, Receiver, first)); body.Add(new Instruction(4, OpCode.Jump, Call));
            body.Add(secondCheck);
            if (kind == "stale") body.Add(new Instruction(6, OpCode.Move, second, new Immediate(0)));
            body.Add(new Instruction(7, OpCode.ConditionalJump, fail, condition));
            body.Add(new Instruction(8, OpCode.Move, Receiver, second)); body.Add(new Instruction(9, OpCode.Jump, Call));
            body.Add(Call);
            if (kind.StartsWith("loop", StringComparison.Ordinal))
            {
                if (kind == "loop null") body.Add(new Instruction(11, OpCode.Move, Receiver, new Immediate(0)));
                body.Add(new Instruction(12, OpCode.ConditionalJump, Call, choose));
            }
            body.Add(new Instruction(14, OpCode.Return, result)); body.Add(fail);
            Context.ControlFlowGraph = new ISILControlFlowGraph(body);
        }
    }
}
