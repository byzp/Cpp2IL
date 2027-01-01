using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeGenericWideChunkTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void LargerSharedGenericValueRetainsItsOriginalVectorChunk(bool store)
    {
        var fixture = Fixture(true, false);
        Assert.That(TypeSizes.UnboxedSize(fixture.Value, 8), Is.Zero);
        Assert.That(TypeSizes.UnboxedSizeInCaller(fixture.Value, 8, fixture.Caller), Is.EqualTo(24));
        var receiver = new LocalVariable("value", new Register(null, "rcx"), fixture.Value.MakeByReferenceType());
        var vector = new LocalVariable("vector", new Register(null, "xmm0"));
        var memory = new MemoryOperand(receiver) { WidthBits = 128 };
        var instruction = store ? new Instruction(0, OpCode.Move, memory, vector)
            : new Instruction(0, OpCode.Move, vector, memory);
        fixture.Caller.ControlFlowGraph = new ISILControlFlowGraph([instruction, new Instruction(1, OpCode.Return)]);
        Assert.That(MetadataResolver.ResolveFieldOffsets(fixture.Caller), Is.False);
        Assert.That(instruction.Operands[store ? 0 : 1], Is.EqualTo(memory));
    }

    [TestCase(false, false)]
    [TestCase(true, true)]
    public void UnknownGenericLayoutDoesNotAcquireSharedCallerSize(bool shared, bool foreign)
    {
        var fixture = Fixture(shared, foreign);
        Assert.That(TypeSizes.UnboxedSizeInCaller(fixture.Value, 8, fixture.Caller), Is.Zero);
        var receiver = new LocalVariable("value", new Register(null, "rcx"), fixture.Value.MakeByReferenceType());
        var vector = new LocalVariable("vector", new Register(null, "xmm0"));
        var instruction = new Instruction(0, OpCode.Move, vector, new MemoryOperand(receiver) { WidthBits = 128 });
        fixture.Caller.ControlFlowGraph = new ISILControlFlowGraph([instruction, new Instruction(1, OpCode.Return)]);
        Assert.Throws<DecompilerException>(() => MetadataResolver.ResolveFieldOffsets(fixture.Caller));
        Assert.That(instruction.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [TestCase(true, false)]
    [TestCase(false, false)]
    [TestCase(true, true)]
    public void EnumeratorLayoutRetainsOpenFieldTypesOnlyInTheirSharedCaller(bool shared, bool foreign)
    {
        var fixture = Fixture(shared, foreign, true);
        var definition = fixture.Value.AppContext.AssembliesByName["mscorlib"]
            .GetTypeByFullName("System.Collections.Generic.Dictionary`2+Enumerator")!;
        var type = new GenericInstanceTypeAnalysisContext(definition, fixture.Value.GenericArguments);
        var layout = NativeCollectionEnumeratorInitialization.Layout(type, fixture.Caller);
        if (!shared || foreign)
        {
            Assert.That(layout, Is.Null);
            return;
        }
        Assert.That(layout, Is.Not.Null);
        Assert.That(layout!.Current.FieldType, Is.TypeOf<GenericInstanceTypeAnalysisContext>());
        var pair = (GenericInstanceTypeAnalysisContext)layout.Current.FieldType;
        Assert.That(pair.GenericArguments, Is.EqualTo(type.GenericArguments));
        Assert.That(layout.Current.Offset, Is.EqualTo(16));
        Assert.That(layout.ReturnKind!.Offset, Is.EqualTo(32));
        Assert.That(TypeSizes.UnboxedSizeInCaller(type, 8, fixture.Caller), Is.EqualTo(40));
    }

    private static (MethodAnalysisContext Caller, GenericInstanceTypeAnalysisContext Value) Fixture(bool shared, bool foreign, bool modern = false)
    {
        var app = modern ? TestGameLoader.LoadSimple2022Game() : TestGameLoader.LoadSimple2019Game();
        Assert.That(app.Binary.PointerSizeBytes, Is.EqualTo(8));
        var core = app.AssembliesByName["mscorlib"];
        var definition = core.GetTypeByFullName("System.Collections.Generic.Dictionary`2+KeyCollection+Enumerator")!;
        Assert.That(definition, Is.Not.Null);
        var owner = app.SystemTypes.SystemObjectType;
        var method = new InjectedMethodAnalysisContext(owner, "Copy", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        var parameterOwner = foreign ? new InjectedMethodAnalysisContext(owner, "Foreign", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, []) : method;
        var key = new GenericParameterTypeAnalysisContext("TKey", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, parameterOwner);
        var value = new GenericParameterTypeAnalysisContext("TValue", 1, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, parameterOwner);
        parameterOwner.GenericParameters.AddRange([key, value]);
        MethodAnalysisContext caller = shared ? new OpenGenericSharedMethodAnalysisContext(method, 1) : method;
        return (caller, new GenericInstanceTypeAnalysisContext(definition, [key, value]));
    }
}
