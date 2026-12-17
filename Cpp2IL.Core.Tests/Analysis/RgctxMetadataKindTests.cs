using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class RgctxMetadataKindTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase(Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CLASS)]
    [TestCase(Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_TYPE)]
    public void RealGenericMetadataKeepsClassAndTypePointersDistinct(Il2CppRGCTXDataType kind)
    {
        var owner = app.AllTypes.SelectMany(type => type.Methods).First(method => method.Definition is { } definition
            && (method.GenericParameters.Count > 0 || method.DeclaringType?.GenericParameters.Count > 0)
            && definition.RgctXs.Any(entry => entry.type == kind));
        var entries = owner.Definition!.RgctXs;
        var index = System.Array.FindIndex(entries, entry => entry.type == kind);
        var table = new LocalVariable("rgctx", new Register(null, "table"), new MethodRgctxTableTypeAnalysisContext(owner, owner.CustomAttributeAssembly));
        var target = new LocalVariable("target", new Register(null, "rdx"));
        var value = new LocalVariable("value", new Register(null, "rcx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"));
        var load = new Instruction(0, OpCode.Move, target, new MemoryOperand(table, addend: index * (app.Binary.is32Bit ? 4 : 8)));
        var call = new Instruction(1, OpCode.Call, new StringLiteral(nameof(BaseKeyFunctionAddresses.il2cpp_vm_object_is_inst)), result, value, target);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Test", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            Locals = [table, target, value, result], ParameterLocals = [value],
            ControlFlowGraph = new ISILControlFlowGraph([load, call, new Instruction(2, OpCode.Return, result)]),
        };

        Assert.That(RgctxResolver.Run(context), Is.True);
        if (kind == Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CLASS)
            Assert.That(load.Operands[1], Is.TypeOf<RuntimeClassTypeAnalysisContext>());
        else
            Assert.That(load.Operands[1], Is.TypeOf<RuntimeTypeMetadataAnalysisContext>());

        KeyFunctionRecovery.Run(context);
        Assert.That(call.OpCode, Is.EqualTo(kind == Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CLASS ? OpCode.IsInst : OpCode.Call));
    }
}
