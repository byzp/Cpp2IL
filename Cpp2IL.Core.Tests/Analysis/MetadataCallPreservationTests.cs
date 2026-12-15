using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;

namespace Cpp2IL.Core.Tests.Analysis;

public class MetadataCallPreservationTests
{
    private ApplicationAnalysisContext app = null!;
    private ulong literalSlot;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        literalSlot = app.LibCpp2IlContext.Metadata.metadataUsageDic![(uint)MetadataUsageType.StringLiteral]
            .Select(entry => app.Binary.GetRawMetadataUsage(entry.Key)).First(address => app.LibCpp2IlContext.GetLiteralByAddress(address) != null);
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void ARealLiteralSlotArgumentDoesNotAuthorizeErasingOrChangingACall(bool copiedAddress, bool managed)
    {
        const ulong target = 0x111100000;
        var result = new LocalVariable("result", new Register(null, "rax"));
        var address = new LocalVariable("address", new Register(null, "rcx"));
        var callee = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "ReadAndMutate", app.SystemTypes.SystemObjectType,
            MethodAttributes.Static, [app.SystemTypes.SystemUIntPtrType]);
        if (managed) app.MethodsByAddress[target] = [callee]; else app.MethodsByAddress.Remove(target);
        var pointer = new Immediate(unchecked((long)literalSlot));
        var call = new Instruction(1, OpCode.Call, new Immediate(unchecked((long)target)), result, copiedAddress ? address : pointer);
        var move = new Instruction(0, OpCode.Move, address, pointer);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph([move, call, new Instruction(2, OpCode.Return, result)]) };
        MetadataResolver.ResolveAll(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands[0], managed ? Is.SameAs(callee) : Is.TypeOf<Immediate>());
        Assert.That(call.Operands[1], Is.SameAs(result));
        Assert.That(call.Operands[2], Is.EqualTo(copiedAddress ? (IOperand)address : pointer));
        Assert.That(move.Operands[1], Is.EqualTo(pointer), "taking a slot address is not loading its string value");
        Assert.That(context.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Return), Is.True);
    }

    [TestCase("il2cpp_codegen_initialize_runtime_metadata")]
    [TestCase("il2cpp_codegen_initialize_method")]
    public void UnknownInitializationSlotsAndPre27IndexesMustRemainRealCalls(string name)
    {
        var result = new LocalVariable("result", new Register(null, "rax"));
        var address = new LocalVariable("address", new Register(null, "rcx"));
        var call = new Instruction(0, OpCode.Call, new StringLiteral(name), result, address);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]) };
        var operands = call.Operands.ToArray();
        MetadataInitGuardRemover.RewriteUnguardedInits(context);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands, Is.EqualTo(operands));
    }

    [Test]
    public void InlineInitializerReturnsAValueNotAnUnknownSlotAddress()
    {
        var keys = app.GetOrCreateKeyFunctionAddresses();
        var target = keys.il2cpp_codegen_initialize_runtime_metadata != 0 ? keys.il2cpp_codegen_initialize_runtime_metadata : keys.il2cpp_codegen_initialize_method;
        Assert.That(target, Is.Not.EqualTo(0UL));
        var original = keys.il2cpp_codegen_initialize_runtime_metadata_inline;
        keys.il2cpp_codegen_initialize_runtime_metadata_inline = target;
        var result = new LocalVariable("result", new Register(null, "rax"));
        var address = new LocalVariable("address", new Register(null, "rcx"));
        var call = new Instruction(0, OpCode.Call, new Immediate(unchecked((long)target)), result, address);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]) };
        try { MetadataResolver.ResolveAll(context); }
        finally { keys.il2cpp_codegen_initialize_runtime_metadata_inline = original; }
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands[1], Is.SameAs(result)); Assert.That(call.Operands[2], Is.SameAs(address));
    }
}
