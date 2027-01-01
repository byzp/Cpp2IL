using System;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeDirectMethodThunksTests
{
    [TestCase("E9FB0F0000", true)]
    [TestCase("E8FB0F0000", false)]
    [TestCase("E9FA0F0000", false)]
    [TestCase("90E9FA0F00", false)]
    [TestCase("FF25FB0F00", false)]
    [TestCase("EBFECCCCCC", false)]
    [TestCase("E9FB0F00", false)]
    public void OnlyCompleteDirectJumpForwardsTheExactEntry(string hex, bool expected)
    {
        var bytes = Convert.FromHexString(hex);
        Assert.That(NativeDirectMethodThunks.Matches(0x1000, 0x2000,
            (address, size) => address == 0x1000 && size == 5 ? bytes : null), Is.EqualTo(expected));
        Assert.That(NativeDirectMethodThunks.Matches(0x1000, 0x2000, (_, _) => null), Is.False);
        Assert.That(NativeDirectMethodThunks.Matches(0x1000, 0x1000, (_, _) => bytes), Is.False);
    }

    [TestCase("valid", true)]
    [TestCase("wrong entry", false)]
    [TestCase("wrong slot", false)]
    [TestCase("repeated input", false)]
    [TestCase("memory observer", false)]
    [TestCase("wrong return register", false)]
    [TestCase("virtual", false)]
    [TestCase("nonreturning", false)]
    [TestCase("return buffer", false)]
    [TestCase("indirect", false)]
    [TestCase("missing identities", false)]
    [TestCase("missing input", false)]
    [TestCase("duplicate identities", false)]
    public void MetadataCanOnlyBootstrapAnExactArgumentFreeStaticCall(string mutation, bool expected)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var target = app.ConcreteGenericMethodsByRef.Values.First(method => method.IsStatic && !method.IsAbstract
            && !method.IsPartialInstantiation && method.Parameters.Count == 0 && !method.IsVoid
            && method.DeclaringType != null && MetadataValueProof.IsClosedClassToken(method.DeclaringType)
            && method.TypeGenericParameters.Concat(method.MethodGenericParameters).All(MetadataValueProof.IsClosedClassToken)
            && RuntimeGenericMethodResolution.Resolve(method.BaseMethodContext, method.TypeGenericParameters.ToArray(),
                method.MethodGenericParameters.ToArray()) is ConcreteGenericMethodAnalysisContext
                { NativeEntryRegistration: { GenericVariantPtr: not 0, AdjustorThunkPtr: 0 }, ReturnType.IsValueType: false });
        var metadata = new LocalVariable("metadata", new Register(null, "rax"));
        var result = new LocalVariable("result", new Register(null, "rax"));
        var call = new Instruction(1, OpCode.Call, new Immediate(0x1000), result, metadata)
        { NativeArgumentRegisters = ["rcx"] };
        switch (mutation)
        {
            case "wrong slot": call.NativeArgumentRegisters = ["rdx"]; break;
            case "repeated input": call.AddOperands([metadata]); call.NativeArgumentRegisters.Add("rdx"); break;
            case "memory observer": call.AddOperands([new MemoryOperand(metadata) { WidthBits = 64 }]); call.NativeArgumentRegisters.Add("rdx"); break;
            case "wrong return register": call.SetOperand(1, new LocalVariable("wrong", new Register(null, "xmm0"))); break;
            case "virtual": call.IsVirtualCall = true; break;
            case "nonreturning": call.IsNonReturning = true; break;
            case "return buffer": call.HasNativeReturnBuffer = true; break;
            case "indirect": call.OpCode = OpCode.IndirectCall; break;
            case "missing identities": call.NativeArgumentRegisters = null; break;
            case "missing input": call.RemoveOperandAt(2); break;
            case "duplicate identities": call.AddOperands([new Immediate(0)]); call.NativeArgumentRegisters.Add("rcx"); break;
        }
        var before = call.ToString();
        Assert.That(RuntimeMetadataInitializationRecovery.IsStaticMethodInfoConsumer(call, metadata, target,
            (entry, destination) => mutation != "wrong entry" && entry == 0x1000 && destination != 0), Is.EqualTo(expected));
        Assert.That(call.ToString(), Is.EqualTo(before), "the consumer proof must not mutate a native call");
        Assert.That(metadata.Type, Is.Null, "unproved metadata must remain untyped");
    }
}
