using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativePackedByteConversionProofTests
{
    private const string Outlined = "488bc448895010534881ec80000000f30f1001488bd90f2970e80f57f60f2ff00f2978d8f30f103d085dce06440f2940c8440f2948b8440f2950a8440f295898770a0f2fc776080f28c7eb030f57c0f3440f101da866ce06f3410f59c3e87e2c9bff440f28d0f30f1043040f2ff0770a0f2fc776080f28c7eb030f57c0f3410f59c3e8592c9bff440f28c8f30f1043080f2ff0770a0f2fc776080f28c7eb030f57c0f3410f59c3e8342c9bff440f28c0f30f10430c0f2ff0770a0f2fc776080f28c7eb030f57c0f3410f59c3e80f2c9bfff3440f2cc0f3410f2cd0448884249b000000f3410f2cc98894249a000000f3410f2cc2888c2499000000888424980000008b8424980000000f287424700f287c2460440f28442450440f284c2440440f28542430440f285c24204881c4800000005bc3";
    private const string Canonical = "40534881ec80000000f30f1001488bd90f297424700f57f60f2ff00f297c2460f30f103d9c3d2c01440f29442450440f294c2440440f29542430440f295c2420770a0f2fc776080f28c7eb030f57c0f3440f101d38472c01f3410f59c3e80e0df9f9440f28d0f30f1043040f2ff0770a0f2fc776080f28c7eb030f57c0f3410f59c3e8e90cf9f9440f28c8f30f1043080f2ff0770a0f2fc776080f28c7eb030f57c0f3410f59c3e8c40cf9f9440f28c0f30f10430c0f2ff0770a0f2fc776080f28c7eb030f57c0f3410f59c3e89f0cf9f9f3440f2cc0f3410f2cd04488842493000000f3410f2cc988942492000000f3410f2cc2888c2491000000888424900000008b8424900000000f287424700f287c2460440f28442450440f284c2440440f28542430440f285c24204881c4800000005bc3";
    private const ulong OutlinedAddress = 0x180655940;
    private const ulong CanonicalAddress = 0x1860778B0;

    [TestCase("", true)]
    [TestCase("component", false)]
    [TestCase("clamp branch", false)]
    [TestCase("clamp register", false)]
    [TestCase("clamp constant", false)]
    [TestCase("scale constant", false)]
    [TestCase("rounding call", false)]
    [TestCase("rounding order", false)]
    [TestCase("pack order", false)]
    [TestCase("pack offset", false)]
    [TestCase("pack width", false)]
    [TestCase("output read", false)]
    [TestCase("spill address", false)]
    [TestCase("spill register", false)]
    [TestCase("save register", false)]
    [TestCase("restore register", false)]
    [TestCase("save address", false)]
    [TestCase("restore address", false)]
    [TestCase("stack frame", false)]
    [TestCase("return", false)]
    [TestCase("extra effect", false)]
    [TestCase("truncated", false)]
    public void CompleteConversionMustPreserveEveryPathAndEffect(string mismatch, bool expected)
    {
        var body = Decode(Outlined, OutlinedAddress);
        var canonical = Decode(Canonical, CanonicalAddress);
        var index = 0;
        switch (mismatch)
        {
            case "component": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Movss && i.MemoryBase == Register.RBX); break;
            case "clamp branch": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Ja); break;
            case "clamp register": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Comiss); break;
            case "clamp constant": index = body.FindIndex(i => i.IsIPRelativeMemoryOperand); break;
            case "scale constant": index = body.FindLastIndex(i => i.IsIPRelativeMemoryOperand); break;
            case "rounding call": index = body.FindIndex(i => i.FlowControl == FlowControl.Call); break;
            case "rounding order": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Movaps && i.Op0Register == Register.XMM10); break;
            case "pack order": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Cvttss2si && i.Op0Register == Register.ECX); break;
            case "pack offset": case "pack width": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Mov && i.Op1Register == Register.R8L); break;
            case "output read": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Mov && i.Op0Register == Register.EAX && i.Op1Kind == OpKind.Memory); break;
            case "spill address": case "spill register": index = 1; break;
            case "save register": case "save address": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Movaps && i.Op1Register == Register.XMM6); break;
            case "restore register": case "restore address": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Movaps && i.Op0Register == Register.XMM6); break;
            case "stack frame": index = body.FindIndex(i => i.Mnemonic == Mnemonic.Add && i.Op0Register == Register.RSP); break;
            case "return": index = body.Count - 1; break;
            case "extra effect": body.Insert(body.Count - 1, Instruction.Create(Code.Mov_rm32_r32, Register.EAX, Register.ECX)); break;
            case "truncated": body.RemoveAt(body.Count - 1); break;
        }
        if (mismatch is not ("" or "extra effect" or "truncated"))
        {
            var instruction = body[index];
            if (mismatch is "component" or "pack offset" or "output read" or "spill address" or "save address" or "restore address") instruction.MemoryDisplacement64++;
            else if (mismatch is "clamp constant" or "scale constant") instruction.MemoryDisplacement64++;
            else if (mismatch is "clamp branch" or "rounding call") instruction.NearBranch64++;
            else if (mismatch == "clamp register") instruction.Op0Register = Register.XMM7;
            else if (mismatch == "rounding order") instruction.Op0Register = Register.XMM9;
            else if (mismatch == "pack order") instruction.Op1Register = Register.XMM8;
            else if (mismatch == "pack width") instruction.Code = Code.Mov_rm32_r32;
            else if (mismatch == "spill register") instruction.Op1Register = Register.RCX;
            else if (mismatch == "save register") instruction.Op1Register = Register.XMM7;
            else if (mismatch == "restore register") instruction.Op0Register = Register.XMM7;
            else if (mismatch == "stack frame") instruction.Immediate32 = 0x88;
            else if (mismatch == "return") instruction.Code = Code.Int3;
            body[index] = instruction;
        }
        Assert.That(NativePackedByteConversionProof.AreEquivalent(body, canonical), Is.EqualTo(expected));
    }

    [Test]
    public void CanonicalCalleeAndGlobalIdentityMustRemainExact()
    {
        var outlined = Decode(Outlined, OutlinedAddress);
        var canonical = Decode(Canonical, CanonicalAddress);
        foreach (var index in Enumerable.Range(0, canonical.Count).Where(index => canonical[index].IsIPRelativeMemoryOperand || canonical[index].FlowControl == FlowControl.Call))
        {
            var changed = canonical.ToList(); var instruction = changed[index];
            if (instruction.IsIPRelativeMemoryOperand) instruction.MemoryDisplacement64++;
            else instruction.NearBranch64++;
            changed[index] = instruction;
            Assert.That(NativePackedByteConversionProof.AreEquivalent(outlined, changed), Is.False);
        }
    }

    private static List<Instruction> Decode(string hex, ulong address)
    {
        var bytes = Convert.FromHexString(hex); var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }
}
