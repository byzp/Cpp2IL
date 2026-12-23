using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class RuntimeMetadataInitializationRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2022Game();

    [Test]
    public void RuntimeMetadataProtocolProvesAuditedInitializerSwitchArmsAndRejectsMutations()
    {
        var bodies = EmptyStringProtocolFixture.Bodies();
        // Add arm 0 (TypeInfo), arm 1 (Type), arm 2/5 (MethodDef/MethodRef), arm 3 (FieldInfo),
        // mov r9, rax prefix before Publication, and the 1-instruction inline jmp thunk.
        bodies[0x180442B2F] = Convert.FromHexString("E8FC130000E9BB000000"); // call 0x180443F30; jmp 0x180442BF4
        bodies[0x180442B39] = Convert.FromHexString("488B05903AB8078BD1488B48384C8B0CD1E9A8000000"); // Type arm -> jmp 0x180442BF7
        bodies[0x180442B4F] = Convert.FromHexString("4489C1E86AFDFFFFE998000000"); // MethodDef/MethodRef arm -> jmp 0x180442BF4
        bodies[0x180442B5C] = Convert.FromHexString("E8EF0D0000E98E000000"); // FieldInfo arm -> jmp 0x180442BF4
        bodies[0x180442BF4] = Convert.FromHexString("4C8BC8").Concat(bodies[0x180442BF7]).ToArray(); // mov r9, rax + Publication
        bodies[0x180430790] = Convert.FromHexString("E93B230100"); // jmp 0x180442AD0

        IReadOnlyList<Native.Instruction>? Read(ulong address, int? count)
        {
            if (!bodies.TryGetValue(address, out var bytes)) return null;
            var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
            decoder.IP = address;
            var list = new List<Native.Instruction>();
            while (decoder.IP < address + (ulong)bytes.Length && list.Count < (count ?? 256))
            {
                var ins = decoder.Decode();
                if (ins.IsInvalid) return null;
                list.Add(ins);
                if (count == null && ins.Mnemonic == Native.Mnemonic.Ret) break;
            }
            return list;
        }
        byte[]? Data(ulong address, int length) => length != 4 ? null : address switch
        {
            0x180442C10 => BitConverter.GetBytes(0x442B2Fu),
            0x180442C14 => BitConverter.GetBytes(0x442B39u),
            0x180442C18 => BitConverter.GetBytes(0x442B4Fu),
            0x180442C1C => BitConverter.GetBytes(0x442B5Cu),
            0x180442C20 => BitConverter.GetBytes(0x442B66u),
            0x180442C24 => BitConverter.GetBytes(0x442B4Fu),
            _ => null,
        };

        var protocol = X86RuntimeMetadataProtocol.Prove(0x180442AD0, 0x180430790, Read, Data, () => true);
        Assert.That(protocol, Is.Not.Null);
        Assert.That(protocol!.InlineThunk, Is.EqualTo(0x180430790UL));
        Assert.That(protocol.ProvenKinds, Contains.Item(MetadataUsageType.TypeInfo));
        Assert.That(protocol.ProvenKinds, Contains.Item(MetadataUsageType.Type));
        Assert.That(protocol.ProvenKinds, Contains.Item(MetadataUsageType.MethodDef));
        Assert.That(protocol.ProvenKinds, Contains.Item(MetadataUsageType.MethodRef));
        Assert.That(protocol.ProvenKinds, Contains.Item(MetadataUsageType.FieldInfo));
        Assert.That(protocol.ProvenKinds, Contains.Item(MetadataUsageType.StringLiteral));

        // Mutating the lock xadd atomic prefix must invalidate the entire protocol proof.
        bodies[0x180442AD0] = Convert.FromHexString(Convert.ToHexString(bodies[0x180442AD0]).Replace("F04C0FC101", "904C0FC101"));
        Assert.That(X86RuntimeMetadataProtocol.Prove(0x180442AD0, 0x180430790, Read, Data, () => true), Is.Null);
    }

    [Test]
    public void DeadMetadataInitCallBecomesMemoryBarrierWhilePreservingUnprovenCalls()
    {
        var protocol = new X86RuntimeMetadataProtocol.Protocol(
            0x180442AD0, 0x180430790,
            new HashSet<MetadataUsageType> { MetadataUsageType.TypeInfo, MetadataUsageType.Type, MetadataUsageType.MethodDef, MetadataUsageType.MethodRef, MetadataUsageType.FieldInfo });

        // Find a real writable, unrelocated TypeInfo slot in the 2022 test binary.
        var pe = (LibCpp2IL.PE.PE)app.Binary;
        var slot = app.MethodsByAddress.Values.SelectMany(ms => ms)
            .Where(m => m.UnderlyingPointer != 0)
            .SelectMany(m =>
            {
                m.EnsureRawBytes();
                return Cpp2IL.Core.Utils.X86Utils.Iterate(m)
                    .Where(ins => ins.IsIPRelativeMemoryOperand && ins.Mnemonic is Native.Mnemonic.Lea or Native.Mnemonic.Mov)
                    .Select(ins => ins.IPRelativeMemoryAddress);
            })
            .First(addr => addr != 0 && addr % 8 == 0 && pe.TryReadUnrelocatedWritableImageBytes(addr, 8, out var raw)
                && (BitConverter.ToUInt64(raw, 0) & 1) != 0 && BitConverter.ToUInt64(raw, 0) <= uint.MaxValue
                && MetadataUsage.DecodeMetadataUsage(BitConverter.ToUInt64(raw, 0), addr, app.LibCpp2IlContext) is { Type: MetadataUsageType.TypeInfo, IsValid: true });

        var unusedResult = new LocalVariable("unused", new Register(null, "rax"));
        var call = new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"),
            unusedResult, new Immediate(unchecked((long)slot))) { NativeArgumentRegisters = ["rcx"] };
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            app.SystemTypes.SystemVoidType, MethodAttributes.Static, [])
        {
            Locals = [unusedResult],
            ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]),
        };

        Assert.That(RuntimeMetadataInitializationRecovery.Run(method, protocol), Is.True);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.MemoryBarrier));
        Assert.That(call.Operands, Is.Empty);

        // Dynamic/unknown slot address must remain an untouched Call.
        var dynamicAddr = new LocalVariable("addr", new Register(null, "rcx"));
        var dynamicResult = new LocalVariable("res", new Register(null, "rax"));
        var dynamicCall = new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"),
            dynamicResult, dynamicAddr) { NativeArgumentRegisters = ["rcx"] };
        var dynamicMethod = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "RunDynamic",
            app.SystemTypes.SystemObjectType, MethodAttributes.Static, [])
        {
            Locals = [dynamicAddr, dynamicResult],
            ControlFlowGraph = new ISILControlFlowGraph([dynamicCall, new Instruction(1, OpCode.Return, dynamicResult)]),
        };
        Assert.That(RuntimeMetadataInitializationRecovery.Run(dynamicMethod, protocol), Is.False);
        Assert.That(dynamicCall.OpCode, Is.EqualTo(OpCode.Call));
    }

    [Test]
    public void ExpandedFlagDiscoveryHandlesMovzxXmmSpillsZeroRegistersAndCachedFlagReads()
    {
        const ulong flag = 0x1000, slot = 0x2000, initializer = 0x3000;

        // 1. Movzx + movaps [rsp+20h], xmm6 between cmp [flag], 0 and jne.
        var bytes1 = Convert.FromHexString(
            "803D0000000000" + // cmp byte ptr [rip+disp], 0
            "0FB6DA" +         // movzx ebx, dl
            "0F29742420" +     // movaps [rsp+20h], xmm6
            "7500" +           // jne merge
            "488D0D00000000" + // lea rcx, [rip+slot]
            "E800000000" +     // call initializer
            "F0830C2400" +     // lock or dword ptr [rsp], 0
            "C6050000000001" + // mov byte ptr [rip+flag], 1
            "C3");             // ret
        var body1 = DecodeAndPatch(bytes1, 0x400, flag, slot, initializer,
            cmpRipOff: 2, jneOff: 16, leaRipOff: 20, callOff: 25, movRipOff: 36, cmpRipNext: 7, movRipNext: 41);
        var found1 = MetadataInitializationFlagRecovery.FindAllWithSlots(body1, initializer);
        Assert.That(found1.Count, Is.EqualTo(1));
        Assert.That(found1[0].Flag, Is.EqualTo(flag));
        Assert.That(found1[0].Slots, Contains.Item(slot));

        // 2. Zero-register variant: xor r12d, r12d; cmp [flag], r12b; jne; lea rcx,[slot]; call init; lock or [rsp], r12d; mov [flag], 1; ret
        var bytes2 = Convert.FromHexString(
            "4533E4" +         // xor r12d, r12d
            "44382500000000" + // cmp byte ptr [rip+flag], r12b
            "7500" +           // jne merge
            "488D0D00000000" + // lea rcx, [rip+slot]
            "E800000000" +     // call initializer
            "F044092424" +     // lock or dword ptr [rsp], r12d
            "C6050000000001" + // mov byte ptr [rip+flag], 1
            "C3");             // ret
        var body2 = DecodeAndPatch(bytes2, 0x500, flag, slot, initializer,
            cmpRipOff: 6, jneOff: 11, leaRipOff: 15, callOff: 20, movRipOff: 31, cmpRipNext: 10, movRipNext: 36);
        var found2 = MetadataInitializationFlagRecovery.FindAllWithSlots(body2, initializer);
        Assert.That(found2.Count, Is.EqualTo(1));
        Assert.That(found2[0].Flag, Is.EqualTo(flag));
        Assert.That(found2[0].Slots, Contains.Item(slot));
    }

    [Test]
    public void BeforeFieldInitBaseAllowsDerivedAllocationWhileExplicitBaseInitializerStillThrows()
    {
        var beforeFieldInitBase = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "BfiBase",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        beforeFieldInitBase.InjectMethodContext(".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var derived = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "BfiDerived",
            beforeFieldInitBase, TypeAttributes.Public);

        var dest = new LocalVariable("obj", new Register(null, "rax"), derived);
        var alloc = new Instruction(0, OpCode.Newobj, dest, derived);
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", derived, MethodAttributes.Static, [])
        {
            Locals = [dest],
            ControlFlowGraph = new ISILControlFlowGraph([alloc, new Instruction(1, OpCode.Return, dest)]),
        };

        Assert.DoesNotThrow(() => ObjectAllocationRecovery.RequireInitializedHierarchy(method, alloc, derived));

        // Explicit (non-BeforeFieldInit) base .cctor must still fail without proven initialization.
        var explicitBase = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "ExplicitBase",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        explicitBase.InjectMethodContext(".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var derivedExplicit = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "ExplicitDerived",
            explicitBase, TypeAttributes.Public);
        var alloc2 = new Instruction(0, OpCode.Newobj, dest, derivedExplicit);
        var method2 = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run2", derivedExplicit, MethodAttributes.Static, [])
        {
            Locals = [dest],
            ControlFlowGraph = new ISILControlFlowGraph([alloc2, new Instruction(1, OpCode.Return, dest)]),
        };
        Assert.That(() => ObjectAllocationRecovery.RequireInitializedHierarchy(method2, alloc2, derivedExplicit),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
    }

    private static List<Native.Instruction> DecodeAndPatch(byte[] bytes, ulong baseIp, ulong flag, ulong slot, ulong init,
        int cmpRipOff, int jneOff, int leaRipOff, int callOff, int movRipOff, int cmpRipNext, int movRipNext)
    {
        BitConverter.GetBytes(unchecked((int)(flag - (baseIp + (ulong)cmpRipNext)))).CopyTo(bytes, cmpRipOff);
        bytes[jneOff] = (byte)(movRipNext - (jneOff + 1));
        BitConverter.GetBytes(unchecked((int)(slot - (baseIp + (ulong)(leaRipOff + 4))))).CopyTo(bytes, leaRipOff);
        BitConverter.GetBytes(unchecked((int)(init - (baseIp + (ulong)(callOff + 4))))).CopyTo(bytes, callOff);
        BitConverter.GetBytes(unchecked((int)(flag - (baseIp + (ulong)movRipNext)))).CopyTo(bytes, movRipOff);
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        decoder.IP = baseIp;
        var list = new List<Native.Instruction>();
        while (decoder.IP < baseIp + (ulong)bytes.Length) list.Add(decoder.Decode());
        return list;
    }
}
