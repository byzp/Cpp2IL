using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Tests.Isil;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReferenceResizeCloneRecoveryTests
{
    [TestCase(true)]
    [TestCase(false)]
    public void CompleteBodiesRejectEveryUnprovedByteMutation(bool clone)
    {
        var source = (clone ? NativeReferenceResizeCloneRecovery.Clone : NativeReferenceResizeCloneRecovery.Canonical).ToArray();
        Assert.That(NativeReferenceResizeCloneRecovery.Match(source, 0x1000, clone, out _, out var raised), Is.True);
        Assert.That(raised, Is.Not.Zero);
        var ignored = new HashSet<int>();
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(source)); decoder.IP = 0x1000;
        while (decoder.IP < 0x1000UL + (ulong)source.Length)
        {
            var instruction = decoder.Decode(); var offsets = decoder.GetConstantOffsets(instruction);
            if (instruction.IsIPRelativeMemoryOperand)
                for (var i = 0; i < offsets.DisplacementSize; i++) ignored.Add((int)instruction.IP - 0x1000 + offsets.DisplacementOffset + i);
            if (instruction.FlowControl == N.FlowControl.Call)
                for (var i = 0; i < offsets.ImmediateSize; i++) ignored.Add((int)instruction.IP - 0x1000 + offsets.ImmediateOffset + i);
        }
        for (var index = 0; index < source.Length; index++)
        {
            if (ignored.Contains(index)) continue;
            var changed = source.ToArray(); changed[index] ^= 1;
            Assert.That(NativeReferenceResizeCloneRecovery.Match(changed, 0x1000, clone, out _, out _), Is.False, "byte " + index);
        }
        Assert.That(NativeReferenceResizeCloneRecovery.Match(source.Concat(new byte[] { 0x90 }).ToArray(), 0x1000, clone, out _, out _), Is.False);
    }

    [TestCase("valid", true)]
    [TestCase("missing witness", false)]
    [TestCase("wrong slot", false)]
    [TestCase("wrong branch", false)]
    [TestCase("wrong publication", false)]
    [TestCase("branch in initialization", false)]
    [TestCase("call before guard", false)]
    [TestCase("slot overwrite", false)]
    [TestCase("escaped slot", false)]
    public void InitializersAndTheirSharedFlagMustCoverEveryEntryPath(string mutation, bool expected)
    {
        const ulong start = 0x1000, flag = 0x10000, slot = 0x20000, initializer = 0x30000;
        var bytes = Convert.FromHexString("803D00000000007518488D0D00000000E800000000F0830C2400C6050000000001C3");
        Patch(bytes, 2, flag, start + 7); Patch(bytes, 12, slot, start + 16);
        Patch(bytes, 17, initializer, start + 21); Patch(bytes, 28, flag, start + 33);
        if (mutation == "wrong branch") bytes[8]--;
        if (mutation == "wrong publication") bytes[32] = 0;
        if (mutation == "branch in initialization") bytes[16] = 0xE9;
        if (mutation is "slot overwrite" or "escaped slot")
        {
            var tail = Convert.FromHexString(mutation == "slot overwrite" ? "48C7050000000000000000C3" : "488D0D00000000C3");
            Patch(tail, 3, slot, start + 33 + (mutation == "slot overwrite" ? 11UL : 7UL));
            bytes = bytes.Take(33).Concat(tail).ToArray();
        }
        var body = NativeRegisteredExceptionRecovery.Decode(bytes, start);
        if (mutation == "call before guard") body.Insert(0, NativeRegisteredExceptionRecovery.Decode(Convert.FromHexString("E800000000"), start - 5)[0]);
        Assert.That(NativeReferenceResizeCloneRecovery.Initialized(body, slot, address => address == flag && mutation != "missing witness"
            ? new[] { mutation == "wrong slot" ? slot + 8 : slot } : null, initializer), Is.EqualTo(expected));
    }

    [TestCase("valid", true)]
    [TestCase("missing identities", false)]
    [TestCase("duplicate identities", false)]
    [TestCase("missing size", false)]
    [TestCase("wrong receiver", false)]
    [TestCase("untyped size", false)]
    [TestCase("live result", false)]
    [TestCase("faulting unused input", false)]
    [TestCase("virtual", false)]
    [TestCase("return buffer", false)]
    public void BoundCallsKeepTheActualReceiverAndDwordInputAndSupplyOnlyProvenNull(string mutation, bool expected)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var list = new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!, [app.SystemTypes.SystemObjectType]);
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Resize", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [list, app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemObjectType]);
        var receiver = new LocalVariable("list", new Register(null, "rcx"), list);
        var size = new LocalVariable("size", new Register(null, "rdx"), app.SystemTypes.SystemInt32Type);
        var result = new LocalVariable("ignoredReturn", new Register(null, "rax"));
        var ignored = new LocalVariable("ignored", new Register(null, "r8"));
        var call = new Instruction(0, OpCode.Call, new Immediate(0x1000), result, receiver, size, ignored) { NativeArgumentRegisters = ["rcx", "rdx", "r8"] };
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]) };
        switch (mutation)
        {
            case "missing identities": call.NativeArgumentRegisters = null; break;
            case "duplicate identities": call.NativeArgumentRegisters[2] = "rcx"; break;
            case "missing size": call.NativeArgumentRegisters[1] = "r9"; break;
            case "wrong receiver": receiver.Type = app.SystemTypes.SystemStringType; break;
            case "untyped size": size.Type = null; break;
            case "live result": caller.ControlFlowGraph!.EntryBlock.Successors[0].Instructions.Insert(1, new Instruction(1, OpCode.Move, new LocalVariable("use", new Register(null, "use")), result)); break;
            case "faulting unused input": call.SetOperand(4, new MemoryOperand(ignored) { WidthBits = 64 }); break;
            case "virtual": call.IsVirtualCall = true; break;
            case "return buffer": call.HasNativeReturnBuffer = true; break;
        }
        var before = call.ToString();
        Assert.That(NativeReferenceResizeCloneRecovery.Bind(caller, call, new(target, 0x2000)), Is.EqualTo(expected));
        if (expected)
        {
            Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid)); Assert.That(call.Operands.Count, Is.EqualTo(4));
            Assert.That(call.Operands[1], Is.SameAs(receiver)); Assert.That(call.Operands[2], Is.SameAs(size));
            Assert.That(call.Operands[3], Is.TypeOf<Immediate>()); Assert.That(((Immediate)call.Operands[3]).Value, Is.Zero);
            Assert.That(call.NativeArgumentRegisters, Is.Null);
        }
        else Assert.That(call.ToString(), Is.EqualTo(before));
    }

    [Test]
    public void BothNativeBodiesPreserveTheChangingBoundAndReferenceElementConstant()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        foreach (var clone in new[] { false, true })
        {
            var blob = new byte[512]; var body = (clone ? NativeReferenceResizeCloneRecovery.Clone : NativeReferenceResizeCloneRecovery.Canonical).ToArray();
            BitConverter.GetBytes(352 - body.Length).CopyTo(body, body.Length - 4);
            if (clone) BitConverter.GetBytes(4096 - (OperatingSystem.IsWindows() ? 0 : 12) - 23).CopyTo(body, 19);
            body.CopyTo(blob, 0);
            Convert.FromHexString("8B01C3").CopyTo(blob, 256); // Count
            Convert.FromHexString("FF01FF410448895108C3").CopyTo(blob, 272); // Add: count, version, element
            Convert.FromHexString("442901FF4104C3").CopyTo(blob, 304); // RemoveRange
            blob[352] = 0xCC; // Non-returning exceptional arm, never entered in these valid native cases.
            using var cpu = new X86PointerMemoryTests.NativeProgram(blob, writableDataSize: 4096, fourIntegerArguments: true);
            var metadata = Marshal.AllocHGlobal(256); var storage = Marshal.AllocHGlobal(32);
            try
            {
                for (var i = 0; i < 256; i += 8) Marshal.WriteInt64(metadata, i, 0);
                Marshal.WriteIntPtr(metadata, 56, metadata + 64);
                foreach (var (slot, offset, code) in new[] { (1, 128, 256), (2, 152, 304), (3, 176, 272) })
                {
                    Marshal.WriteIntPtr(metadata, 64 + slot * 8, metadata + offset);
                    Marshal.WriteIntPtr(metadata, offset + 8, cpu.CodeAddress + code);
                }
                if (clone) Marshal.WriteIntPtr(cpu.Address + 4096, metadata);
                var native = Marshal.GetDelegateForFunctionPointer<Resize>(cpu.Address);
                foreach (var initial in new[] { 0, 1, 4, 17 })
                foreach (var requested in new[] { 0, 1, 2, 3, 4, 10, 37 })
                {
                    Marshal.WriteInt32(storage, 0, initial); Marshal.WriteInt32(storage, 4, 123); Marshal.WriteInt64(storage, 8, -1);
                    native(storage, requested, clone ? 999 : 0, metadata);
                    var model = Enumerable.Repeat<object?>(new object(), initial).ToList();
                    var changes = 0;
                    if (requested < model.Count) { model.RemoveRange(requested, model.Count - requested); changes++; }
                    else if (requested > model.Count) for (var i = 0; i <= requested - model.Count; i++) { model.Add(null); changes++; }
                    Assert.That(Marshal.ReadInt32(storage), Is.EqualTo(model.Count));
                    Assert.That(Marshal.ReadInt32(storage, 4), Is.EqualTo(123 + changes));
                    if (requested > initial) Assert.That(Marshal.ReadInt64(storage, 8), Is.Zero, "the clone ignores the incoming element register");
                }
            }
            finally { Marshal.FreeHGlobal(storage); Marshal.FreeHGlobal(metadata); }
        }
    }

    private static void Patch(byte[] body, int offset, ulong destination, ulong next) =>
        BitConverter.GetBytes(unchecked((int)(destination - next))).CopyTo(body, offset);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void Resize(IntPtr list, int size, long element, IntPtr metadata);
}
