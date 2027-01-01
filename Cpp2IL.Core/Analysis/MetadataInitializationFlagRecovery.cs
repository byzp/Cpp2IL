using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;
using LibCpp2IL.PE;
using Instruction = Iced.Intel.Instruction;
using Register = Iced.Intel.Register;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;

namespace Cpp2IL.Core.Analysis;

// These bytes belong to the image, not to the managed type containing a
// particular method. In particular, reading them must not run that type's cctor.
internal static class MetadataInitializationFlagRecovery
{
    internal const string AssemblyName = "Cpp2IL.NativeState";
    private const string StateKey = "MetadataInitializationFlags";
    private const string FlagSlotsKey = "MetadataInitializationFlagSlots";
    private static readonly byte[] CopiedPublicationBytes = Enumerable.Range(0, 83).Select(index =>
        Convert.ToByte(("48895C2408574883EC20803D0000000000488BDA488BF97529488D0D00000000E800000000F0830C2400" +
            "488B07488903C6050000000001488B5C24304883C4205FC3488B01488B5C24304889024883C4205FC3").Substring(index * 2, 2), 16)).ToArray();
    private static readonly List<Instruction> CopiedPublication = NativeRegisteredExceptionRecovery.Decode(CopiedPublicationBytes);

    internal static byte[] CopiedPublicationTemplate() => (byte[])CopiedPublicationBytes.Clone();

    internal static void Prepare(ApplicationAnalysisContext app)
    {
        if (app.GetExtraData<Dictionary<ulong, FieldAnalysisContext>>(StateKey) != null
            || app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet) return;
        var initializer = app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_initialize_runtime_metadata;
        if (initializer == 0) return;
        var raw = pe.GetRawBinaryContent();
        var addresses = new HashSet<ulong>();
        var flagSlots = new Dictionary<ulong, HashSet<ulong>>();
        var invalidatedFlags = new HashSet<ulong>();

        foreach (var address in app.MethodsByAddress.Keys)
        {
            if (address == 0 || !pe.TryMapVirtualAddressToRaw(address, out var offset)) continue;
            if (offset < 0 || offset >= raw.Length) continue;
            var maxLen = Math.Min(65536, raw.Length - (int)offset);
            var next = app.GetAddressOfNextFunctionStart(address);
            if (next > address) maxLen = (int)Math.Min((ulong)maxLen, next - address);
            var span = raw.Slice((int)offset, maxLen);
            if (!ContainsDirectCallToInitializer(span, address, initializer, app)) continue;

            var body = X86Utils.Disassemble(span, address, false);
            var publications = FindAllWithSlots(body, initializer, target => X86RuntimeMetadataProtocol.IsOutlinedFencedWrapper(app, target));
            if (FindCopiedPublication(body, initializer) is { } copied
                && pe.TryReadReadOnlyExecutableBytes(address, CopiedPublicationBytes.Length, out _)
                && body.Take(CopiedPublication.Count).All(instruction => pe.IsExceptionHandlerFree(instruction.IP)))
                publications.Add(copied);
            foreach (var (flag, slots) in publications)
            {
                if (!pe.IsUnwrittenWritableZeroFilledByte(flag)) continue;
                addresses.Add(flag);
                if (invalidatedFlags.Contains(flag)) continue;
                if (!flagSlots.TryGetValue(flag, out var existing))
                    flagSlots[flag] = new HashSet<ulong>(slots);
                else
                    existing.IntersectWith(slots);
            }
        }
        Install(app, addresses);
        app.PutExtraData(FlagSlotsKey, flagSlots);
    }

    // A successful scalar copy can precede publication, with separate return
    // paths for initialized and uninitialized calls. Prove the complete native
    // body rather than treating arbitrary writes as an initialization prefix.
    // This discovers storage only; the original copy, faults and store stay put.
    internal static (ulong Flag, HashSet<ulong> Slots)? FindCopiedPublication(IReadOnlyList<Instruction> body, ulong initializer)
    {
        if (initializer == 0 || body.Count < CopiedPublication.Count
            || body[10].Code != Code.Mov_r64_rm64 || body[11].Code != Code.Mov_rm64_r64) return null;
        var copy = body.Take(CopiedPublication.Count).ToArray();
        if (!NativeRegisteredExceptionRecovery.Match(copy, CopiedPublication)
            || copy[8].NearBranchTarget != initializer
            || copy[3].IPRelativeMemoryAddress == 0
            || copy[12].IPRelativeMemoryAddress != copy[3].IPRelativeMemoryAddress
            || copy[7].IPRelativeMemoryAddress == 0 || copy[7].IPRelativeMemoryAddress % 8 != 0) return null;
        return (copy[3].IPRelativeMemoryAddress, new HashSet<ulong> { copy[7].IPRelativeMemoryAddress });
    }

    private static bool ContainsDirectCallToInitializer(ReadOnlySpan<byte> bytes, ulong baseAddress, ulong initializer, ApplicationAnalysisContext app)
    {
        for (var i = 0; i + 5 <= bytes.Length; i++)
        {
            if (bytes[i] != 0xE8) continue;
            var disp = bytes[i + 1] | (bytes[i + 2] << 8) | (bytes[i + 3] << 16) | (bytes[i + 4] << 24);
            var target = unchecked(baseAddress + (ulong)i + 5UL + (ulong)(long)disp);
            if (target == initializer || X86RuntimeMetadataProtocol.IsOutlinedFencedWrapper(app, target))
                return true;
        }
        return false;
    }

    internal static IReadOnlyCollection<ulong>? GetProvenSlotsForFlag(ApplicationAnalysisContext app, FieldAnalysisContext flagField)
    {
        if (app.GetExtraData<Dictionary<ulong, HashSet<ulong>>>(FlagSlotsKey) is not { Count: > 0 } flagSlots) return null;
        if (!flagField.Name.StartsWith("Flag_", StringComparison.Ordinal)) return null;
        if (!ulong.TryParse(flagField.Name.Substring("Flag_".Length), System.Globalization.NumberStyles.HexNumber,
                System.Globalization.CultureInfo.InvariantCulture, out var flagAddr)) return null;
        return flagSlots.TryGetValue(flagAddr, out var slots) && slots.Count > 0 ? slots : null;
    }

    internal static void Install(ApplicationAnalysisContext app, IEnumerable<ulong> addresses)
    {
        var flags = new Dictionary<ulong, FieldAnalysisContext>();
        var distinct = addresses.Distinct().OrderBy(address => address).ToArray();
        if (distinct.Length != 0)
        {
            if (app.AssembliesByName.ContainsKey(AssemblyName))
                throw new DecompilerException("The shared native state assembly already exists");
            var assembly = app.InjectAssembly(AssemblyName, new Version(1, 0, 0, 0));
            var byteType = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!;
            for (var start = 0; start < distinct.Length; start += 4096)
            {
                var name = "MetadataInitializationFlags" + (start == 0 ? "" : "_" + (start / 4096).ToString("X"));
                if (assembly.GetTypeByFullName("Cpp2ILInjected." + name) != null)
                    throw new DecompilerException("The shared metadata initialization flag type already exists");
                var holder = assembly.InjectType("Cpp2ILInjected", name, app.SystemTypes.SystemObjectType,
                    TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
                for (var index = start; index < Math.Min(start + 4096, distinct.Length); index++)
                {
                    var address = distinct[index];
                    flags.Add(address, holder.InjectFieldContext("Flag_" + address.ToString("X"), byteType, FieldAttributes.Public | FieldAttributes.Static));
                }
            }
        }
        app.PutExtraData(StateKey, flags);
    }

    internal static void Resolve(MethodAnalysisContext method)
    {
        var flags = method.AppContext.GetExtraData<Dictionary<ulong, FieldAnalysisContext>>(StateKey);
        if (flags == null || flags.Count == 0) return;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            // A wider or indirect access still needs its actual native storage
            // layout. Do not turn it into an independent field or discard it.
            if (instruction.Operands[index] is not MemoryOperand { Base: null, Index: null, Scale: 0,
                    WidthBits: 8, IsFloatingPoint: false, SignExtend: false } memory
                || !flags.TryGetValue(unchecked((ulong)memory.Addend), out var field)) continue;
            var owner = new LocalVariable("nativeImage", new ISIL.Register(null, "nativeImage"), field.DeclaringType);
            instruction.SetOperand(index, new FieldReference(field, owner, 0));
        }
    }

    internal static FieldAnalysisContext? GetField(ApplicationAnalysisContext app, ulong address)
    {
        var fields = app.GetExtraData<Dictionary<ulong, FieldAnalysisContext>>(StateKey);
        return fields != null && fields.TryGetValue(address, out var field) ? field : null;
    }

    // Match a complete straight initialization region through its publication
    // store. This discovers storage only: every call, branch, fence and store
    // remains at its original position in the analyzed method.
    internal static ulong Find(IReadOnlyList<Instruction> body, ulong initializer) =>
        FindWithSlots(body, initializer, null)?.Flag ?? 0;

    internal static HashSet<ulong> FindAll(IReadOnlyList<Instruction> body, ulong initializer) =>
        new(FindAllWithSlots(body, initializer, null).Select(pair => pair.Flag));

    internal static List<(ulong Flag, HashSet<ulong> Slots)> FindAllWithSlots(IReadOnlyList<Instruction> body, ulong initializer,
        Func<ulong, bool>? isOutlinedFencedWrapper = null)
    {
        var results = new List<(ulong Flag, HashSet<ulong> Slots)>();
        if (initializer == 0) return results;
        // Track registers proven zero within the current straight-line run (reset on any control flow or write).
        var zeroRegs = new HashSet<Register>();
        var infoFactory = new InstructionInfoFactory();
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (IsFlagTestCandidate(instruction, zeroRegs)
                && FindWithSlotsAt(body, index, initializer, isOutlinedFencedWrapper, zeroRegs) is { } match)
            {
                results.Add(match);
            }
            UpdateZeroRegisters(instruction, zeroRegs, infoFactory);
        }
        return results;
    }

    private static (ulong Flag, HashSet<ulong> Slots)? FindWithSlots(IReadOnlyList<Instruction> body, ulong initializer,
        Func<ulong, bool>? isOutlinedFencedWrapper)
    {
        if (initializer == 0) return null;
        var zeroRegs = new HashSet<Register>();
        var infoFactory = new InstructionInfoFactory();
        for (var index = 0; index + 1 < body.Count; index++)
        {
            var test = body[index];
            if (test.FlowControl != FlowControl.Next) return null;
            if (IsFlagTestCandidate(test, zeroRegs))
                return FindWithSlotsAt(body, index, initializer, isOutlinedFencedWrapper, zeroRegs);
            UpdateZeroRegisters(test, zeroRegs, infoFactory);
        }
        return null;
    }

    // Initializer calls clobber volatile argument registers. A compiler may
    // publish the flag, restore a saved incoming argument, then join its fast
    // path. Discover only that complete private stack restore; leave it in the
    // native graph with every original initialization effect.
    private static bool HasPrivateArgumentReload(IReadOnlyList<Instruction> body, int testIndex, int reloadIndex, ulong merge)
    {
        if (reloadIndex >= body.Count || body[reloadIndex] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register,
                Op1Kind: OpKind.Memory, MemoryBase: Register.RSP, MemoryIndex: Register.None } reload
            || reload.Op0Register.GetSize() != 8 || reload.MemorySize.GetSize() != 8 || reload.NextIP != merge
            || reload.SegmentPrefix != Register.None) return false;
        var displacement = 0L; var saved = false; var savedAddress = 0L;
        for (var index = 0; index < testIndex; index++)
        {
            var instruction = body[index];
            if (instruction.FlowControl != FlowControl.Next || instruction.IsInvalid) return false;
            if (instruction.Mnemonic == Mnemonic.Push && instruction.Op0Kind == OpKind.Register)
            { displacement -= 8; continue; }
            if (instruction.Mnemonic is Mnemonic.Sub or Mnemonic.Add && instruction.Op0Register == Register.RSP
                && instruction.Op1Kind.IsImmediate())
            { displacement += instruction.Mnemonic == Mnemonic.Sub ? -(long)instruction.GetImmediate(1) : (long)instruction.GetImmediate(1); continue; }
            if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == reload.Op0Register.GetFullRegister()) return false;
            if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == Register.RSP) return false;
            if (instruction.Mnemonic == Mnemonic.Lea && instruction.MemoryBase == Register.RSP) return false;
            if (instruction.Op0Kind != OpKind.Memory) continue;
            if (instruction.MemoryBase != Register.RSP || instruction.MemoryIndex != Register.None) return false;
            var address = displacement + (long)instruction.MemoryDisplacement64;
            if (saved && address < savedAddress + 8 && address + instruction.MemorySize.GetSize() > savedAddress) return false;
            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op1Kind == OpKind.Register
                && instruction.Op1Register == reload.Op0Register && instruction.MemorySize.GetSize() == 8)
            { saved = true; savedAddress = address; }
        }
        return saved && savedAddress == displacement + (long)reload.MemoryDisplacement64;
    }

    private static bool IsFlagTestCandidate(Instruction instruction, HashSet<Register> zeroRegs)
    {
        // Standard: cmp byte ptr [rip+flag], 0  OR  cmp byte ptr [rip+flag], zeroReg8
        if (instruction.Mnemonic == Mnemonic.Cmp && instruction.Op0Kind == OpKind.Memory && ByteGlobal(instruction))
        {
            if (instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 0) return true;
            if (instruction.Op1Kind == OpKind.Register && zeroRegs.Contains(instruction.Op1Register.GetFullRegister())) return true;
        }
        // Register-cached: movzx r32, byte ptr [rip+flag] (followed by test r8, r8; jne)
        if (instruction.Mnemonic == Mnemonic.Movzx && instruction.Op0Kind == OpKind.Register
            && instruction.Op1Kind == OpKind.Memory && ByteGlobal(instruction))
            return true;
        return false;
    }

    private static (ulong Flag, HashSet<ulong> Slots)? FindWithSlotsAt(IReadOnlyList<Instruction> body, int index, ulong initializer,
        Func<ulong, bool>? isOutlinedFencedWrapper, HashSet<Register> zeroRegs)
    {
        var test = body[index];
        var flag = test.IPRelativeMemoryAddress;
        var branchIndex = index + 1;
        Register cachedFlagReg = Register.None;

        if (test.Mnemonic == Mnemonic.Movzx)
        {
            cachedFlagReg = test.Op0Register.GetFullRegister();
            // Expect `test reg8, reg8` (optionally after flag-transparent instructions not writing cachedFlagReg) before `jne`.
            while (branchIndex < body.Count && branchIndex <= index + 8 && FlagTransparent(body[branchIndex])
                && !(body[branchIndex].Op0Kind == OpKind.Register && body[branchIndex].Op0Register.GetFullRegister() == cachedFlagReg))
                branchIndex++;
            if (branchIndex >= body.Count) return null;
            var regTest = body[branchIndex];
            if (regTest.Mnemonic != Mnemonic.Test || regTest.Op0Kind != OpKind.Register || regTest.Op1Kind != OpKind.Register
                || regTest.Op0Register != regTest.Op1Register || regTest.Op0Register.GetSize() != 1
                || regTest.Op0Register.GetFullRegister() != cachedFlagReg)
                return null;
            branchIndex++;
        }

        var localZeroRegs = new HashSet<Register>(zeroRegs);
        for (var k = index + 1; k < branchIndex; k++)
            if (body[k].Op0Kind == OpKind.Register) localZeroRegs.Remove(body[k].Op0Register.GetFullRegister());

        while (branchIndex < body.Count && branchIndex <= index + 16 && FlagTransparent(body[branchIndex]))
        {
            if (body[branchIndex].Op0Kind == OpKind.Register) localZeroRegs.Remove(body[branchIndex].Op0Register.GetFullRegister());
            branchIndex++;
        }
        if (branchIndex >= body.Count) return null;
        var branch = body[branchIndex];
        if (branch.Mnemonic != Mnemonic.Jne || branch.Op0Kind != OpKind.NearBranch64) return null;
        var merge = branch.NearBranchTarget;
        var called = false;
        var fenced = false;
        var pendingCall = false;
        ulong pendingSlot = 0;
        var slots = new HashSet<ulong>();
        var oneReg = Register.None;

        for (var current = branchIndex + 1; current < body.Count; current++)
        {
            var instruction = body[current];
            if (instruction.IP >= merge || instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS) return null;
            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Memory && ByteGlobal(instruction)
                && instruction.IPRelativeMemoryAddress == flag
                && (instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 1
                    || oneReg != Register.None && instruction.Op1Kind == OpKind.Register && instruction.Op1Register.GetSize() == 1
                        && instruction.Op1Register.GetFullRegister() == oneReg))
                return called && fenced && !pendingCall
                    && (instruction.NextIP == merge || HasPrivateArgumentReload(body, index, current + 1, merge)) ? (flag, slots) : null;
            if (instruction.FlowControl == FlowControl.Call)
            {
                if (pendingCall || instruction.Op0Kind != OpKind.NearBranch64) return null;
                localZeroRegs.Remove(Register.RAX); localZeroRegs.Remove(Register.RCX); localZeroRegs.Remove(Register.RDX);
                localZeroRegs.Remove(Register.R8); localZeroRegs.Remove(Register.R9); localZeroRegs.Remove(Register.R10); localZeroRegs.Remove(Register.R11);
                if (instruction.NearBranchTarget == initializer)
                {
                    called = true;
                    pendingCall = true;
                    fenced = false;
                    if (pendingSlot != 0) slots.Add(pendingSlot);
                    pendingSlot = 0;
                    oneReg = Register.None;
                    continue;
                }
                if (isOutlinedFencedWrapper?.Invoke(instruction.NearBranchTarget) == true)
                {
                    called = true;
                    pendingCall = false;
                    fenced = true;
                    if (pendingSlot != 0) slots.Add(pendingSlot);
                    pendingSlot = 0;
                    oneReg = Register.None;
                    continue;
                }
                return null;
            }
            if (instruction.Mnemonic == Mnemonic.Or && instruction.HasLockPrefix && instruction.Op0Kind == OpKind.Memory
                && !instruction.HasXacquirePrefix && !instruction.HasXreleasePrefix
                && instruction.MemoryBase == Register.RSP && instruction.MemoryIndex == Register.None
                && instruction.MemorySize.GetSize() is 4 or 8
                && (instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 0
                    || instruction.Op1Kind == OpKind.Register && localZeroRegs.Contains(instruction.Op1Register.GetFullRegister())))
            {
                if (!called) return null;
                fenced = true;
                pendingCall = false;
                continue;
            }
            if (instruction.FlowControl != FlowControl.Next || instruction.HasLockPrefix
                || instruction.Mnemonic is not (Mnemonic.Nop or Mnemonic.Lea or Mnemonic.Mov)
                || instruction.Op0Kind == OpKind.Memory) return null;

            if (instruction.Op0Kind == OpKind.Register)
                localZeroRegs.Remove(instruction.Op0Register.GetFullRegister());

            if (instruction.Mnemonic == Mnemonic.Lea && instruction.Op0Register == Register.RCX && instruction.IsIPRelativeMemoryOperand)
                pendingSlot = instruction.IPRelativeMemoryAddress;
            else if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == Register.RCX)
                pendingSlot = 0;

            if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Register
                && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 1)
                oneReg = instruction.Op0Register.GetFullRegister();
            else if (instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == oneReg)
                oneReg = Register.None;
        }
        return null;
    }

    private static void UpdateZeroRegisters(Instruction instruction, HashSet<Register> zeroRegs, InstructionInfoFactory infoFactory)
    {
        if (instruction.FlowControl != FlowControl.Next)
        {
            // Conservative: only preserve non-volatile zero registers across direct calls; clear all on branches/jumps.
            if (instruction.FlowControl == FlowControl.Call)
            {
                zeroRegs.Remove(Register.RAX); zeroRegs.Remove(Register.RCX); zeroRegs.Remove(Register.RDX);
                zeroRegs.Remove(Register.R8); zeroRegs.Remove(Register.R9); zeroRegs.Remove(Register.R10); zeroRegs.Remove(Register.R11);
            }
            else
            {
                zeroRegs.Clear();
            }
            return;
        }
        if (instruction.Mnemonic == Mnemonic.Xor && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
            && instruction.Op0Register == instruction.Op1Register && instruction.Op0Register.GetSize() is 4 or 8)
        {
            zeroRegs.Add(instruction.Op0Register.GetFullRegister());
            return;
        }
        foreach (var used in infoFactory.GetInfo(instruction).GetUsedRegisters())
        {
            if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                zeroRegs.Remove(used.Register.GetFullRegister());
        }
    }

    private static bool ByteGlobal(Instruction instruction) => instruction.MemoryBase == Register.RIP
        && instruction.MemoryIndex == Register.None && instruction.MemorySize.GetSize() == 1
        && instruction.SegmentPrefix is not (Register.FS or Register.GS);

    private static bool FlagTransparent(Instruction instruction) => !instruction.IsInvalid && instruction.FlowControl == FlowControl.Next
        && !instruction.HasLockPrefix && instruction.RflagsModified == RflagsBits.None && instruction.RflagsRead == RflagsBits.None
        && instruction.SegmentPrefix is not (Register.FS or Register.GS)
        && (instruction.Mnemonic == Mnemonic.Nop
            || instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Lea or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movsxd
                or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movss or Mnemonic.Movsd or Mnemonic.Movdqa or Mnemonic.Movdqu
                or Mnemonic.Movq or Mnemonic.Movd
                && (instruction.Op0Kind == OpKind.Register
                    || instruction.Op0Kind == OpKind.Memory && instruction.MemoryBase != Register.RIP));
}
