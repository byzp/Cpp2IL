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

    internal static void Prepare(ApplicationAnalysisContext app)
    {
        if (app.GetExtraData<Dictionary<ulong, FieldAnalysisContext>>(StateKey) != null
            || app.Binary is not PE { is32Bit: false } pe || app.InstructionSet is not X86InstructionSet) return;
        var initializer = app.GetOrCreateKeyFunctionAddresses().il2cpp_codegen_initialize_runtime_metadata;
        if (initializer == 0) return;
        var addresses = new HashSet<ulong>();
        foreach (var address in app.MethodsByAddress.Keys)
        {
            if (address == 0 || !pe.TryMapVirtualAddressToRaw(address, out var offset)) continue;
            var raw = pe.GetRawBinaryContent();
            if (offset < 0 || offset >= raw.Length) continue;
            var length = Math.Min(256, raw.Length - (int)offset);
            var next = app.GetAddressOfNextFunctionStart(address);
            if (next > address) length = (int)Math.Min((ulong)length, next - address);
            var body = X86Utils.Disassemble(raw.Slice((int)offset, length), address, false);
            foreach (var flag in FindAll(body, initializer))
                if (pe.IsUnwrittenWritableZeroFilledByte(flag)) addresses.Add(flag);
        }
        Install(app, addresses);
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
    internal static ulong Find(IReadOnlyList<Instruction> body, ulong initializer)
    {
        if (initializer == 0) return 0;
        for (var index = 0; index + 1 < body.Count; index++)
        {
            var test = body[index];
            if (test.FlowControl != FlowControl.Next) return 0;
            if (test.Mnemonic != Mnemonic.Cmp || test.Op0Kind != OpKind.Memory || !test.Op1Kind.IsImmediate()
                || test.GetImmediate(1) != 0 || !ByteGlobal(test)) continue;
            var flag = test.IPRelativeMemoryAddress;
            var branchIndex = index + 1;
            while (branchIndex < body.Count && branchIndex <= index + 16 && FlagTransparent(body[branchIndex])) branchIndex++;
            if (branchIndex >= body.Count) return 0;
            var branch = body[branchIndex];
            if (branch.Mnemonic != Mnemonic.Jne || branch.Op0Kind != OpKind.NearBranch64) return 0;
            var merge = branch.NearBranchTarget;
            var called = false;
            var fenced = false;
            var pendingCall = false;
            for (var current = branchIndex + 1; current < body.Count; current++)
            {
                var instruction = body[current];
                if (instruction.IP >= merge || instruction.IsInvalid || instruction.SegmentPrefix is Register.FS or Register.GS) return 0;
                if (instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Kind == OpKind.Memory && ByteGlobal(instruction)
                    && instruction.IPRelativeMemoryAddress == flag && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 1)
                    return called && fenced && !pendingCall && instruction.NextIP == merge ? flag : 0;
                if (instruction.FlowControl == FlowControl.Call)
                {
                    if (pendingCall || instruction.Op0Kind != OpKind.NearBranch64 || instruction.NearBranchTarget != initializer) return 0;
                    called = true;
                    pendingCall = true;
                    fenced = false;
                    continue;
                }
                if (instruction.Mnemonic == Mnemonic.Or && instruction.HasLockPrefix && instruction.Op0Kind == OpKind.Memory
                    && !instruction.HasXacquirePrefix && !instruction.HasXreleasePrefix
                    && instruction.MemoryBase == Register.RSP && instruction.MemoryIndex == Register.None
                    && instruction.MemorySize.GetSize() is 4 or 8 && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) == 0)
                {
                    if (!called) return 0;
                    fenced = true;
                    pendingCall = false;
                    continue;
                }
                if (instruction.FlowControl != FlowControl.Next || instruction.HasLockPrefix
                    || instruction.Mnemonic is not (Mnemonic.Nop or Mnemonic.Lea or Mnemonic.Mov)
                    || instruction.Op0Kind == OpKind.Memory) return 0;
            }
            return 0;
        }
        return 0;
    }

    internal static HashSet<ulong> FindAll(IReadOnlyList<Instruction> body, ulong initializer)
    {
        var flags = new HashSet<ulong>();
        if (initializer == 0) return flags;
        // Inlined getters can introduce additional independent guards after
        // a previous merge. Each complete call/fence/publication region must
        // supply its own proof; an earlier branch is not part of that region.
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.Mnemonic != Mnemonic.Cmp || instruction.Op0Kind != OpKind.Memory
                || !instruction.Op1Kind.IsImmediate() || instruction.GetImmediate(1) != 0 || !ByteGlobal(instruction)) continue;
            var flag = Find(body.Skip(index).ToArray(), initializer);
            if (flag != 0) flags.Add(flag);
        }
        return flags;
    }

    private static bool ByteGlobal(Instruction instruction) => instruction.MemoryBase == Register.RIP
        && instruction.MemoryIndex == Register.None && instruction.MemorySize.GetSize() == 1
        && instruction.SegmentPrefix is not (Register.FS or Register.GS);

    private static bool FlagTransparent(Instruction instruction) => !instruction.IsInvalid && instruction.FlowControl == FlowControl.Next
        && !instruction.HasLockPrefix && instruction.RflagsModified == RflagsBits.None && instruction.RflagsRead == RflagsBits.None
        && instruction.SegmentPrefix is not (Register.FS or Register.GS)
        && (instruction.Mnemonic == Mnemonic.Nop
            || instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Lea && instruction.Op0Kind == OpKind.Register);
}
