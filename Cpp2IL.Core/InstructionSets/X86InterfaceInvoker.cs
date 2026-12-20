using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// The compiler's zero-argument interface invoker forwards this in RCX and
// the chosen entry's MethodInfo in RDX. Its incoming CX is the interface slot.
internal sealed class X86InterfaceInvoker
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, X86InterfaceInvoker> Cache = new();
    private readonly Func<ulong, int, IReadOnlyList<Instruction>?> read;
    private readonly ulong slowLookup;
    private readonly ConcurrentDictionary<ulong, bool> results = new();

    internal X86InterfaceInvoker(Func<ulong, int, IReadOnlyList<Instruction>?> read, ulong virtualMethodExport)
    {
        this.read = read;
        // The exported virtual-method API independently names this runtime
        // lookup, including variance, COM initialization and failure handling.
        // A similarly shaped arbitrary application call supplies no identity.
        if (read(virtualMethodExport, 5) is not [{ Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.NearBranch64 } jump]
            || read(jump.NearBranchTarget, 241) is not { } api || Normalize(api) != X86InterfaceInvokerTemplates.VirtualMethodApi)
            return;
        var calls = api.Where(instruction => instruction.Mnemonic == Mnemonic.Call).ToArray();
        if (calls is not [{ Op0Kind: OpKind.NearBranch64 } lookup]
            || read(lookup.NearBranchTarget, 137) is not { } body || Normalize(body) != X86InterfaceInvokerTemplates.SlowLookup)
            return;
        slowLookup = lookup.NearBranchTarget;
    }

    internal static X86InterfaceInvoker ForApplication(ApplicationAnalysisContext app) => Cache.GetValue(app, context =>
    {
        if (context.Binary is not PE { is32Bit: false } pe || context.InstructionSet is not X86InstructionSet
            || context.MetadataVersion is < 27 or > 31.1f)
            return new((_, _) => null, 0);
        IReadOnlyList<Instruction>? Read(ulong address, int length)
        {
            if (address == 0 || !pe.IsExceptionHandlerFree(address)
                || !pe.TryReadReadOnlyExecutableBytes(address, length, out _)
                || !pe.TryReadReadOnlyUnrelocatedBytes(address, length, out var bytes)) return null;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
            var body = new List<Instruction>();
            while (decoder.IP < address + (ulong)length)
            {
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || instruction.NextIP > address + (ulong)length
                    || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix || instruction.HasLockPrefix
                    || instruction.SegmentPrefix is Register.FS or Register.GS) return null;
                body.Add(instruction);
            }
            return body;
        }
        return new(Read, pe.GetVirtualAddressOfExportedFunctionByName("il2cpp_object_get_virtual_method"));
    });

    internal bool IsInvoker(ulong address)
    {
        if (results.TryGetValue(address, out var result)) return result;
        var body = slowLookup == 0 ? null : read(address, 142);
        result = body != null && Normalize(body) == X86InterfaceInvokerTemplates.Invoker
            && body.Where(instruction => instruction.Mnemonic == Mnemonic.Call).ToArray()
                is [{ Op0Kind: OpKind.NearBranch64 } call] && call.NearBranchTarget == slowLookup;
        results[address] = result;
        return result;
    }

    internal static string Normalize(IReadOnlyList<Instruction> body)
    {
        if (body.Count == 0) return "";
        return string.Join("\n", body.Select(instruction =>
        {
            if (instruction.IsIPRelativeMemoryOperand) instruction.MemoryDisplacement64 = 0;
            if (instruction.Mnemonic == Mnemonic.Call && instruction.Op0Kind == OpKind.NearBranch64) instruction.NearBranch64 = 0;
            else if (instruction.Op0Kind == OpKind.NearBranch64) instruction.NearBranch64 -= body[0].IP;
            return X86InstructionSet.FormatInstruction(instruction);
        }));
    }
}
