using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Proves that a native x64 callee unconditionally writes every byte [0, size)
// of its hidden return buffer along every non-throwing entry path before reading
// any unwritten buffer byte, passing/storing the buffer pointer, or performing
// any indirect control transfer. The caller must still independently prove
// that the buffer does not alias any other argument or escaped memory.
internal static class X86ReturnBufferEntryOverwrite
{
    private const ushort ArgRegMask = (1 << 1) | (1 << 2) | (1 << 8) | (1 << 9); // RCX, RDX, R8, R9
    private const ushort NonVolatileMask = (1 << 3) | (1 << 5) | (1 << 6) | (1 << 7)
        | (1 << 12) | (1 << 13) | (1 << 14) | (1 << 15); // RBX, RBP, RSI, RDI, R12..R15

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<(ulong Address, Register Buffer, int Size), bool>> Cache = new();

    internal static bool OverwritesAllBytes(MethodAnalysisContext method, Register buffer, int size)
    {
        if (size is <= 0 or > 4096 || method.UnderlyingPointer == 0
            || method.AppContext.Binary is not PE { is32Bit: false } pe
            || method.AppContext.InstructionSet is not X86InstructionSet)
            return false;
        var table = Cache.GetValue(method.AppContext, _ => new());
        var app = method.AppContext;
        return table.GetOrAdd((method.UnderlyingPointer, buffer, size), key =>
        {
            var entry = key.Address;
            var limit = entry + 0x4000UL;
            var decoded = new Dictionary<ulong, Instruction?>();

            Instruction? Decode(ulong ip)
            {
                if (ip < entry || ip >= limit) return null;
                if (decoded.TryGetValue(ip, out var cached)) return cached;
                if (!pe.TryReadReadOnlyBytes(ip, 15, out var bytes)) return decoded[ip] = null;
                var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
                decoder.IP = ip;
                var ins = decoder.Decode();
                return decoded[ip] = ins.IsInvalid || !pe.TryReadReadOnlyExecutableBytes(ip, ins.Length, out _) ? null : ins;
            }

            bool IsZeroArgNonReturning(ulong target) => target != 0
                && ThrowHelperRecovery.GetThrownException(app, target) != null;

            bool IsNonReturning(ulong target) => target != 0 && (
                ThrowHelperRecovery.GetThrownException(app, target) != null
                || X86ExceptionHelpers.IsPureRaiser(app, target)
                || X86ExceptionHelpers.GetStackResetRaiser(app, target) != null
                || X86ExceptionHelpers.IsInvalidCastRaiser(app, target)
                || X86NativeNonReturningCalls.ForApplication(app, target));

            return OverwritesAllBytesCore(entry, Decode, key.Buffer, key.Size, pe.IsExceptionHandlerFree,
                IsZeroArgNonReturning, IsNonReturning);
        });
    }

    internal static bool OverwritesAllBytes(IReadOnlyList<Instruction> body, Register buffer, int size,
        Func<ulong, bool>? isExceptionHandlerFree = null,
        Func<ulong, bool>? isZeroArgNonReturning = null,
        Func<ulong, bool>? isNonReturning = null)
    {
        if (body.Count == 0 || size is <= 0 or > 4096 || buffer.GetSize() != 8)
            return false;
        var byAddress = new Dictionary<ulong, Instruction>(body.Count);
        for (var i = 0; i < body.Count; i++)
            byAddress[body[i].IP] = body[i];

        Instruction? ReadFromBody(ulong ip) => byAddress.TryGetValue(ip, out var ins) ? ins : null;
        return OverwritesAllBytesCore(body[0].IP, ReadFromBody, buffer, size, isExceptionHandlerFree,
            isZeroArgNonReturning, isNonReturning);
    }

    private static bool OverwritesAllBytesCore(ulong entryIp, Func<ulong, Instruction?> decode, Register buffer, int size,
        Func<ulong, bool>? isExceptionHandlerFree,
        Func<ulong, bool>? isZeroArgNonReturning,
        Func<ulong, bool>? isNonReturning)
    {
        var bufferBit = RegBit(buffer);
        if (bufferBit == 0) return false;

        var factory = new InstructionInfoFactory();
        var pending = new Stack<(ulong Ip, ushort Aliases, ulong WrittenLow, HashSet<int>? WrittenHigh)>();
        pending.Push((entryIp, bufferBit, 0UL, size > 64 ? new HashSet<int>() : null));

        var seenSmall = size <= 64 ? new HashSet<(ulong Ip, ushort Aliases, ulong Written)>() : null;
        var seenLarge = size > 64 ? new HashSet<(ulong Ip, ushort Aliases, string WrittenKey)>() : null;
        var fullLowMask = size >= 64 ? ulong.MaxValue : ((1UL << size) - 1UL);
        var completedAnyPath = false;
        var steps = 0;
        const int MaxSteps = 4096;

        while (pending.Count > 0)
        {
            var (ip, aliases, writtenLow, writtenHigh) = pending.Pop();
            if (++steps > MaxSteps) return false;

            if (IsComplete(writtenLow, writtenHigh, size, fullLowMask))
            {
                completedAnyPath = true;
                continue;
            }

            if (size <= 64)
            {
                if (!seenSmall!.Add((ip, aliases, writtenLow))) continue;
            }
            else
            {
                if (!seenLarge!.Add((ip, aliases, BuildWrittenKey(writtenLow, writtenHigh!)))) continue;
            }

            if (decode(ip) is not { } instruction || instruction.IsInvalid || instruction.IP != ip || instruction.NextIP <= ip)
                return false;

            if (instruction.HasLockPrefix && instruction.Mnemonic is not (Mnemonic.Or or Mnemonic.Cmpxchg or Mnemonic.Xadd)
                || instruction.HasXacquirePrefix || instruction.HasXreleasePrefix
                || instruction.HasRepPrefix || instruction.HasRepnePrefix
                || instruction.SegmentPrefix is Register.FS or Register.GS)
                return false;
            if (isExceptionHandlerFree != null && !isExceptionHandlerFree(instruction.IP))
                return false;

            var info = factory.GetInfo(instruction);

            var isPlainStore = !instruction.HasLockPrefix && instruction.Mnemonic is Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movaps
                or Mnemonic.Movdqu or Mnemonic.Movdqa or Mnemonic.Movsd or Mnemonic.Movss or Mnemonic.Movq or Mnemonic.Movd;
            var wroteBufferViaMemory = false;

            foreach (var memory in info.GetUsedMemory())
            {
                if (memory.Access is OpAccess.None or OpAccess.NoMemAccess) continue;
                var baseBit = RegBit(memory.Base.GetFullRegister());
                if ((aliases & baseBit) != 0)
                {
                    if (memory.Index != Register.None) return false;
                    var width = memory.MemorySize.GetSize();
                    var disp = unchecked((long)memory.Displacement);
                    if (width <= 0 || disp < 0 || disp + width > size) return false;
                    if (memory.Access == OpAccess.Write && isPlainStore && instruction.Op0Kind == OpKind.Memory)
                    {
                        if (instruction.Op1Kind == OpKind.Register && (aliases & RegBit(instruction.Op1Register.GetFullRegister())) != 0)
                            return false;
                        for (var offset = 0; offset < width; offset++)
                            MarkWritten((int)disp + offset, ref writtenLow, writtenHigh);
                        wroteBufferViaMemory = true;
                    }
                    else
                    {
                        for (var offset = 0; offset < width; offset++)
                            if (!IsByteWritten((int)disp + offset, writtenLow, writtenHigh))
                                return false;
                    }
                }
                else if (memory.Index != Register.None && (aliases & RegBit(memory.Index.GetFullRegister())) != 0)
                {
                    return false;
                }
            }

            if (IsComplete(writtenLow, writtenHigh, size, fullLowMask))
            {
                completedAnyPath = true;
                continue;
            }

            // Any LEA derived from a buffer alias could escape an interior pointer.
            if (instruction.Mnemonic == Mnemonic.Lea
                && ((aliases & RegBit(instruction.MemoryBase.GetFullRegister())) != 0
                    || instruction.MemoryIndex != Register.None && (aliases & RegBit(instruction.MemoryIndex.GetFullRegister())) != 0))
                return false;

            // Storing a buffer alias register to memory (stack or heap) allows it to escape.
            if (instruction.Op0Kind == OpKind.Memory && instruction.Op1Kind == OpKind.Register
                && (aliases & RegBit(instruction.Op1Register.GetFullRegister())) != 0)
                return false;

            if (instruction.FlowControl == FlowControl.Call)
            {
                if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                var target = instruction.NearBranchTarget;
                if (isZeroArgNonReturning?.Invoke(target) == true)
                {
                    // Proven zero-argument non-returning throw helper: never reads RCX/RDX/R8/R9 and never returns.
                    continue;
                }
                if ((aliases & ArgRegMask) != 0) return false;
                if (isNonReturning?.Invoke(target) == true)
                {
                    // Proven non-returning call receiving no buffer alias: never returns with unwritten bytes.
                    continue;
                }
                aliases = (ushort)(aliases & NonVolatileMask);
                pending.Push((instruction.NextIP, aliases, writtenLow, CloneHigh(writtenHigh)));
                continue;
            }

            if (instruction.FlowControl == FlowControl.IndirectCall)
            {
                if ((aliases & ArgRegMask) != 0) return false;
                if (instruction.Op0Kind == OpKind.Register
                    && (aliases & RegBit(instruction.Op0Register.GetFullRegister())) != 0)
                    return false;
                aliases = (ushort)(aliases & NonVolatileMask);
                pending.Push((instruction.NextIP, aliases, writtenLow, CloneHigh(writtenHigh)));
                continue;
            }

            if (instruction.FlowControl is FlowControl.IndirectBranch
                or FlowControl.Return or FlowControl.Interrupt or FlowControl.Exception)
                return false;

            // Track register-to-register copies of the buffer alias; reject any other
            // instruction that reads a buffer alias register.
            ushort copiedToBit = 0;
            if (instruction.Mnemonic == Mnemonic.Mov
                && instruction.Op0Kind == OpKind.Register && instruction.Op1Kind == OpKind.Register
                && instruction.Op0Register.GetSize() == 8 && instruction.Op1Register.GetSize() == 8
                && (aliases & RegBit(instruction.Op1Register)) != 0)
            {
                copiedToBit = RegBit(instruction.Op0Register);
            }
            else if (!wroteBufferViaMemory && aliases != 0)
            {
                foreach (var used in info.GetUsedRegisters())
                {
                    var uBit = RegBit(used.Register.GetFullRegister());
                    if ((aliases & uBit) == 0) continue;
                    if (used.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.CondRead or OpAccess.ReadCondWrite)
                    {
                        if (!(isPlainStore && instruction.Op1Kind == OpKind.Memory
                            && instruction.MemoryBase.GetFullRegister() == used.Register.GetFullRegister()))
                            return false;
                    }
                }
            }

            foreach (var used in info.GetUsedRegisters())
                if (used.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    aliases = (ushort)(aliases & ~RegBit(used.Register.GetFullRegister()));
            aliases = (ushort)(aliases | copiedToBit);

            if (instruction.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                pending.Push((instruction.NearBranchTarget, aliases, writtenLow, CloneHigh(writtenHigh)));
                continue;
            }
            if (instruction.FlowControl == FlowControl.ConditionalBranch)
            {
                if (instruction.Op0Kind != OpKind.NearBranch64) return false;
                pending.Push((instruction.NearBranchTarget, aliases, writtenLow, CloneHigh(writtenHigh)));
                pending.Push((instruction.NextIP, aliases, writtenLow, CloneHigh(writtenHigh)));
                continue;
            }

            pending.Push((instruction.NextIP, aliases, writtenLow, writtenHigh));
        }

        return completedAnyPath;
    }

    private static bool IsComplete(ulong writtenLow, HashSet<int>? writtenHigh, int size, ulong fullLowMask) =>
        size <= 64
            ? (writtenLow & fullLowMask) == fullLowMask
            : writtenLow == ulong.MaxValue && writtenHigh!.Count == size - 64;

    private static void MarkWritten(int byteOffset, ref ulong writtenLow, HashSet<int>? writtenHigh)
    {
        if (byteOffset < 64) writtenLow |= 1UL << byteOffset;
        else writtenHigh!.Add(byteOffset);
    }

    private static bool IsByteWritten(int byteOffset, ulong writtenLow, HashSet<int>? writtenHigh) =>
        byteOffset < 64 ? ((writtenLow >> byteOffset) & 1UL) != 0 : writtenHigh!.Contains(byteOffset);

    private static HashSet<int>? CloneHigh(HashSet<int>? high) => high == null ? null : new HashSet<int>(high);

    private static string BuildWrittenKey(ulong writtenLow, HashSet<int> writtenHigh) =>
        writtenHigh.Count == 0 ? writtenLow.ToString("X") : writtenLow.ToString("X") + ":" + string.Join(",", writtenHigh.OrderBy(x => x));

    private static ushort RegBit(Register register) => register switch
    {
        Register.RAX => 1 << 0, Register.RCX => 1 << 1, Register.RDX => 1 << 2, Register.RBX => 1 << 3,
        Register.RSP => 1 << 4, Register.RBP => 1 << 5, Register.RSI => 1 << 6, Register.RDI => 1 << 7,
        Register.R8 => 1 << 8, Register.R9 => 1 << 9, Register.R10 => 1 << 10, Register.R11 => 1 << 11,
        Register.R12 => 1 << 12, Register.R13 => 1 << 13, Register.R14 => 1 << 14, Register.R15 => 1 << 15,
        _ => 0,
    };
}
