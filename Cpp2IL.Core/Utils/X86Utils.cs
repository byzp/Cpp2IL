using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Iced.Intel;
using LibCpp2IL;

namespace Cpp2IL.Core.Utils;

public static class X86Utils
{
    private static readonly Regex UpscaleRegex = new Regex("(?:^|([^a-zA-Z]))e([a-z]{2})", RegexOptions.Compiled);
    private static readonly ConcurrentDictionary<string, string> CachedUpscaledRegisters = new();
    private static readonly ConcurrentDictionary<Register, string> CachedX86RegNamesNew = new();

    public static unsafe InstructionList Disassemble(ReadOnlySpan<byte> bytes, ulong methodBase, bool is32Bit)
    {
        fixed (byte* ptr = bytes)
        {
            var codeReader = new MemoryCodeReader(ptr, bytes.Length);
            var decoder = Decoder.Create(is32Bit ? 32 : 64, codeReader);
            decoder.IP = methodBase;
            var endRip = decoder.IP + (uint)bytes.Length;

            InstructionList instructions = [];
            while (decoder.IP < endRip)
                instructions.Add(decoder.Decode());

            return instructions;
        }
    }

    public static unsafe InstructionList Iterate(ReadOnlySpan<byte> bytes, ulong methodBase, bool is32Bit)
    {
        fixed (byte* ptr = bytes)
        {
            var codeReader = new MemoryCodeReader(ptr, bytes.Length);
            var decoder = Decoder.Create(is32Bit ? 32 : 64, codeReader);
            decoder.IP = methodBase;

            InstructionList instructions = [];

            decoder.Decode(out var instruction);
            while (!instruction.IsInvalid)
            {
                instructions.Add(instruction);
                decoder.Decode(out instruction);
            }

            return instructions;
        }
    }

    public static IEnumerable<Instruction> Iterate(MethodAnalysisContext context)
    {
        return Iterate(context.RawBytes.AsSpan(), context.UnderlyingPointer, context.AppContext.Binary.is32Bit);
    }

    public static BinarySlice GetRawManagedOrCaCacheGenMethodBody(ulong ptr, bool isCaGen, ApplicationAnalysisContext appContext)
    {
        var binary = appContext.Binary;
        var rawAddr = binary.MapVirtualAddressToRaw(ptr, false);

        if (rawAddr <= 0)
            return BinarySlice.Empty;

        var virtStartNextFunc = appContext.GetAddressOfNextFunctionStart(ptr);

        if (virtStartNextFunc == 0 || (isCaGen && virtStartNextFunc - ptr > 50000))
        {
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        var ra2 = binary.MapVirtualAddressToRaw(virtStartNextFunc, false);

        if (ra2 <= 0)
        {
            //Don't have a known end point => fall back
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        var startOfNextFunc = (int)ra2;

        if (startOfNextFunc < rawAddr)
        {
            Logger.WarnNewline($"StartOfNextFunc returned va 0x{virtStartNextFunc:X}, raw address 0x{startOfNextFunc:X}, for raw address 0x{rawAddr:X}. It should be more than raw address. Falling back to manual, slow, decompiler-based approach.");
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        var rawBinary = binary.GetRawBinaryContent();

        if (startOfNextFunc > rawBinary.Length)
        {
            Logger.WarnNewline($"StartOfNextFunc returned va 0x{virtStartNextFunc:X}, raw address 0x{startOfNextFunc:X}, for raw address 0x{rawAddr:X}. LastPos should be less than the raw array length. Falling back to manual, slow, decompiler-based approach.");
            GetMethodBodyAtVirtAddressNew(ptr, false, appContext, out var ret);
            return ret;
        }

        return new BinarySlice(binary, (int)rawAddr, GetMethodCodeLength(rawBinary, (int)rawAddr, startOfNextFunc, binary.is32Bit));
    }

    internal static unsafe int GetMethodCodeLength(ReadOnlySpan<byte> rawBinary, int start, int end, bool is32Bit = false)
    {
        // An immediate or displacement can look like a code RVA. That is not
        // evidence of a jump table or an end of executable code. Keep the whole
        // known function range; only its trailing int3 padding is excluded.
        if (start < 0 || end <= start || end > rawBinary.Length)
            throw new ArgumentOutOfRangeException(nameof(end));
        var bytes = rawBinary.Slice(start, end - start);
        fixed (byte* pointer = bytes)
        {
            var decoder = Decoder.Create(is32Bit ? 32 : 64, new MemoryCodeReader(pointer, bytes.Length));
            var length = 0;
            while (decoder.IP < (ulong)bytes.Length)
            {
                var instruction = decoder.Decode();
                if (instruction.Code != Code.Int3)
                    length = (int)decoder.IP;
            }
            return Math.Max(1, length);
        }
    }

    public static InstructionList GetMethodBodyAtVirtAddressNew(ulong addr, bool peek, ApplicationAnalysisContext appContext, int peekLength = DefaultPeekLength) => GetMethodBodyAtVirtAddressNew(addr, peek, appContext, out _, peekLength);

    public const int DefaultPeekLength = 50;

    public static InstructionList GetMethodBodyAtVirtAddressNew(ulong addr, bool peek, ApplicationAnalysisContext appContext, out BinarySlice rawBytes, int peekLength = DefaultPeekLength)
    {
        var binary = appContext.Binary;
        var ret = new InstructionList();
        var rawAddr = binary.MapVirtualAddressToRaw(addr);

        if (rawAddr < 0 || rawAddr >= binary.RawLength)
        {
            Logger.ErrorNewline($"Invalid call to GetMethodBodyAtVirtAddressNew, virt addr {addr} resolves to raw {rawAddr} which is out of bounds");
            rawBytes = BinarySlice.Empty;
            return ret;
        }

        var functionStart = addr;
        var functionLength = 0;
        var rawBinary = binary.GetRawBinaryContent();
        var startOfNextFunc = appContext.GetAddressOfNextFunctionStart(addr);
        var startOffset = (int)rawAddr;
        var con = true;

        while (con)
        {
            if (addr >= startOfNextFunc)
                break;

            functionLength++;

            ret = Disassemble(rawBinary.Slice(startOffset, functionLength), functionStart, binary.is32Bit);

            if (ret.All(i => i.Mnemonic != Mnemonic.INVALID) && ret.Any(i => i.Code == Code.Int3))
                con = false;

            if (peek && functionLength > peekLength)
                con = false;
            else if (functionLength > 50000)
                con = false; // Sanity breakout.

            addr++;
            if (startOffset + functionLength >= rawBinary.Length)
                con = false;
        }

        rawBytes = new BinarySlice(binary, startOffset, functionLength);

        return ret;
    }

    public static string UpscaleRegisters(string replaceIn)
    {
        if (CachedUpscaledRegisters.TryGetValue(replaceIn, out var reg))
            return reg;

        if (replaceIn.Length < 2) return replaceIn;

        //Special case the few 8-bit register: "al" => "rax" etc
        if (replaceIn == "al")
            return "rax";
        if (replaceIn == "bl")
            return "rbx";
        if (replaceIn == "dl")
            return "rdx";
        if (replaceIn == "ax")
            return "rax";
        if (replaceIn == "cx" || replaceIn == "cl")
            return "rcx";

        //R9d, etc.
        if (replaceIn[0] == 'r' && replaceIn[^1] == 'd')
            return replaceIn.Substring(0, replaceIn.Length - 1);

        var ret = UpscaleRegex.Replace(replaceIn, "$1r$2");
        CachedUpscaledRegisters.TryAdd(replaceIn, ret);

        return ret;
    }

    public static string GetFloatingRegister(string original)
    {
        switch (original)
        {
            case "rcx":
                return "xmm0";
            case "rdx":
                return "xmm1";
            case "r8":
                return "xmm2";
            case "r9":
                return "xmm3";
            default:
                return original;
        }
    }

    public static string GetRegisterName(Register register)
    {
        if (register == Register.None) return "";

        if (!CachedX86RegNamesNew.TryGetValue(register, out var ret))
        {
            if (!register.IsVectorRegister())
                ret = register.GetFullRegister().ToString().ToLowerInvariant();
            else
                ret = UpscaleRegisters(register.ToString().ToLower());

            CachedX86RegNamesNew[register] = ret;
        }

        return ret;
    }

    private sealed unsafe class MemoryCodeReader(byte* ptr, int length) : CodeReader
    {
        private int _position;

        public override int ReadByte()
        {
            if (_position >= length)
                return -1;

            return ptr[_position++];
        }
    }
}
