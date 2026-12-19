using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Extensions;
using Iced.Intel;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.InstructionSets;

// Leaf routines may have no static unwind interval. Discover their closed
// reachable instruction graph from an actual call entry, then prove every
// table lookup's image constant and unsigned index bound on every incoming path.
internal static class X86LeafSwitchTargets
{
    private const int MaximumBytes = 32768;
    private const int MaximumInstructions = 4096;
    private sealed record Shape(Instruction Load, Instruction Add, Instruction Jump);
    private readonly record struct State(bool Image, bool Index64, uint? Upper, uint? Comparison,
        uint? SourceUpper, uint? SourceComparison);
    internal sealed record Graph(Dictionary<ulong, ulong[]> Targets, HashSet<ulong> Addresses);

    internal static Dictionary<ulong, ulong[]> Read(PE pe, ulong entry)
        => ReadGraph(pe, entry).Targets;

    internal static Graph ReadGraph(PE pe, ulong entry)
    {
        var empty = new Graph([], []);
        if (pe.is32Bit || !pe.IsExceptionHandlerFree(entry)) return empty;
        var body = new Dictionary<ulong, Instruction>();
        var targets = new Dictionary<ulong, ulong[]>();
        var occupied = new bool[MaximumBytes];
        var pending = new Stack<ulong>(); pending.Push(entry);
        bool Within(ulong address) => address >= entry && address - entry < MaximumBytes;
        while (true)
        {
            while (pending.Count != 0)
            {
                var address = pending.Pop();
                if (body.ContainsKey(address)) continue;
                if (!Within(address) || body.Count >= MaximumInstructions || !pe.IsExceptionHandlerFree(address)
                    || !pe.TryReadReadOnlyBytes(address, 15, out var bytes)) return empty;
                var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes)); decoder.IP = address;
                var instruction = decoder.Decode();
                if (instruction.IsInvalid || instruction.NextIP <= address || !Within(instruction.NextIP - 1)
                    || !pe.TryReadReadOnlyExecutableBytes(address, instruction.Length, out _)) return empty;
                var offset = (int)(address - entry);
                for (var index = offset; index < offset + instruction.Length; index++)
                { if (occupied[index]) return empty; occupied[index] = true; }
                body.Add(address, instruction);
                switch (instruction.FlowControl)
                {
                    case FlowControl.Next: pending.Push(instruction.NextIP); break;
                    case FlowControl.Return: break;
                    case FlowControl.ConditionalBranch:
                        if (instruction.Op0Kind != OpKind.NearBranch64 || !Within(instruction.NearBranchTarget)) return empty;
                        pending.Push(instruction.NextIP); pending.Push(instruction.NearBranchTarget); break;
                    case FlowControl.UnconditionalBranch:
                        if (instruction.Op0Kind != OpKind.NearBranch64) return empty;
                        if (Within(instruction.NearBranchTarget)) pending.Push(instruction.NearBranchTarget);
                        break; // An external tail remains a real edge for the input walker.
                    case FlowControl.IndirectBranch:
                        if (instruction.Mnemonic != Mnemonic.Jmp || instruction.Op0Kind != OpKind.Register) return empty;
                        break;
                    default: return empty; // Calls and unknown exits are not leaf evidence.
                }
            }
            var shapes = Shapes(body.Values.OrderBy(instruction => instruction.IP).ToArray());
            var expanded = false;
            foreach (var shape in shapes)
            {
                if (!Table(shape, body.Values, pe.TryReadReadOnlyUnrelocatedBytes, out var resolved)) return empty;
                if (resolved.Any(target => !Within(target))) return empty;
                if (targets.TryGetValue(shape.Jump.IP, out var previous) && previous.SequenceEqual(resolved)) continue;
                targets[shape.Jump.IP] = resolved;
                foreach (var target in resolved) pending.Push(target);
                expanded = true;
            }
            if (expanded) continue;
            if (targets.Count == 0 || body.Values.Any(instruction => instruction.FlowControl == FlowControl.IndirectBranch
                && !targets.ContainsKey(instruction.IP))) return empty;
            if (shapes.Any(shape => !Prove(entry, shape, body, targets))) return empty;
            return new Graph(targets, new HashSet<ulong>(body.Keys));
        }
    }

    private static List<Shape> Shapes(IReadOnlyList<Instruction> body)
    {
        var result = new List<Shape>();
        for (var index = 0; index + 2 < body.Count; index++)
        {
            var load = body[index]; var add = body[index + 1]; var jump = body[index + 2];
            if (load.NextIP != add.IP || add.NextIP != jump.IP || load.Mnemonic != Mnemonic.Mov
                || load.Op0Kind != OpKind.Register || load.Op0Register.GetSize() != 4
                || load.Op1Kind != OpKind.Memory || load.MemorySize.GetSize() != 4 || load.MemoryIndexScale != 4
                || load.MemoryBase.GetSize() != 8 || load.MemoryIndex.GetSize() != 8 || load.SegmentPrefix != Register.None
                || load.MemoryBase == load.MemoryIndex || load.MemoryBase == load.Op0Register.GetFullRegister()
                || add.Mnemonic != Mnemonic.Add || add.Op0Kind != OpKind.Register || add.Op1Kind != OpKind.Register
                || add.Op0Register != load.Op0Register.GetFullRegister() || add.Op1Register != load.MemoryBase
                || jump.Mnemonic != Mnemonic.Jmp || jump.Op0Kind != OpKind.Register || jump.Op0Register != add.Op0Register) continue;
            result.Add(new(load, add, jump));
        }
        return result;
    }

    private static bool Table(Shape shape, IEnumerable<Instruction> body, X86JumpTableRecovery.TableReader read,
        out ulong[] targets)
    {
        targets = [];
        var images = body.Where(instruction => Image(instruction, shape.Load.MemoryBase))
            .Select(instruction => instruction.IPRelativeMemoryAddress).Distinct().ToArray();
        var source = CopySource(shape, body);
        var bounds = body.SelectMany(instruction => new[] { Compare(instruction, shape.Load.MemoryIndex), Compare(instruction, source) })
            .Where(maximum => maximum is < 4096).Select(maximum => maximum!.Value).ToArray();
        if (images.Length != 1 || bounds.Length == 0) return false;
        var count = (int)bounds.Max() + 1;
        if (!read(unchecked(images[0] + shape.Load.MemoryDisplacement64), count * 4, out var bytes) || bytes.Length != count * 4) return false;
        targets = new ulong[count];
        for (var index = 0; index < count; index++) targets[index] = unchecked(images[0] + BitConverter.ToUInt32(bytes, index * 4));
        return true;
    }

    private static bool Prove(ulong entry, Shape shape, IReadOnlyDictionary<ulong, Instruction> body,
        IReadOnlyDictionary<ulong, ulong[]> targets)
    {
        // A lookup must be followed by its ADD and JMP without any alternate
        // direct or switch entry that could skip the validated table load.
        bool Middle(ulong address) => address > shape.Load.IP && address <= shape.Jump.IP;
        if (body.Values.Any(instruction => instruction.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && Middle(instruction.NearBranchTarget)) || targets.Values.SelectMany(value => value).Any(Middle)) return false;
        var image = body.Values.Where(instruction => Image(instruction, shape.Load.MemoryBase)).First().IPRelativeMemoryAddress;
        var maximum = (uint)targets[shape.Jump.IP].Length - 1;
        var source = CopySource(shape, body.Values);
        var pending = new Stack<(ulong Address, State State)>(); pending.Push((entry, default));
        var seen = new HashSet<(ulong, State)>(); var info = new InstructionInfoFactory(); var reached = false;
        while (pending.Count != 0)
        {
            var (address, state) = pending.Pop();
            if (!seen.Add((address, state))) continue;
            if (seen.Count > 32768 || !body.TryGetValue(address, out var instruction)) return false;
            if (address == shape.Load.IP)
            {
                if (!state.Image || !state.Index64 || state.Upper is not { } upper || upper > maximum) return false;
                reached = true;
            }
            var used = info.GetInfo(instruction).GetUsedRegisters();
            if (Image(instruction, shape.Load.MemoryBase)) state = state with { Image = instruction.IPRelativeMemoryAddress == image };
            else if (used.Any(register => register.Register.GetFullRegister() == shape.Load.MemoryBase && Writes(register.Access)))
                state = state with { Image = false };
            if ((instruction.RflagsModified & (RflagsBits.CF | RflagsBits.ZF)) != 0)
                state = state with { Comparison = null, SourceComparison = null };
            if (SignedCopy(instruction, shape.Load.MemoryIndex))
            {
                // MOVSXD reads only the source dword. The unsigned guard must
                // constrain that exact source, without any intervening write,
                // on every incoming path. Its bounded nonnegative value then
                // becomes the complete 64-bit table index.
                var upper = instruction.Op1Register.GetFullRegister() == shape.Load.MemoryIndex ? state.Upper
                    : instruction.Op1Register.GetFullRegister() == source ? state.SourceUpper : null;
                state = state with { Index64 = upper is <= int.MaxValue, Upper = upper, Comparison = null };
            }
            else if (instruction.Mnemonic == Mnemonic.Cdqe && shape.Load.MemoryIndex == Register.RAX)
                state = state with { Index64 = state.Upper is <= int.MaxValue };
            else if (used.Any(register => register.Register.GetFullRegister() == shape.Load.MemoryIndex && Writes(register.Access)))
            {
                var full32 = instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == shape.Load.MemoryIndex
                    && instruction.Op0Register.GetSize() == 4 && used.Any(register => register.Register.GetFullRegister() == shape.Load.MemoryIndex
                        && register.Access is OpAccess.Write or OpAccess.ReadWrite);
                var partial = instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == shape.Load.MemoryIndex
                    && instruction.Op0Register.GetSize() < 4;
                state = state with { Index64 = full32 || partial && state.Index64, Upper = null, Comparison = null };
            }
            if (source != Register.None && used.Any(register => register.Register.GetFullRegister() == source && Writes(register.Access)))
                state = state with { SourceUpper = null, SourceComparison = null };
            if (Compare(instruction, shape.Load.MemoryIndex) is { } compared) state = state with { Comparison = compared };
            if (Compare(instruction, source) is { } sourceCompared) state = state with { SourceComparison = sourceCompared };
            switch (instruction.FlowControl)
            {
                case FlowControl.Next: pending.Push((instruction.NextIP, state)); break;
                case FlowControl.Return: break;
                case FlowControl.UnconditionalBranch:
                    if (body.ContainsKey(instruction.NearBranchTarget)) pending.Push((instruction.NearBranchTarget, state));
                    break;
                case FlowControl.ConditionalBranch:
                    var bounded = state.Comparison is { } bound
                        ? state with { Upper = state.Upper is { } prior ? Math.Min(prior, bound) : bound } : state;
                    if (state.SourceComparison is { } sourceBound)
                        bounded = bounded with { SourceUpper = state.SourceUpper is { } sourcePrior ? Math.Min(sourcePrior, sourceBound) : sourceBound };
                    pending.Push((instruction.NearBranchTarget, instruction.Mnemonic == Mnemonic.Jbe ? bounded : state));
                    pending.Push((instruction.NextIP, instruction.Mnemonic == Mnemonic.Ja ? bounded : state));
                    break;
                case FlowControl.IndirectBranch:
                    if (!targets.TryGetValue(address, out var branches)) return false;
                    foreach (var target in branches) pending.Push((target, state));
                    break;
                default: return false;
            }
        }
        return reached;
    }

    private static bool SignedCopy(Instruction instruction, Register destination) => instruction.Mnemonic == Mnemonic.Movsxd
        && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == destination && destination.GetSize() == 8
        && instruction.Op1Kind == OpKind.Register && instruction.Op1Register.GetSize() == 4;

    private static Register CopySource(Shape shape, IEnumerable<Instruction> body)
    {
        // Keep an existing direct index bound. Copies and comparisons in a
        // later return path cannot enlarge that dispatch's proven table.
        if (body.Any(instruction => Compare(instruction, shape.Load.MemoryIndex) is < 4096)) return Register.None;
        var sources = body.Where(instruction => SignedCopy(instruction, shape.Load.MemoryIndex))
            .Select(instruction => instruction.Op1Register.GetFullRegister()).Where(register => register != shape.Load.MemoryIndex).Distinct().ToArray();
        // Different copy sources need separate facts. Do not choose one merely
        // because its comparison happens to make the table readable.
        return sources.Length == 1 ? sources[0] : Register.None;
    }

    private static bool Image(Instruction instruction, Register register) => instruction.Mnemonic == Mnemonic.Lea
        && instruction.Op0Kind == OpKind.Register && instruction.Op0Register == register && register.GetSize() == 8
        && instruction.IsIPRelativeMemoryOperand && instruction.MemoryIndex == Register.None && instruction.SegmentPrefix == Register.None;

    private static uint? Compare(Instruction instruction, Register register) => instruction.Mnemonic == Mnemonic.Cmp
        && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register && instruction.Op0Register.GetSize() == 4
        && instruction.Op1Kind.IsImmediate() && instruction.GetImmediate(1) <= uint.MaxValue ? (uint)instruction.GetImmediate(1) : null;

    private static bool Writes(OpAccess access) => access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite;
}
