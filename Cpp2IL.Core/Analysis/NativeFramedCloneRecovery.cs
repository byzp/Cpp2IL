using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.PE;
using Iced.Intel;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Analysis;

internal static class NativeFramedCloneRecovery
{
    internal static bool Run(MethodAnalysisContext caller)
    {
        if (caller.AppContext.Binary is not PE { is32Bit: false } pe) return false;
        return Run(caller, address => Decode(pe, address), X86RegisterInputs.ForApplication(caller.AppContext));
    }

    internal static bool Run(MethodAnalysisContext caller, Func<ulong, Native.Instruction[]?> decode, X86RegisterInputs? inputs)
    {
        var app = caller.AppContext;
        if (app.Binary is not PE { is32Bit: false } || app.InstructionSet is not X86InstructionSet || inputs == null
            || caller.IsStatic || caller.Parameters.Count != 0 || caller.GenericParameters.Count != 0
            || caller.DeclaringType is not { IsValueType: true, GenericParameters.Count: 0 } owner) return false;
        var graph = caller.ControlFlowGraph!;
        var definitions = graph.Instructions.Where(instruction => instruction.Destination is LocalVariable)
            .GroupBy(instruction => (LocalVariable)instruction.Destination!).ToDictionary(group => group.Key, group => group.Count() == 1 ? group.Single() : null);
        var changed = false;
        foreach (var call in graph.Instructions.ToArray())
        {
            if (!call.IsCall || call.IsVirtualCall || call.HasNativeReturnBuffer || call.IsNonReturning
                || call.Operands[0] is not Immediate target || app.MethodsByAddress.ContainsKey(target.UnsignedValue)) continue;
            var argumentBase = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.NativeArgumentRegisters is { } raw
                && (raw.Count != raw.Distinct().Count() || call.Operands.Count != argumentBase + raw.Count + (call.NativeStackArgumentOffsets?.Count ?? 0))) continue;
            if (call.OpCode == OpCode.Call && call.Destination is not LocalVariable { Register.Name: "rax" }) continue;
            var receiverIndex = call.NativeArgumentRegisters == null ? 0 : call.NativeArgumentRegisters.IndexOf("rcx");
            if (receiverIndex < 0 || argumentBase + receiverIndex >= call.Operands.Count) continue;
            var receiver = call.Operands[argumentBase + receiverIndex];
            var origin = Origin(receiver, 0);
            FieldReference? field = origin is AddressOf { Target: FieldReference address } ? address : null;
            if (origin is LocalVariable { IsThis: true } self)
            {
                var first = owner.Fields.Where(candidate => !candidate.IsStatic && (candidate.Attributes & FieldAttributes.Literal) == 0 && candidate.Offset == 0).ToArray();
                if (first is not [var leading]) continue;
                field = new FieldReference(leading, self, 0);
            }
            if (field != null && Origin(field.Local, 0) is LocalVariable { IsThis: true } root)
                field = new FieldReference(field.Field, root, field.Offset);
            if (field == null || !field.Local.IsThis || field.Field.IsStatic || (field.Field.Attributes & FieldAttributes.InitOnly) != 0
                || !ReferenceEquals(field.Field.DeclaringType, owner) || field.Offset != field.Field.Offset
                || field.Field.FieldType is not { IsValueType: true, IsEnumType: false, GenericParameters.Count: 0 } value
                || value is ReferencedTypeAnalysisContext) continue;
            try { NativeStackValueArguments.RequireStorageLayout(owner, true, false); NativeStackValueArguments.RequireStorageLayout(value, true, false); }
            catch (DecompilerException) { continue; }
            var source = decode(target.UnsignedValue);
            if (source == null || decode(caller.UnderlyingPointer) is not { } callerBody || !CallerShadowUnused(callerBody, target.UnsignedValue)) continue;
            var matches = value.Methods.Where(method => !method.IsStatic && method.Parameters.Count == 0 && method.GenericParameters.Count == 0
                && !method.IsAbstract && method.Name is not (".ctor" or ".cctor") && (method.Attributes & MethodAttributes.PinvokeImpl) == 0
                && ReferenceEquals(method.ReturnType, app.SystemTypes.SystemInt32Type) && method.UnderlyingPointer != 0)
                .Where(method => decode(method.UnderlyingPointer) is { } body && X86FrameCloneProof.Match(source, body) != null
                    && NativeSharedCallRecovery.MethodInfoNotRead(method, inputs)).ToArray();
            if (matches is not [var resolved]) continue;
            // Native offset zero may denote the caller's exact leading value.
            // Emit that field address, retaining its managed identity.
            var operands = call.Operands.Take(argumentBase).ToList(); operands[0] = resolved;
            operands.Add(new AddressOf(field)); call.SetOperands(operands);
            call.NativeArgumentRegisters = null; call.NativeStackArgumentOffsets = null; call.NativeStackArgumentWidths = null;
            changed = true;
        }
        return changed;

        IOperand Origin(IOperand operand, int depth)
            => depth < 16 && operand is LocalVariable local && definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] } ? Origin(source, depth + 1) : operand;
    }

    private static Native.Instruction[]? Decode(PE pe, ulong address)
    {
        if (pe.GetRuntimeFunctionRange(address) is not { } range || range.Start != address || range.End - address is 0 or > 8192
            || !pe.IsExceptionHandlerFree(address) || !pe.TryReadReadOnlyExecutableBytes(address, (int)(range.End - address), out var bytes)) return null;
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<Native.Instruction>();
        while (decoder.IP < range.End)
        {
            var instruction = decoder.Decode();
            if (instruction.IsInvalid || decoder.IP > range.End || body.Count >= 512) return null;
            body.Add(instruction);
        }
        return body.ToArray();
    }

    private static bool CallerShadowUnused(PE pe, ulong caller, ulong target)
    {
        var body = Decode(pe, caller);
        return body != null && CallerShadowUnused(body, target);
    }

    internal static bool CallerShadowUnused(IReadOnlyList<Native.Instruction> body, ulong target)
    {
        if (body.Count == 0 || body[^1].Code != Native.Code.Retnq) return false;
        var accesses = new List<(long Offset, int Width)>(); var calls = new List<long>();
        var aliases = new Dictionary<Native.Register, long>(); long stack = 0;
        var factory = new Native.InstructionInfoFactory();
        for (var index = 0; index < body.Count; index++)
        {
            var instruction = body[index];
            if (instruction.IsInvalid || instruction.FlowControl is not (Native.FlowControl.Next or Native.FlowControl.Call or Native.FlowControl.Return)
                || instruction.FlowControl == Native.FlowControl.Return && index != body.Count - 1
                || X86FrameCloneProof.HasUnsupportedStackWrite(instruction, factory)
                || instruction.HasLockPrefix || instruction.HasRepPrefix || instruction.HasRepnePrefix || instruction.SegmentPrefix != Native.Register.None) return false;
            aliases[Native.Register.RSP] = stack;
            if (instruction.Op0Kind == Native.OpKind.Memory || instruction.Op1Kind == Native.OpKind.Memory)
            {
                if (aliases.TryGetValue(instruction.MemoryBase, out var start))
                {
                    if (instruction.MemoryIndex != Native.Register.None) return false;
                    var displacement = unchecked((long)instruction.MemoryDisplacement64);
                    var width = instruction.Mnemonic == Native.Mnemonic.Lea ? 1 : instruction.MemorySize.GetSize();
                    if (displacement is < -16384 or > 16384 || width <= 0) return false;
                    accesses.Add((start + displacement, width));
                }
            }
            if (instruction.FlowControl == Native.FlowControl.Call)
            {
                if (instruction.Op0Kind != Native.OpKind.NearBranch64 || stack > -32 || (stack & 15) != 8
                    || new[] { Native.Register.RCX, Native.Register.RDX, Native.Register.R8, Native.Register.R9 }.Any(aliases.ContainsKey)) return false;
                if (instruction.NearBranchTarget == target) calls.Add(stack);
            }
            long? assigned = null;
            if (instruction.Mnemonic == Native.Mnemonic.Mov && instruction.Op0Kind == Native.OpKind.Register && instruction.Op0Register.GetSize() == 8
                && instruction.Op1Kind == Native.OpKind.Register && aliases.TryGetValue(instruction.Op1Register, out var copied)) assigned = copied;
            if (instruction.Mnemonic == Native.Mnemonic.Lea && aliases.TryGetValue(instruction.MemoryBase, out var basis))
            {
                if (instruction.MemoryIndex != Native.Register.None) return false;
                assigned = basis + unchecked((long)instruction.MemoryDisplacement64);
            }
            if (X86FrameCloneProof.StackAliasEscapes(instruction, aliases, assigned)) return false;
            if (instruction.Mnemonic == Native.Mnemonic.Push && instruction.Op0Kind == Native.OpKind.Register && instruction.Op0Register != Native.Register.RSP) stack -= 8;
            else if (instruction.Mnemonic == Native.Mnemonic.Pop && instruction.Op0Kind == Native.OpKind.Register && instruction.Op0Register != Native.Register.RSP) stack += 8;
            else if (instruction.Op0Register == Native.Register.RSP && instruction.Mnemonic is Native.Mnemonic.Sub or Native.Mnemonic.Add)
            {
                var amount = unchecked((long)instruction.GetImmediate(1));
                if (amount < 0 || amount > 4096) return false;
                stack += instruction.Mnemonic == Native.Mnemonic.Add ? amount : -amount;
            }
            else if (instruction.Op0Register == Native.Register.RSP && assigned != null) stack = assigned.Value;
            else if (instruction.Op0Register == Native.Register.RSP) return false;
            foreach (var register in factory.GetInfo(instruction).GetUsedRegisters())
                if (register.Access is Native.OpAccess.Write or Native.OpAccess.CondWrite or Native.OpAccess.ReadWrite or Native.OpAccess.ReadCondWrite)
                    aliases.Remove(register.Register.GetFullRegister());
            if (assigned != null && instruction.Op0Kind == Native.OpKind.Register) aliases[instruction.Op0Register] = assigned.Value;
            if (stack is > 0 or < -16384) return false;
            if (instruction.FlowControl == Native.FlowControl.Call)
                foreach (var register in new[] { Native.Register.RAX, Native.Register.RCX, Native.Register.RDX, Native.Register.R8, Native.Register.R9, Native.Register.R10, Native.Register.R11 }) aliases.Remove(register);
        }
        return stack == 0 && calls.Count != 0 && accesses.All(access => calls.All(at => access.Offset + access.Width <= at || access.Offset >= at + 32));
    }
}
