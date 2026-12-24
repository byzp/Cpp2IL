using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Identifies exception helpers only from complete native dataflow. Identifying
/// an exception type does not authorize replacing its factory or constructor.
/// </summary>
public static class ThrowHelperRecovery
{
    private const int MaxStringLength = 64;
    private const int MaxMessageStringLength = 1024;
    internal sealed record DefaultConstruction(MethodAnalysisContext Constructor, bool Throws);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, DefaultConstruction?>> Constructions = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, X86ExceptionHelpers.StackReset?>> StackResets = new();

    internal static bool RecoverMessageFactory(MethodAnalysisContext method, Instruction call, ulong address)
    {
        if (X86ExceptionHelpers.GetFixedMessageFactory(method.AppContext, address) is { } fixedFactory)
        {
            if (!call.IsCall || call.HasNativeReturnBuffer || call.IsVirtualCall) return false;
            var sep = fixedFactory.FullTypeName.LastIndexOf('.');
            if (sep < 0) return false;
            var def = method.AppContext.LibCpp2IlContext.ReflectionCache.GetType(
                fixedFactory.FullTypeName[(sep + 1)..], fixedFactory.FullTypeName[..sep]);
            if (def == null || method.AppContext.ResolveContextForType(def) is not { } exType) return false;
            // Verify message field offset matches System.Exception._message / m_message.
            var hasMsgField = false;
            for (var cur = exType; cur != null; cur = cur.BaseType)
            {
                if (cur.Fields.Any(f => !f.IsStatic && f.Offset == fixedFactory.MessageFieldOffset
                    && f.FieldType.FullName == "System.String" && f.Name is "_message" or "m_message"))
                { hasMsgField = true; break; }
            }
            if (!hasMsgField) return false;
            if (FindStringConstructor(exType, X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage) is not { } msgCtor) return false;
            var dest = call.OpCode == OpCode.Call && call.Destination is LocalVariable res ? res
                : new LocalVariable("exception", new Register(null, "exception_" + call.Index), msgCtor.DeclaringType);
            dest.Type = msgCtor.DeclaringType;
            call.OpCode = OpCode.NewException;
            call.SetOperands(dest, msgCtor, new StringLiteral(fixedFactory.Message));
            call.NativeArgumentRegisters = null;
            call.NativeStackArgumentOffsets = null;
            return true;
        }
        if (X86ExceptionHelpers.GetMessageFactory(method.AppContext, address) is not { } factory) return false;
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (!call.IsCall || call.HasNativeReturnBuffer || call.IsVirtualCall || call.Operands.Count <= first
            || call.NativeArgumentRegisters is { } registers && (registers.Count == 0 || registers[0] != "rcx")) return false;
        if (ResolveDominatingImmediate(method, call, call.Operands[first]) is not { } argVa) return false;
        var separator = factory.FullTypeName.LastIndexOf('.');
        if (separator < 0) return false;
        var definition = method.AppContext.LibCpp2IlContext.ReflectionCache.GetType(
            factory.FullTypeName[(separator + 1)..], factory.FullTypeName[..separator]);
        if (definition == null || method.AppContext.ResolveContextForType(definition) is not { } type) return false;

        if (factory.Kind == X86ExceptionHelpers.MessageFactoryKind.ArgumentParamAndMessage)
        {
            if (call.Operands.Count <= first + 1
                || call.NativeArgumentRegisters is { } regs && (regs.Count < 2 || regs[1] != "rdx"))
                return false;
            var hasParamField = type.Fields.Any(f => !f.IsStatic && f.Offset == factory.ParamNameOffset
                && f.FieldType.FullName == "System.String" && f.Name is "m_paramName" or "_paramName");
            if (!hasParamField) return false;
            if (ResolveDominatingImmediate(method, call, call.Operands[first + 1]) is not { } msgVa) return false;
            var msgText = msgVa == 0 ? null : ReadReadOnlyCStringAtVirtualAddress(method.AppContext, msgVa, MaxMessageStringLength);
            if (msgVa != 0 && msgText == null) return false;
            if (argVa == 0)
            {
                if (msgText == null || msgText.Length == 0)
                {
                    if (FindDefaultConstructor(type) is not { } defCtor) return false;
                    RecoverDefaultConstruction(call, new DefaultConstruction(defCtor, false));
                    return true;
                }
                if (FindStringConstructor(type, X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage) is not { } oneArgCtor) return false;
                var d1 = call.OpCode == OpCode.Call && call.Destination is LocalVariable r1 ? r1
                    : new LocalVariable("exception", new Register(null, "exception_" + call.Index), oneArgCtor.DeclaringType);
                d1.Type = oneArgCtor.DeclaringType;
                call.OpCode = OpCode.NewException;
                call.SetOperands(d1, oneArgCtor, new StringLiteral(msgText));
                return true;
            }
            var paramText = ReadReadOnlyCStringAtVirtualAddress(method.AppContext, argVa, MaxMessageStringLength);
            if (paramText == null) return false;
            if (FindTwoStringConstructor(type) is not { } twoCtor) return false;
            var d2 = call.OpCode == OpCode.Call && call.Destination is LocalVariable r2 ? r2
                : new LocalVariable("exception", new Register(null, "exception_" + call.Index), twoCtor.DeclaringType);
            d2.Type = twoCtor.DeclaringType;
            call.OpCode = OpCode.NewException;
            // Native GetArgumentException(rcx=paramName, rdx=message) -> CLR ArgumentException(string message, string paramName).
            call.SetOperands(d2, twoCtor, new StringLiteral(msgText ?? ""), new StringLiteral(paramText));
            return true;
        }

        if (argVa == 0)
        {
            if (FindDefaultConstructor(type) is not { } defaultCtor) return false;
            RecoverDefaultConstruction(call, new DefaultConstruction(defaultCtor, false));
            return true;
        }

        var text = ReadReadOnlyCStringAtVirtualAddress(method.AppContext, argVa, MaxMessageStringLength);
        if (text == null) return false;
        if (factory.Kind == X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage && text.Length == 0)
        {
            if (FindDefaultConstructor(type) is not { } defaultCtor) return false;
            RecoverDefaultConstruction(call, new DefaultConstruction(defaultCtor, false));
            return true;
        }

        if (FindStringConstructor(type, factory.Kind) is not { } stringCtor) return false;
        var destination = call.OpCode == OpCode.Call && call.Destination is LocalVariable result ? result
            : new LocalVariable("exception", new Register(null, "exception_" + call.Index), stringCtor.DeclaringType);
        destination.Type = stringCtor.DeclaringType;
        call.OpCode = OpCode.NewException;
        call.SetOperands(destination, stringCtor, new StringLiteral(text));
        return true;
    }

    internal static void RecoverLateMessageFactories(MethodAnalysisContext method)
    {
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (!instruction.IsCall || instruction.Operands.Count == 0 || instruction.Operands[0] is not Immediate target
                    || method.AppContext.MethodsByAddress.ContainsKey(target.UnsignedValue)) continue;
                RecoverMessageFactory(method, instruction, target.UnsignedValue);
            }
        }
    }

    internal static void RecoverLateStackResetRaisers(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        foreach (var block in cfg.Blocks.ToList())
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var call = block.Instructions[i];
                if (!call.IsCall || call.Operands.Count == 0 || call.Operands[0] is not Immediate target
                    || method.AppContext.MethodsByAddress.ContainsKey(target.UnsignedValue)) continue;
                if (!RecoverStackResetRaiser(method, call, target.UnsignedValue)) continue;
                if (i + 1 < block.Instructions.Count)
                    block.Instructions.RemoveRange(i + 1, block.Instructions.Count - i - 1);
                foreach (var successor in block.Successors) successor.Predecessors.Remove(block);
                block.Successors.Clear();
                block.Successors.Add(cfg.ExitBlock);
                if (!cfg.ExitBlock.Predecessors.Contains(block)) cfg.ExitBlock.Predecessors.Add(block);
                block.CalculateBlockType();
                changed = true;
                break;
            }
        }
        if (changed)
        {
            cfg.RemoveUnreachableBlocks();
            method.DominatorInfo = new DominatorInfo(cfg);
        }
    }

    private static ulong? ResolveDominatingImmediate(MethodAnalysisContext method, Instruction call, IOperand operand)
    {
        if (operand is Immediate direct) return direct.UnsignedValue;
        if (operand is not LocalVariable local) return null;
        var cfg = method.ControlFlowGraph!;
        var definitions = cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.Single());
        var dominators = new DominatorInfo(cfg);
        var seen = new HashSet<LocalVariable>();
        var use = call;
        while (seen.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            var block = cfg.FindBlockByInstruction(definition); var useBlock = cfg.FindBlockByInstruction(use);
            if (block == null || useBlock == null || !dominators.Dominates(block, useBlock)
                || block == useBlock && block.Instructions.IndexOf(definition) >= block.Instructions.IndexOf(use)) return null;
            if (definition is { OpCode: OpCode.Move, Operands: [_, Immediate imm] }) return imm.UnsignedValue;
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) { local = source; use = definition; continue; }
            return null;
        }
        return null;
    }

    internal static bool RecoverStackResetRaiser(MethodAnalysisContext method, Instruction call, ulong address)
    {
        var reset = StackResets.GetValue(method.AppContext, _ => new()).GetOrAdd(address,
            target => X86ExceptionHelpers.GetStackResetRaiser(method.AppContext, target));
        if (reset == null || !MatchesStackResetLayout(method.AppContext.SystemTypes.SystemExceptionType, reset)
            || FindFreshException(method, call) is not { } type) return false;
        var argument = (LocalVariable)call.Operands[call.OpCode == OpCode.CallVoid ? 1 : 2];
        argument.Type = type;
        // A normal CLR throw clears these same local stack fields. This is
        // deliberately separate from pure forwarding: the native helper faults
        // on null before reaching Raise, so an arbitrary nullable value is unsafe.
        call.OpCode = OpCode.Throw;
        call.SetOperands(argument);
        return true;
    }

    internal static bool MatchesStackResetLayout(TypeAnalysisContext exceptionType, X86ExceptionHelpers.StackReset reset)
    {
        var trace = exceptionType.Fields.Where(f => f.DefaultName == "_stackTrace").ToArray();
        var text = exceptionType.Fields.Where(f => f.DefaultName == "_stackTraceString").ToArray();
        return trace is [{ IsStatic: false, FieldType.FullName: "System.Object" } a] && a.Offset == reset.TraceOffset
            && text is [{ IsStatic: false, FieldType.FullName: "System.String" } b] && b.Offset == reset.StringOffset;
    }

    internal static TypeAnalysisContext? FindFreshException(MethodAnalysisContext method, Instruction call)
    {
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (!call.IsCall || call.HasNativeReturnBuffer || call.IsVirtualCall || call.Operands.Count <= first
            || call.Operands[first] is not LocalVariable argument
            || call.NativeArgumentRegisters is { } registers && (registers.Count == 0 || registers[0] != "rcx")) return null;
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;
        var definitions = instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(group => group.Count() == 1).ToDictionary(group => group.Key, group => group.Single());
        var dominators = new DominatorInfo(cfg);
        var seen = new HashSet<LocalVariable>();
        var use = call;
        var local = argument;
        while (seen.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            var block = cfg.FindBlockByInstruction(definition); var useBlock = cfg.FindBlockByInstruction(use);
            if (block == null || useBlock == null || !dominators.Dominates(block, useBlock)
                || block == useBlock && block.Instructions.IndexOf(definition) >= block.Instructions.IndexOf(use)) return null;
            if (definition is { OpCode: OpCode.NewException, Operands: [_, MethodAnalysisContext { DeclaringType: { } type } constructor, ..] })
            {
                var validCtor = constructor.Name == ".ctor" && !constructor.IsStatic && constructor.IsVoid
                    && (definition.Operands.Count == 2 && constructor.Parameters.Count == 0
                        || definition.Operands is [_, _, StringLiteral] && constructor.Parameters is [{ ParameterType.FullName: "System.String" }]
                        || definition.Operands is [_, _, StringLiteral, StringLiteral] && constructor.Parameters is [{ ParameterType.FullName: "System.String" }, { ParameterType.FullName: "System.String" }]);
                if (!validCtor || !IsException(type) || !HasExclusiveExceptionUses(local, call, instructions, definitions)) return null;
                return type;
            }
            if (definition is { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext allocatedType] })
            {
                if (!IsException(allocatedType) || !HasExclusiveNewobjExceptionUses(local, allocatedType, call, instructions, definitions)) return null;
                return allocatedType;
            }
            if (definition is { OpCode: OpCode.Call, IsVirtualCall: false, HasNativeReturnBuffer: false,
                    Operands: [MethodAnalysisContext { ReturnType: { } returnType } callee, _, ..] }
                && callee.UnderlyingPointer != 0 && IsException(returnType)
                && X86ExceptionHelpers.ReturnsNonNullAllocation(method.AppContext, callee.UnderlyingPointer)
                && HasExclusiveExceptionUses(local, call, instructions, definitions))
            {
                return returnType;
            }
            if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) return null;
            local = source; use = definition;
        }
        return null;
    }

    private static bool HasExclusiveNewobjExceptionUses(LocalVariable root, TypeAnalysisContext allocatedType, Instruction raise,
        IEnumerable<Instruction> instructions, IDictionary<LocalVariable, Instruction> definitions)
    {
        var copies = new HashSet<LocalVariable> { root };
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var pair in definitions)
                if (pair.Value is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } && copies.Contains(source))
                    changed |= copies.Add(pair.Key);
        }
        foreach (var instruction in instructions)
        {
            if (ReferenceEquals(instruction, raise)) continue;
            if (!DeadCodeEliminator.UsedLocals(instruction).Any(copies.Contains)) continue;
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] }
                && copies.Contains(source) && copies.Contains(destination)) continue;
            if (instruction is { OpCode: OpCode.NullCheck, Operands: [LocalVariable checkedLocal, ..] } && copies.Contains(checkedLocal)) continue;
            if (instruction is { OpCode: OpCode.IntegerTestFlag, Operands: [_, LocalVariable left, LocalVariable right, Immediate { Value: 64 }, Immediate { Value: 0 }] }
                && copies.Contains(left) && copies.Contains(right)) continue;
            if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable cmpLocal, Immediate { Value: 0 }] }
                && copies.Contains(cmpLocal)) continue;
            if (instruction is { OpCode: OpCode.Call or OpCode.CallVoid, IsVirtualCall: false, HasNativeReturnBuffer: false,
                    Operands: [MethodAnalysisContext { Name: ".ctor", IsStatic: false, IsVoid: true, DeclaringType: { } ctorType }, ..] }
                && IsAssignableOrSame(allocatedType, ctorType))
            {
                var receiverIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                if (instruction.Operands.Count > receiverIndex && instruction.Operands[receiverIndex] is LocalVariable receiver && copies.Contains(receiver)
                    && instruction.Operands.Skip(receiverIndex + 1).All(op => !ReferencesAny(op, copies)))
                    continue;
            }
            return false;
        }
        return true;

        static bool IsAssignableOrSame(TypeAnalysisContext derived, TypeAnalysisContext target)
        {
            for (var current = derived; current != null; current = current.BaseType)
                if (ReferenceEquals(current, target) || current.FullName == target.FullName) return true;
            return false;
        }

        static bool ReferencesAny(IOperand operand, HashSet<LocalVariable> set) => operand switch
        {
            LocalVariable l => set.Contains(l),
            AddressOf a => ReferencesAny(a.Target, set),
            MemoryOperand m => (m.Base != null && set.Contains(m.Base)) || (m.Index != null && set.Contains(m.Index)),
            FieldReference f => set.Contains(f.Local),
            ArrayAccess a => ReferencesAny(a.Array, set) || ReferencesAny(a.Index, set),
            ArrayLength a => ReferencesAny(a.Array, set),
            _ => false,
        };
    }

    private static bool HasExclusiveExceptionUses(LocalVariable root, Instruction raise, IEnumerable<Instruction> instructions,
        IDictionary<LocalVariable, Instruction> definitions)
    {
        var copies = new HashSet<LocalVariable> { root };
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var pair in definitions)
                if (pair.Value is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } && copies.Contains(source))
                    changed |= copies.Add(pair.Key);
        }
        foreach (var instruction in instructions)
        {
            if (ReferenceEquals(instruction, raise)) continue; // the proven native helper consumes only RCX
            if (!DeadCodeEliminator.UsedLocals(instruction).Any(copies.Contains)) continue;
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] }
                || !copies.Contains(source) || !copies.Contains(destination)) return false;
        }
        return true;
    }

    internal static DefaultConstruction? GetDefaultConstruction(ApplicationAnalysisContext app, ulong address) =>
        Constructions.GetValue(app, _ => new()).GetOrAdd(address, target =>
        {
            var factory = X86ExceptionHelpers.GetDefaultFactoryType(app, target);
            var name = factory ?? X86ExceptionHelpers.GetThrownType(app, target);
            if (name == null) return null;
            var separator = name.LastIndexOf('.');
            var definition = app.LibCpp2IlContext.ReflectionCache.GetType(name[(separator + 1)..], name[..separator]);
            if (definition == null || app.ResolveContextForType(definition) is not { } type) return null;
            if (FindDefaultConstructor(type) is not { } constructor) return null;
            return new DefaultConstruction(constructor, factory == null);
        });

    internal static MethodAnalysisContext? FindDefaultConstructor(TypeAnalysisContext type)
    {
        // runtime_object_init_exception was passed a null exception-out
        // pointer, and invokes the parameterless instance constructor.
        var constructors = type.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic && m.IsVoid && m.Parameters.Count == 0).ToArray();
        if (constructors is not [{ Visibility: MethodAttributes.Public } constructor] || !IsException(type)
            || !HasNoInitializerObligation(type)) return null;
        return constructor;
    }

    internal static MethodAnalysisContext? FindStringConstructor(TypeAnalysisContext type, X86ExceptionHelpers.MessageFactoryKind kind)
    {
        var constructors = type.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic && m.IsVoid
            && m.Parameters is [{ ParameterType.FullName: "System.String" }]).ToArray();
        if (constructors is not [{ Visibility: MethodAttributes.Public } constructor] || !IsException(type)
            || !HasNoInitializerObligation(type)) return null;
        var paramName = constructor.Parameters[0].Name;
        return kind switch
        {
            X86ExceptionHelpers.MessageFactoryKind.ArgumentNullParamName =>
                type.FullName == "System.ArgumentNullException" && (string.IsNullOrEmpty(paramName) || paramName == "paramName")
                    ? constructor : null,
            X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage =>
                type.Namespace == "System"
                && type.FullName is not ("System.ArgumentNullException" or "System.ArgumentOutOfRangeException" or "System.ObjectDisposedException")
                && paramName == "message"
                    ? constructor : null,
            _ => null,
        };
    }

    internal static MethodAnalysisContext? FindTwoStringConstructor(TypeAnalysisContext type)
    {
        var constructors = type.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic && m.IsVoid
            && m.Parameters is [{ ParameterType.FullName: "System.String" }, { ParameterType.FullName: "System.String" }]).ToArray();
        if (constructors is not [{ Visibility: MethodAttributes.Public } constructor] || !IsException(type)
            || !HasNoInitializerObligation(type)) return null;
        if (type.FullName != "System.ArgumentException") return null;
        var p0 = constructor.Parameters[0].Name;
        var p1 = constructor.Parameters[1].Name;
        return (string.IsNullOrEmpty(p0) || p0 == "message") && (string.IsNullOrEmpty(p1) || p1 == "paramName")
            ? constructor : null;
    }

    private static bool HasNoInitializerObligation(TypeAnalysisContext type)
    {
        // newobj must not introduce an additional initialization obligation.
        // A base marked BeforeFieldInit has no constructor-call obligation;
        // its initialization is still governed by the original constructor's
        // static field accesses. An explicit base initializer needs more proof.
        for (var current = type; current != null; current = current.BaseType)
            if (current.Methods.Any(m => m.Name == ".cctor")
                && (ReferenceEquals(current, type) || (current.Attributes & TypeAttributes.BeforeFieldInit) == 0)) return false;
        return true;
    }

    internal static bool RecoverDefaultConstruction(MethodAnalysisContext method, Instruction call, ulong address)
    {
        if (GetDefaultConstruction(method.AppContext, address) is not { } construction) return false;
        RecoverDefaultConstruction(call, construction);
        return true;
    }

    internal static void RecoverDefaultConstruction(Instruction call, DefaultConstruction construction)
    {
        if (construction.Throws)
        {
            call.OpCode = OpCode.Throw;
            call.SetOperands(construction.Constructor);
        }
        else
        {
            // Keep construction even when the native result was unused: its
            // allocation, constructor, and constructor exceptions still occur.
            var destination = call.OpCode == OpCode.Call && call.Destination is LocalVariable result ? result
                : new LocalVariable("exception", new Register(null, "exception_" + call.Index), construction.Constructor.DeclaringType);
            destination.Type = construction.Constructor.DeclaringType;
            call.OpCode = OpCode.NewException;
            call.SetOperands(destination, construction.Constructor);
        }
    }

    private static bool IsException(TypeAnalysisContext type)
    {
        for (var current = type; current != null; current = current.BaseType)
            if (ReferenceEquals(current, type.AppContext.SystemTypes.SystemExceptionType)) return true;
        return false;
    }

    public static TypeAnalysisContext? GetThrownException(ApplicationAnalysisContext appContext, ulong address)
    {
        if (!appContext.ThrowHelperNamesByAddress.TryGetValue(address, out var name))
        {
            name = X86ExceptionHelpers.GetThrownType(appContext, address);
            appContext.ThrowHelperNamesByAddress.TryAdd(address, name);
        }
        if (name == null) return null;
        var separator = name.LastIndexOf('.');
        if (separator < 0) return null;
        var type = appContext.LibCpp2IlContext.ReflectionCache.GetType(name[(separator + 1)..], name[..separator]);

        return type == null ? null : appContext.ResolveContextForType(type);
    }

    // A pure forwarder must pass the original exception unchanged and do no
    // extra work. Merely reaching a native throw on one path is insufficient.
    public static bool IsExceptionRaiser(ApplicationAnalysisContext appContext, ulong address)
    {
        if (address == 0)
            return false;

        if (appContext.ExceptionRaisersByAddress.TryGetValue(address, out var cached))
            return cached;

        var result = X86ExceptionHelpers.IsPureRaiser(appContext, address);

        appContext.ExceptionRaisersByAddress[address] = result;
        return result;
    }

    internal static string? ReadReadOnlyCStringAtVirtualAddress(ApplicationAnalysisContext appContext, ulong address, int maxLength = MaxMessageStringLength)
    {
        if (appContext.Binary is not LibCpp2IL.PE.PE pe) return null;
        if (!appContext.Binary.TryMapVirtualAddressToRaw(address, out var offset) || offset <= 0) return null;
        var content = appContext.Binary.GetRawBinaryContent();
        var end = offset;
        while (end < content.Length && end - offset < maxLength && content[(int)end] != 0)
        {
            var c = content[(int)end];
            if ((c < 32 || c >= 127) && c is not ((byte)'\t' or (byte)'\r' or (byte)'\n')) return null;
            end++;
        }
        if (end >= content.Length || content[(int)end] != 0) return null;
        var length = (int)(end - offset);
        if (!pe.TryReadReadOnlyBytes(address, length + 1, out _)) return null;
        if (length == 0) return string.Empty;
        var characters = new char[length];
        for (var i = 0; i < length; i++) characters[i] = (char)content[(int)offset + i];
        return new string(characters);
    }

    //TODO didn't we have a helper for this somewhere? Can't find it. Maybe got deleted. Maybe it's just too late
    internal static string? ReadCStringAtVirtualAddress(ApplicationAnalysisContext appContext, ulong address, int maxLength = MaxStringLength)
    {
        long offset;

        try
        {
            offset = appContext.Binary.MapVirtualAddressToRaw(address, false);
        }
        catch
        {
            return null;
        }

        if (offset <= 0)
            return null;

        var content = appContext.Binary.GetRawBinaryContent();
        var end = offset;

        while (end < content.Length && end - offset < maxLength && content[(int)end] != 0)
        {
            var c = content[(int)end];

            if (c < 32 || c >= 127)
                return null;

            end++;
        }

        if (end == offset || end >= content.Length || content[(int)end] != 0)
            return null;

        var characters = new char[end - offset];

        for (var i = 0; i < characters.Length; i++)
            characters[i] = (char)content[(int)offset + i];

        return new string(characters);
    }
}
