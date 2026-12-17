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
    internal sealed record DefaultConstruction(MethodAnalysisContext Constructor, bool Throws);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, DefaultConstruction?>> Constructions = new();
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, X86ExceptionHelpers.StackReset?>> StackResets = new();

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
            if (definition is { OpCode: OpCode.NewException, Operands: [_, MethodAnalysisContext { DeclaringType: { } type } constructor] })
            {
                if (constructor.Name != ".ctor" || constructor.IsStatic || !constructor.IsVoid || constructor.Parameters.Count != 0
                    || !IsException(type) || !HasExclusiveExceptionUses(local, call, instructions, definitions)) return null;
                return type;
            }
            if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) return null;
            local = source; use = definition;
        }
        return null;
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
        if (constructors is not [{ Visibility: MethodAttributes.Public } constructor] || !IsException(type)) return null;
        // newobj must not introduce an additional initialization obligation.
        // A base marked BeforeFieldInit has no constructor-call obligation;
        // its initialization is still governed by the original constructor's
        // static field accesses. An explicit base initializer needs more proof.
        for (var current = type; current != null; current = current.BaseType)
            if (current.Methods.Any(m => m.Name == ".cctor")
                && (ReferenceEquals(current, type) || (current.Attributes & TypeAttributes.BeforeFieldInit) == 0)) return null;
        return constructor;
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
