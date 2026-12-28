using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Analysis;

// Keep a managed interior reference to UTF-16 storage. A pointer-sized integer
// would stop rooting the original string and become stale after a compacting GC.
internal static class NativeStringDataRecovery
{
    private const string Key = "NativeStringDataMethod";
    private const string OffsetKey = "NativeStringDataOffset";
    private sealed record Layout(int NullOffset);

    internal static void Prepare(ApplicationAnalysisContext app)
    {
        var text = app.SystemTypes.SystemStringType;
        var first = text.Fields.SingleOrDefault(field => field.Name == "_firstChar" && !field.IsStatic);
        var length = text.Fields.SingleOrDefault(field => field.Name == "_stringLength" && !field.IsStatic);
        var expected = 2 * app.Binary.PointerSizeBytes;
        if (first?.FieldType != app.SystemTypes.SystemCharType || first.Offset != expected + 4
            || length?.FieldType != app.SystemTypes.SystemInt32Type || length.Offset != expected
            || first.BackingData?.Field.RawFieldType is not { NumMods: 0, Byref: 0 }
            || OffsetMethod(app) == null) return;
        foreach (var assembly in app.Assemblies)
        {
            // Mono support libraries are retained as recovered binaries, unlike
            // core CLR primitives. Their native bodies need this helper too.
            if (CsRecoveryOutputFormat.IsFrameworkAssembly(assembly.Name) && !assembly.Name.StartsWith("Mono.", StringComparison.Ordinal)
                || assembly.GetExtraData<MethodAnalysisContext>(Key) != null) continue;
            var name = "Cpp2ILStringData";
            while (assembly.GetTypeByFullName("Cpp2ILInjected." + name) != null) name += "_";
            var type = assembly.InjectType("Cpp2ILInjected", name, app.SystemTypes.SystemObjectType,
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
            var method = type.InjectMethodContext("GetData", new ByRefTypeAnalysisContext(app.SystemTypes.SystemCharType),
                MethodAttributes.Public | MethodAttributes.Static, text);
            method.PutExtraData(OffsetKey, new Layout(first.Offset));
            assembly.PutExtraData(Key, method);
        }
    }

    private static MethodAnalysisContext? OffsetMethod(ApplicationAnalysisContext app) => app.AssembliesByName["mscorlib"]
        .GetTypeByFullName("System.Runtime.CompilerServices.RuntimeHelpers")?.Methods.SingleOrDefault(method =>
            method.Name == "get_OffsetToStringData" && method.IsStatic && method.Visibility == MethodAttributes.Public
            && method.Parameters.Count == 0 && method.ReturnType == app.SystemTypes.SystemInt32Type);

    internal static bool TryFill(MethodAnalysisContext context, MethodDefinition method)
    {
        if (context.GetExtraData<Layout>(OffsetKey) is not { NullOffset: var nullOffset }) return false;
        var module = method.DeclaringModule!;
        var body = new CilMethodBody { ComputeMaxStackOnBuild = true };
        method.CilMethodBody = body;
        var pinned = new CilLocalVariable(module.CorLibTypeFactory.String.MakePinnedType()); body.LocalVariables.Add(pinned);
        var pointer = new CilLocalVariable(module.CorLibTypeFactory.Char.MakePointerType()); body.LocalVariables.Add(pointer);
        var il = body.Instructions;
        var nonNull = new CilInstruction(CilOpCodes.Stloc, pinned);
        var done = new CilInstruction(CilOpCodes.Ldloc, pointer);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Brtrue, nonNull.CreateLabel());
        il.Add(CilOpCodes.Pop);
        // Native LEA does not dereference null. Retain its invalid but nonzero
        // address; a later character load faults at that later instruction.
        il.Add(CilOpCodes.Ldc_I4, nullOffset); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Ret);
        il.Add(nonNull); il.Add(CilOpCodes.Ldloc, pinned); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Stloc, pointer);
        il.Add(CilOpCodes.Ldloc, pointer);
        il.Add(CilOpCodes.Brfalse, done.CreateLabel());
        il.Add(CilOpCodes.Ldloc, pointer);
        il.Add(CilOpCodes.Call, module.CorLibTypeFactory.CorLibScope
            .CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
            .CreateMemberReference("get_OffsetToStringData", MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32)));
        il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, pointer); il.Add(done); il.Add(CilOpCodes.Ret);
        return true;
    }

    internal static void Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } graph || method.CustomAttributeAssembly.GetExtraData<MethodAnalysisContext>(Key) is not { } helper) return;
        var text = method.AppContext.SystemTypes.SystemStringType;
        var first = text.Fields.Single(field => field.Name == "_firstChar" && !field.IsStatic);
        if (!graph.Instructions.Any(instruction => instruction.Operands.Any(operand => operand is FieldReference field && Valid(field)
            || operand is AddressOf { Target: FieldReference addressed } && Valid(addressed)))) return;
        if (helper.GetExtraData<MethodDefinition>("AsmResolverMethod") is { } definition
            && (definition.CilMethodBody == null || definition.CilMethodBody.Instructions.Count == 0)) TryFill(helper, definition);
        var redirects = new Dictionary<ISIL.Instruction, ISIL.Instruction>();
        var ordinal = 0;
        foreach (var block in graph.Blocks)
        {
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, AddressOf { Target: FieldReference address }] }
                    && Valid(address) && destination.Type is ByRefTypeAnalysisContext reference && reference.ElementType == first.FieldType)
                {
                    instruction.OpCode = OpCode.Call; instruction.SetOperands(helper, destination, address.Local);
                    continue;
                }
                var prefix = new List<ISIL.Instruction>();
                for (var operand = 0; operand < instruction.Operands.Count; operand++)
                {
                    var addressOperand = instruction.Operands[operand] is AddressOf { Target: FieldReference };
                    var field = instruction.Operands[operand] as FieldReference
                        ?? (instruction.Operands[operand] as AddressOf)?.Target as FieldReference;
                    if (field == null || !Valid(field)) continue;
                    var value = new LocalVariable("stringData" + ++ordinal, new Register(null, "string_data_" + ordinal), helper.ReturnType);
                    method.Locals.Add(value);
                    prefix.Add(new ISIL.Instruction(instruction.Index, OpCode.Call, helper, value, field.Local));
                    instruction.SetOperand(operand, addressOperand ? value : new MemoryOperand(value) { WidthBits = 16 });
                }
                if (prefix.Count == 0) continue;
                redirects[instruction] = prefix[0];
                block.Instructions.InsertRange(index, prefix); index += prefix.Count;
            }
        }
        // Instruction targets must execute the newly inserted address acquisition
        // too; block targets already point at the first emitted instruction.
        foreach (var instruction in graph.Instructions)
            if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump && instruction.Operands[0] is ISIL.Instruction original
                && redirects.TryGetValue(original, out var replacement)) instruction.SetOperand(0, replacement);

        bool Valid(FieldReference field) => ReferenceEquals(field.Field, first) && field.Offset == first.Offset && field.Local.Type == text;
    }
}
