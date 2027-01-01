using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.Metadata;
using LibCpp2IL.PE;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeIndirectReturnBufferInitializationTests
{
    [TestCase("complete", true)]
    [TestCase("partial prefix", true)]
    [TestCase("partial tail", false)]
    [TestCase("missing body", false)]
    [TestCase("conflicting body", false)]
    [TestCase("conflicting adjustor", false)]
    [TestCase("value specialization", true)]
    [TestCase("foreign parameter", false)]
    [TestCase("ordinary caller", false)]
    public void OpenCallerRequiresTheExactSharedNativeInitializationContract(string reason, bool accepted)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.Dictionary`2")!
            .Methods.Single(method => method.Name == "GetEnumerator" && method.Parameters.Count == 0);
        var registration = Install(app, definition, reason.StartsWith("partial", StringComparison.Ordinal));
        if (reason == "missing body") registration.GenericVariantPtr = 0;
        if (reason is "conflicting body" or "conflicting adjustor")
        {
            var duplicate = Install(app, definition, false);
            duplicate.GenericVariantPtr = registration.GenericVariantPtr + (reason == "conflicting body" ? 1UL : 0UL);
            duplicate.AdjustorThunkPtr = reason == "conflicting adjustor" ? 1UL : 0UL;
            app.Binary.ConcreteGenericMethods[definition.Definition!] = [registration, duplicate];
        }
        if (reason == "value specialization")
        {
            var valueEntry = Install(app, definition, true, valueSpecialization: true);
            app.Binary.ConcreteGenericMethods[definition.Definition!] = [registration, valueEntry];
        }
        var open = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Read", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        var key = new GenericParameterTypeAnalysisContext("TKey", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, open);
        var value = new GenericParameterTypeAnalysisContext("TValue", 1, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, open);
        open.GenericParameters.AddRange([key, value]);
        var calleeKey = key;
        if (reason == "foreign parameter")
        {
            var foreign = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Foreign", app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.Static, []);
            calleeKey = new GenericParameterTypeAnalysisContext("TKey", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, foreign);
        }
        var target = new ConcreteGenericMethodAnalysisContext(definition, [calleeKey, value], []);
        var type = new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"]
            .GetTypeByFullName("System.Collections.Generic.Dictionary`2+Enumerator")!, [key, value]);
        var storage = new Register(null, "native_stack_buffer_30") { IsStorage = true };
        var call = new Instruction(0, OpCode.IndirectCall, new Register(null, "r9"), new Register(null, "rax"),
            new AddressOf(storage), new Register(null, "rdx"));
        MethodAnalysisContext caller = reason == "ordinary caller" ? open : new OpenGenericSharedMethodAnalysisContext(open, 1);
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Move, new Register(null, "rax"),
            new MemoryOperand(storage, addend: reason == "partial tail" ? 32 : 0) { WidthBits = 64 }), new Instruction(2, OpCode.Return)]);
        var targets = new System.Collections.Generic.Dictionary<Instruction, MethodAnalysisContext> { [call] = target };
        var types = new System.Collections.Generic.Dictionary<string, TypeAnalysisContext> { [storage.Name] = type };
        if (accepted) Assert.DoesNotThrow(() => NativeReturnBufferInitialization.Verify(caller, types, targets));
        else Assert.Throws<DecompilerException>(() => NativeReturnBufferInitialization.Verify(caller, types, targets));
        Assert.That(call.HasNativeReturnBuffer, Is.False);
    }

    private static Cpp2IlMethodRef Install(ApplicationAnalysisContext app, MethodAnalysisContext definition, bool partial, bool valueSpecialization = false)
    {
        var seed = app.ConcreteGenericMethodsByRef.Values.First(candidate => candidate.TypeGenericParameters.Count == 2
            && candidate.MethodGenericParameters.Count == 0 && candidate.TypeGenericParameters.All(type => ReferenceEquals(type, app.SystemTypes.SystemObjectType)));
        var index = app.Metadata.genericMethodTables.First(table => ReferenceEquals(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), seed.MethodRef)).GenericMethodIndex;
        var spec = (Il2CppMethodSpec)typeof(object).GetMethod("MemberwiseClone", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(app.Metadata.GetMethodSpec(index), null)!;
        spec.methodDefinitionIndex = definition.Definition!.MethodIndex;
        var pe = (PE)app.Binary;
        var bytes = Convert.FromHexString("4833c048890148894108" + (partial ? "" : "488941104889411848894120") + "4889c8c3");
        var used = app.Binary.ConcreteGenericMethods.Values.SelectMany(value => value).Select(value => value.GenericVariantPtr).ToHashSet();
        var address = app.MethodsByAddress.Keys.First(address => address != 0 && !used.Contains(address)
            && pe.GetRuntimeFunctionRange(address) is { } range && range.Start == address && range.End - address >= (ulong)bytes.Length
            && pe.IsExceptionHandlerFree(address) && pe.TryReadReadOnlyUnrelocatedBytes(address, bytes.Length + 32, out _));
        var raw = (byte[])typeof(PE).GetField("raw", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(pe)!;
        bytes.CopyTo(raw, checked((int)pe.MapVirtualAddressToRaw(address)));
        if (valueSpecialization)
        {
            var typePointers = (System.Collections.Generic.Dictionary<ulong, Il2CppType>)typeof(Il2CppBinary)
                .GetField("_typesByAddress", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(pe)!;
            var integerPointer = typePointers.First(pair => pair.Value.Type == Il2CppTypeEnum.IL2CPP_TYPE_I4).Key;
            var instancesField = typeof(Il2CppBinary).GetField("_genericInsts", BindingFlags.Instance | BindingFlags.NonPublic)!;
            var instances = (Il2CppGenericInst[])instancesField.GetValue(pe)!;
            var instance = (Il2CppGenericInst)typeof(object).GetMethod("MemberwiseClone", BindingFlags.Instance | BindingFlags.NonPublic)!
                .Invoke(app.Binary.GetGenericInst(spec.classIndexIndex), null)!;
            instance.pointerCount = 2; instance.pointerStart = address + (ulong)((bytes.Length + 7) & ~7);
            var dataOffset = checked((int)pe.MapVirtualAddressToRaw(instance.pointerStart));
            BitConverter.GetBytes(integerPointer).CopyTo(raw, dataOffset);
            BitConverter.GetBytes(integerPointer).CopyTo(raw, dataOffset + 8);
            spec.classIndexIndex = Il2CppVariableWidthIndex<Il2CppGenericInst>.MakeTemporaryForFixedWidthUsage(instances.Length);
            instancesField.SetValue(pe, instances.Append(instance).ToArray());
        }
        var registration = new Cpp2IlMethodRef(spec) { GenericVariantPtr = address };
        app.Binary.ConcreteGenericMethods[definition.Definition] = [registration];
        var context = new ConcreteGenericMethodAnalysisContext(registration, app) { RawBytes = new BinarySlice(bytes) };
        // Retain the already recovered straight-line body for the partial
        // output summary, including exactly which native words it writes.
        var buffer = new LocalVariable("returnBuffer", new Register(null, "rcx", -1), new ByRefTypeAnalysisContext(context.ReturnType));
        var body = new System.Collections.Generic.List<Instruction>();
        for (var offset = 0; offset < (partial ? 16 : 40); offset += 8)
            body.Add(new Instruction(body.Count, OpCode.Move, new MemoryOperand(buffer, addend: offset) { WidthBits = 64 }, new Immediate(0)));
        body.Add(new Instruction(body.Count, OpCode.Return, buffer));
        context.ControlFlowGraph = new ISILControlFlowGraph(body); context.ParameterLocals = [buffer]; context.Locals = [buffer];
        app.ConcreteGenericMethodsByRef.Add(registration, context);
        return registration;
    }
}
