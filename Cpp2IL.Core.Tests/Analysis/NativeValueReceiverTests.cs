using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeValueReceiverTests
{
    private static IEnumerable<TestCaseData> Receivers()
    {
        foreach (var storage in new[] { "parameter", "reference", "this", "local", "field", "array" })
        foreach (var virtualCall in new[] { false, true })
        foreach (var virtualMethod in new[] { false, true })
            yield return new TestCaseData(storage, virtualCall, virtualMethod);
    }

    [TestCaseSource(nameof(Receivers))]
    public void RepeatedInstanceCallsMutateTheSameReceiverInNativeIlAndUnchangedCSharp(string storage, bool virtualCall, bool virtualMethod)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["Assembly-CSharp"].InjectType("Tests", "Value", app.SystemTypes.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var low = value.InjectFieldContext("Low", app.SystemTypes.SystemUInt64Type, FieldAttributes.Public); low.Offset = 0;
        var high = value.InjectFieldContext("High", app.SystemTypes.SystemUInt64Type, FieldAttributes.Public); high.Offset = 8;
        var holder = value.DeclaringAssembly.InjectType("Tests", "Holder", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var stored = holder.InjectFieldContext("Stored", value, FieldAttributes.Public); stored.Offset = 16;
        var assembly = new AssemblyDefinition("ValueReceivers" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ValueReceivers.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
        foreach (var field in new[] { low, high })
        {
            var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.UInt64);
            model.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var holderModel = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(holderModel); holder.PutExtraData("AsmResolverType", holderModel);
        var storedDefinition = new FieldDefinition("Stored", A.FieldAttributes.Public, model.ToTypeSignature());
        holderModel.Fields.Add(storedDefinition); stored.PutExtraData("AsmResolverField", storedDefinition);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(calls);
        var attributes = MethodAttributes.Public | (virtualMethod ? MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot : 0);
        var target = new InjectedMethodAnalysisContext(value, "Mutate", app.SystemTypes.SystemUInt64Type, attributes, [app.SystemTypes.SystemUInt64Type]);
        var mutate = new MethodDefinition("Mutate", (A.MethodAttributes)attributes, MethodSignature.CreateInstance(module.CorLibTypeFactory.UInt64, [module.CorLibTypeFactory.UInt64]));
        model.Methods.Add(mutate); target.PutExtraData("AsmResolverMethod", mutate);
        mutate.CilMethodBody = new CilMethodBody(); var il = mutate.CilMethodBody.Instructions;
        var lowDefinition = model.Fields.Single(f => f.Name == "Low");
        var highDefinition = model.Fields.Single(f => f.Name == "High");
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, lowDefinition);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Xor); il.Add(CilOpCodes.Stfld, lowDefinition);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, lowDefinition);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, highDefinition); il.Add(CilOpCodes.Xor); il.Add(CilOpCodes.Ret);
        var isThis = storage == "this";
        TypeAnalysisContext inputType = storage switch { "reference" => new ByRefTypeAnalysisContext(value), "field" => holder, "array" => new SzArrayTypeAnalysisContext(value), _ => value };
        var parameters = isThis ? new[] { app.SystemTypes.SystemUInt64Type } : new[] { inputType, app.SystemTypes.SystemUInt64Type };
        var context = new InjectedMethodAnalysisContext(isThis ? value : app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | (isThis ? 0 : MethodAttributes.Static), parameters);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | (isThis ? 0 : A.MethodAttributes.Static),
            isThis ? MethodSignature.CreateInstance(module.CorLibTypeFactory.UInt64, [module.CorLibTypeFactory.UInt64])
                : MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [inputType.ToTypeSignature(), module.CorLibTypeFactory.UInt64]));
        (isThis ? model : calls).Methods.Add(run);
        var input = new LocalVariable("nativeReceiver", new Register(null, "rcx"), isThis ? value : inputType) { IsThis = isThis, ParameterIndex = isThis ? null : 0 };
        var mask = new LocalVariable("nativeMask", new Register(null, "rdx"), app.SystemTypes.SystemUInt64Type) { ParameterIndex = isThis ? 0 : 1 };
        var inverted = new LocalVariable("inverted", new Register(null, "inverse"), app.SystemTypes.SystemUInt64Type);
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemUInt64Type);
        var body = new List<Instruction>();
        IOperand receiver = input;
        if (storage == "local")
        {
            var local = new LocalVariable("saved", new Register(null, "saved") { IsStorage = true }, value);
            body.Add(new Instruction(0, OpCode.Move, local, input)); receiver = local;
        }
        if (storage == "field") receiver = new FieldReference(stored, input, stored.Offset);
        if (storage == "array") receiver = new ArrayAccess(input, new Immediate(0));
        body.Add(new Instruction(1, OpCode.Call, target, result, receiver, mask) { IsVirtualCall = virtualCall });
        body.Add(new Instruction(2, OpCode.BitwiseNot, inverted, mask));
        body.Add(new Instruction(3, OpCode.Call, target, result, receiver, inverted) { IsVirtualCall = virtualCall });
        body.Add(new Instruction(4, OpCode.Return, result));
        context.ControlFlowGraph = new ISILControlFlowGraph(body);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(run.CilMethodBody!.Instructions.Count(i => i.OpCode == CilOpCodes.Call && i.Operand == mutate), Is.EqualTo(2));
        var original = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var recompiled = NativeScalarStackStorageTests.Recompile(original);
        var nativeCaller = new List<byte>();
        Emit(storage == "local" ? "53564883ec484889d6488b014889442420488b41084889442428488d5c24204889d9"
            : "53564883ec284889d6" + (storage == "field" ? "488d59104889d9" : storage == "array" ? "488d59204889d9" : "4889cb"));
        Call(); Emit("4889d94889f248f7d2"); Call(); Emit(storage == "local" ? "4883c4485e5bc3" : "4883c4285e5bc3");
        var wrapper = new List<byte>();
        if (storage == "parameter") wrapper.AddRange(Convert.FromHexString("4883ec38488b014889442420488b41084889442428488d4c2420"));
        else wrapper.AddRange(Convert.FromHexString("4883ec28"));
        wrapper.Add(0xe8); wrapper.AddRange(BitConverter.GetBytes(0x40 - wrapper.Count - 4));
        wrapper.AddRange(Convert.FromHexString(storage == "parameter" ? "4883c438c3" : "4883c428c3"));
        var helper = Convert.FromHexString("488b014831d048890148334108c3");
        var program = new byte[0x100 + helper.Length]; wrapper.ToArray().CopyTo(program, 0); nativeCaller.ToArray().CopyTo(program, 0x40);
        helper.CopyTo(program, 0x100);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address); var memory = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var image in new[] { original, recompiled })
            {
                var loaded = Assembly.Load(image); var emittedValue = loaded.GetType("Tests.Value")!;
                var invoke = loaded.GetType(isThis ? "Tests.Value" : "Tests.Calls")!.GetMethod("Run")!;
                ulong[] patterns = [0, 1, ulong.MaxValue, 0x8000000000000000, 0x7fc123457f812345, 0x123456789abcdef];
                foreach (var first in patterns) foreach (var second in patterns) foreach (var bits in patterns)
                {
                    var offset = storage == "field" ? 16 : storage == "array" ? 32 : 0;
                    Marshal.WriteInt64(memory, offset, unchecked((long)first)); Marshal.WriteInt64(memory, offset + 8, unchecked((long)second));
                    var instance = Activator.CreateInstance(emittedValue)!;
                    emittedValue.GetField("Low")!.SetValue(instance, first); emittedValue.GetField("High")!.SetValue(instance, second);
                    object argument = instance;
                    if (storage == "field") { argument = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loaded.GetType("Tests.Holder")!); argument.GetType().GetField("Stored")!.SetValue(argument, instance); }
                    if (storage == "array") { var array = Array.CreateInstance(emittedValue, 1); array.SetValue(instance, 0); argument = array; }
                    object[] arguments = isThis ? [bits] : [argument, bits];
                    var expected = first ^ ulong.MaxValue ^ second;
                    Assert.That(native(memory, bits, 0), Is.EqualTo(expected));
                    Assert.That(invoke.Invoke(isThis ? instance : null, arguments), Is.EqualTo(expected),
                        $"{storage}/{virtualCall} {(ReferenceEquals(image, original) ? "IL" : "CSharp")} {first:X16}/{second:X16}/{bits:X16}");
                    var observed = storage switch { "reference" => arguments[0], "field" => argument.GetType().GetField("Stored")!.GetValue(argument)!, "array" => ((Array)argument).GetValue(0)!, _ => instance };
                    var mutated = storage is "reference" or "this" or "field" or "array";
                    Assert.That(emittedValue.GetField("Low")!.GetValue(observed), Is.EqualTo(mutated ? first ^ ulong.MaxValue : first));
                    Assert.That(emittedValue.GetField("High")!.GetValue(observed), Is.EqualTo(second));
                    Assert.That(unchecked((ulong)Marshal.ReadInt64(memory, offset)), Is.EqualTo(mutated ? first ^ ulong.MaxValue : first));
                    Assert.That(unchecked((ulong)Marshal.ReadInt64(memory, offset + 8)), Is.EqualTo(second));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
        void Emit(string bytes) => nativeCaller.AddRange(Convert.FromHexString(bytes));
        void Call() { nativeCaller.Add(0xe8); nativeCaller.AddRange(BitConverter.GetBytes(0xc0 - nativeCaller.Count - 4)); }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeRun(IntPtr receiver, ulong mask, ulong unused);
}
