using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class AmbiguousValueReceiverTests
{
    [TestCase(false)]
    [TestCase(true)]
    public unsafe void AddressedValueSelectsItsExactOwnerAndPreservesNativeMutation(bool observesMetadata)
    {
        var program = Convert.FromHexString(observesMetadata ? "8B02C3" : "8B0183C0018901C3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var assembly = new AssemblyDefinition("ValueCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ValueCalls.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var source = app.AssembliesByName["Assembly-CSharp"];
        var declarations = new List<(InjectedTypeAnalysisContext Type, NativeMethod Method)>();
        foreach (var name in new[] { "Left", "Right" })
        {
            var type = source.InjectType("Tests", name, app.SystemTypes.SystemValueTypeType,
                TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            var field = type.InjectFieldContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public); field.Offset = 0;
            var model = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            module.TopLevelTypes.Add(model); type.PutExtraData("AsmResolverType", model);
            var storage = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); model.Fields.Add(storage);
            field.PutExtraData("AsmResolverField", storage);
            var target = new NativeMethod(type, (ulong)cpu.CodeAddress, app.SystemTypes.SystemInt32Type);
            var method = new MethodDefinition("Change", A.MethodAttributes.Public, MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32));
            model.Methods.Add(method); target.PutExtraData("AsmResolverMethod", method);
            method.CilMethodBody = new CilMethodBody(); var il = method.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldfld, storage); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, storage);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, storage); il.Add(CilOpCodes.Ret);
            declarations.Add((type, target));
        }
        var left = declarations[0];
        var receiverType = new ByRefTypeAnalysisContext(left.Type);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [receiverType]);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), receiverType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(1, OpCode.Call, new Immediate((long)cpu.CodeAddress), result, receiver, new Immediate(0));
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(2, OpCode.Return, result)]);
        app.MethodsByAddress[(ulong)cpu.CodeAddress] = declarations.Select(declaration => (MethodAnalysisContext)declaration.Method).ToList();
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(program)); decoder.IP = (ulong)cpu.CodeAddress;
        var instructions = new Dictionary<ulong, Native.Instruction>();
        while (decoder.IP < (ulong)cpu.CodeAddress + (ulong)program.Length) { var instruction = decoder.Decode(); instructions.Add(instruction.IP, instruction); }
        var inputs = new X86RegisterInputs(address => instructions.TryGetValue(address, out var instruction) ? instruction : null);
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, inputs), Is.EqualTo(!observesMetadata));
        if (observesMetadata) { Assert.That(call.Operands[0], Is.TypeOf<Immediate>()); return; }
        Assert.That(call.Operands[0], Is.SameAs(left.Method));
        CallArgumentTrimmer.Run(caller);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(calls);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [receiverType.ToTypeSignature()])); calls.Methods.Add(run);
        IlGenerator.GenerateIl(caller, run);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var original = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(original);
        var native = Marshal.GetDelegateForFunctionPointer<NativeChange>(cpu.Address);
        foreach (var image in new[] { original, rebuilt })
        {
            var loaded = System.Reflection.Assembly.Load(image); var type = loaded.GetType("Tests.Left")!;
            foreach (var value in new[] { int.MinValue, -1, 0, 91, int.MaxValue })
            {
                var instance = Activator.CreateInstance(type)!; type.GetField("Value")!.SetValue(instance, value);
                object[] arguments = [instance]; var bits = value;
                Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, arguments), Is.EqualTo(native(ref bits, IntPtr.Zero)));
                Assert.That(type.GetField("Value")!.GetValue(arguments[0]), Is.EqualTo(bits));
            }
        }
    }

    private sealed class NativeMethod(TypeAnalysisContext owner, ulong address, TypeAnalysisContext returned)
        : InjectedMethodAnalysisContext(owner, "Change", returned, MethodAttributes.Public, [])
    { public override ulong UnderlyingPointer => address; }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeChange(ref int value, IntPtr metadata);
}
