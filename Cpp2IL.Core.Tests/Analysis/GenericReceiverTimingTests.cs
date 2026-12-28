using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using LibCpp2IL.BinaryStructures;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericReceiverTimingTests
{
    [TestCase("class")]
    [TestCase("reference")]
    [TestCase("transitive")]
    public unsafe void GuardedReferenceParametersKeepNativeEffectsAndRecompiledGenericCSharp(string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var f = new Fixture(kind);
        Assert.That(NonNullReceiverProof.Prove(f.Context, f.Call, f.Receiver), Is.True);
        var definition = f.Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        IlGenerator.GenerateIl(f.Context, definition);
        Assert.That(f.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var assembler = new Assembler(64); var empty = assembler.CreateLabel();
        assembler.test(AssemblerRegisters.rcx, AssemblerRegisters.rcx); assembler.je(empty);
        assembler.inc(AssemblerRegisters.__dword_ptr[AssemblerRegisters.rcx + 20]);
        assembler.inc(AssemblerRegisters.__dword_ptr[AssemblerRegisters.rdx]);
        assembler.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rcx + 16]);
        assembler.add(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rdx]); assembler.ret();
        assembler.Label(ref empty); assembler.xor(AssemblerRegisters.eax, AssemblerRegisters.eax); assembler.ret();
        using var code = new MemoryStream(); assembler.Assemble(new StreamCodeWriter(code), 0);
        using var cpu = new X86PointerMemoryTests.NativeProgram(code.ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
        var storage = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(binary); var owner = loaded.GetType("Tests.Owner")!;
                Assert.That(owner.GetMethod("Update", BindingFlags.NonPublic | BindingFlags.Instance)!.IsPrivate, Is.True);
                var seed = owner.GetField("Seed")!; var count = owner.GetField("Count")!;
                var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(owner);
                var method = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var run = method.MakeGenericMethod(Enumerable.Repeat(owner, kind == "transitive" ? 2 : 1).ToArray());
                foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue })
                {
                    seed.SetValue(instance, value); count.SetValue(instance, 7);
                    Marshal.WriteInt32(storage, 16, value); Marshal.WriteInt32(storage, 20, 7);
                    var nativeInput = value; object[] arguments = [instance, value];
                    Assert.That(run.Invoke(null, arguments), Is.EqualTo(native(storage, &nativeInput)));
                    Assert.That(arguments[1], Is.EqualTo(nativeInput));
                    Assert.That(count.GetValue(instance), Is.EqualTo(Marshal.ReadInt32(storage, 20)));
                    nativeInput = value; arguments = [null!, value];
                    Assert.That(run.Invoke(null, arguments), Is.EqualTo(native(IntPtr.Zero, &nativeInput)));
                    Assert.That(arguments[1], Is.EqualTo(nativeInput));
                }
                if (kind == "reference")
                {
                    var wrongType = method.MakeGenericMethod(typeof(string));
                    var error = Assert.Throws<TargetInvocationException>(() => wrongType.Invoke(null, ["other reference", 5]));
                    Assert.That(error!.InnerException, Is.TypeOf<InvalidCastException>());
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("unchecked")]
    [TestCase("stale")]
    [TestCase("escaped")]
    [TestCase("unconstrained")]
    [TestCase("value")]
    [TestCase("interface")]
    [TestCase("object")]
    [TestCase("cyclic")]
    public void GenericConstraintsCannotReplaceTheOriginalUnchangedReferenceGuard(string kind)
    {
        var f = new Fixture(kind);
        Assert.That(NonNullReceiverProof.Prove(f.Context, f.Call, f.Receiver), Is.False);
        Assert.That(() => RecoveredMethodAccessors.GetDescriptor(f.Target,
                f.Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!, false, f.Context, f.Call),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("non-null receiver timing"));
    }

    private sealed class Fixture
    {
        internal readonly AssemblyAnalysisContext Assembly;
        internal readonly InjectedMethodAnalysisContext Context, Target;
        internal readonly Instruction Call;
        internal readonly LocalVariable Receiver;

        internal Fixture(string kind)
        {
            var app = TestGameLoader.LoadSimple2019Game();
            Assembly = app.InjectAssembly("GenericReceiver" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var owner = Assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var seed = owner.InjectFieldContext("Seed", app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            var count = owner.InjectFieldContext("Count", app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
            Target = owner.InjectMethodContext("Update", app.SystemTypes.SystemInt32Type, MethodAttributes.Private, reference);
            var calls = Assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Context = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, app.SystemTypes.SystemObjectType, reference);
            var parent = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, Context);
            var parameter = new GenericParameterTypeAnalysisContext("T", kind is "transitive" or "cyclic" ? 1 : 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
                kind == "reference" ? GenericParameterAttributes.ReferenceTypeConstraint : kind == "value" ? GenericParameterAttributes.NotNullableValueTypeConstraint : GenericParameterAttributes.None, Context);
            if (kind is "transitive" or "cyclic")
            {
                Context.GenericParameters.Add(parent); parameter.ConstraintTypes.Add(parent);
                parent.ConstraintTypes.Add(kind == "cyclic" ? parameter : owner);
            }
            else if (kind == "interface") parameter.ConstraintTypes.Add(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.IComparable")!);
            else if (kind == "object") parameter.ConstraintTypes.Add(app.SystemTypes.SystemObjectType);
            else if (kind is not ("reference" or "unconstrained" or "value")) parameter.ConstraintTypes.Add(owner);
            Context.GenericParameters.Add(parameter); Context.Parameters[0].ParameterType = parameter;
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var original = Target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            original.CilMethodBody = new CilMethodBody(); var il = original.CilMethodBody.Instructions;
            var countField = count.GetExtraData<FieldDefinition>("AsmResolverField")!;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, countField); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, countField);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, seed.GetExtraData<FieldDefinition>("AsmResolverField")!);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ret);
            RecoveredMethodAccessors.Prepare(app);
            var inputReceiver = new LocalVariable("receiver", new Register(null, "rcx"), parameter) { ParameterIndex = 0 };
            Receiver = kind == "reference" ? new LocalVariable("typedReceiver", new Register(null, "typedReceiver"), owner) : inputReceiver;
            var input = new LocalVariable("input", new Register(null, "rdx"), reference) { ParameterIndex = 1 };
            var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
            var condition = new LocalVariable("isNull", new Register(null, "ZF"), app.SystemTypes.SystemBooleanType);
            var empty = new Instruction(8, OpCode.Return, new Immediate(0));
            Call = new Instruction(6, OpCode.Call, Target, result, Receiver, input);
            var body = new System.Collections.Generic.List<Instruction>();
            if (kind != "unchecked")
            {
                body.Add(new Instruction(0, OpCode.IntegerTestFlag, condition, inputReceiver, inputReceiver, new Immediate(64), new Immediate((int)IntegerFlag.Zero)));
                if (kind == "stale") body.Add(new Instruction(1, OpCode.Move, inputReceiver, new Immediate(0)));
                body.Add(new Instruction(2, OpCode.ConditionalJump, empty, condition));
            }
            if (kind == "escaped") body.Add(new Instruction(3, OpCode.Move, new LocalVariable("address", new Register(null, "address"), new ByRefTypeAnalysisContext(parameter)), new AddressOf(inputReceiver)));
            if (kind == "reference") body.Add(new Instruction(4, OpCode.CastClass, Receiver, owner, inputReceiver));
            body.Add(Call); body.Add(new Instruction(7, OpCode.Return, result)); body.Add(empty);
            Context.ControlFlowGraph = new ISILControlFlowGraph(body);
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private unsafe delegate int NativeRun(IntPtr receiver, int* input);
}
