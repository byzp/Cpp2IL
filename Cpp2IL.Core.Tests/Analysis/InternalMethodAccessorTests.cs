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
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using MemoryOperand = Cpp2IL.Core.ISIL.MemoryOperand;
using Register = Cpp2IL.Core.ISIL.Register;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class InternalMethodAccessorTests
{
    [TestCase(false)]
    [TestCase(true)]
    public unsafe void InternalStateReferencesKeepNativeEffectsAliasesAndStreamedRecompiledCSharp(bool nested)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var f = new Fixture(nested ? "nested" : "internal");
        var definition = f.Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        IlGenerator.GenerateIl(f.Context, definition);
        Assert.That(f.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var accessor = f.Target.GetExtraData<MethodDefinition>("RecoveredDirectMethodAccessor")!;
        Assert.That(accessor, Is.Not.Null);
        Assert.That(accessor.IsAssembly, Is.True);
        Assert.That(accessor.GenericParameters, Is.Empty);
        var assembly = f.Assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var bodies = assembly.ManifestModule!.GetAllTypes().SelectMany(type => type.Methods).ToDictionary(method => method, method => method.CilMethodBody);
        foreach (var method in bodies.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "InternalStateStream" + Guid.NewGuid().ToString("N"));
        byte[] streamed;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], directory, releaseMethodBodies: true,
                fillOneMethod: method =>
                {
                    if (ReferenceEquals(method, definition)) IlGenerator.GenerateIl(f.Context, method);
                    else method.CilMethodBody = bodies[method];
                    Assert.That(assembly.ManifestModule.GetAllTypes().Sum(type => type.Methods.Count), Is.EqualTo(bodies.Count));
                });
            Assert.That(bodies.Keys.All(method => method.CilMethodBody == null), Is.True);
            streamed = File.ReadAllBytes(Path.Combine(directory, assembly.ManifestModule.Name!));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }

        var assembler = new Assembler(64); var update = assembler.CreateLabel();
        assembler.push(AssemblerRegisters.rbx); assembler.push(AssemblerRegisters.rsi); assembler.push(AssemblerRegisters.rdi);
        assembler.sub(AssemblerRegisters.rsp, 48);
        assembler.mov(AssemblerRegisters.rbx, AssemblerRegisters.rcx); assembler.mov(AssemblerRegisters.esi, AssemblerRegisters.edx);
        assembler.mov(AssemblerRegisters.edi, AssemblerRegisters.r8d); assembler.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsp + 32], AssemblerRegisters.r9);
        assembler.call(update);
        assembler.mov(AssemblerRegisters.r9, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsp + 32]);
        assembler.mov(AssemblerRegisters.edx, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rax]);
        assembler.mov(AssemblerRegisters.__dword_ptr[AssemblerRegisters.r9], AssemblerRegisters.edx);
        assembler.mov(AssemblerRegisters.__dword_ptr[AssemblerRegisters.rax], AssemblerRegisters.edi);
        assembler.mov(AssemblerRegisters.rcx, AssemblerRegisters.rbx); assembler.mov(AssemblerRegisters.edx, AssemblerRegisters.esi);
        assembler.call(update); assembler.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rax]);
        assembler.add(AssemblerRegisters.rsp, 48); assembler.pop(AssemblerRegisters.rdi); assembler.pop(AssemblerRegisters.rsi); assembler.pop(AssemblerRegisters.rbx); assembler.ret();
        assembler.Label(ref update); assembler.add(AssemblerRegisters.__dword_ptr[AssemblerRegisters.rcx], AssemblerRegisters.edx);
        assembler.mov(AssemblerRegisters.rax, AssemblerRegisters.rcx); assembler.ret();
        using var code = new MemoryStream(); assembler.Assemble(new StreamCodeWriter(code), 0);
        using var cpu = new X86PointerMemoryTests.NativeProgram(code.ToArray(), fourIntegerArguments: true);
        var native = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image), streamed, NativeScalarStackStorageTests.Recompile(streamed) })
        {
            var loaded = System.Reflection.Assembly.Load(bytes);
            var owner = loaded.GetType("Tests.Owner")!;
            Assert.That(owner.GetMethod("Update", BindingFlags.NonPublic | BindingFlags.Static)!.IsPrivate, Is.True);
            Assert.That(owner.GetMethods(BindingFlags.NonPublic | BindingFlags.Static).Single(method => method.Name.StartsWith("Cpp2IL_Invoke", StringComparison.Ordinal)).IsAssembly, Is.True);
            var state = loaded.GetTypes().Single(type => type.Name == "State");
            Assert.That(nested ? state.IsNestedAssembly : state.IsNotPublic, Is.True);
            var run = (ManagedRun)loaded.GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(ManagedRun));
            foreach (var initial in new[] { 0, -1, int.MinValue, int.MaxValue })
            foreach (var delta in new[] { 0, 7, int.MinValue })
            {
                var nativeState = initial; var nativeBefore = 19; var replacement = ~initial; var before = 19;
                var expected = native(&nativeState, delta, replacement, &nativeBefore);
                Assert.That(run(initial, delta, replacement, ref before), Is.EqualTo(expected));
                Assert.That(before, Is.EqualTo(nativeBefore));
                Assert.That(nativeState, Is.EqualTo(expected));
            }
        }
    }

    [TestCase("outside caller")]
    [TestCase("foreign internal")]
    [TestCase("private nested")]
    [TestCase("protected nested")]
    [TestCase("private owner")]
    public void InternalAccessorsRejectInaccessibleSignatureTypesAndOutsideCallers(string reason)
    {
        var f = new Fixture(reason);
        var method = f.Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        Assert.That(() => IlGenerator.GenerateIl(f.Context, method), Throws.TypeOf<DecompilerException>().With.Message.Contains("prepared owner-side accessor"));
        var accessor = f.Target.GetExtraData<MethodDefinition>("RecoveredDirectMethodAccessor");
        if (reason is "outside caller" or "private owner") Assert.That(accessor!.IsAssembly, Is.True);
        else Assert.That(accessor, Is.Null);
        Assert.That(f.Target.GetExtraData<MethodDefinition>("AsmResolverMethod")!.IsPrivate, Is.True);
    }

    private sealed class Fixture
    {
        internal readonly AssemblyAnalysisContext Assembly;
        internal readonly InjectedMethodAnalysisContext Target;
        internal readonly InjectedMethodAnalysisContext Context;

        internal Fixture(string kind)
        {
            var app = TestGameLoader.LoadSimple2019Game();
            Assembly = app.InjectAssembly("InternalState" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var owner = kind == "private owner"
                ? Assembly.InjectType("Tests", "Container", app.SystemTypes.SystemObjectType, TypeAttributes.Public).InjectNestedType("Owner", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate)
                : Assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var stateAssembly = kind == "foreign internal" ? app.InjectAssembly("ForeignState", new Version(1, 0, 0, 0)) : Assembly;
            var state = kind is "nested" or "private nested" or "protected nested"
                ? owner.InjectNestedType("State", app.SystemTypes.SystemValueTypeType, TypeAttributes.Sealed | TypeAttributes.SequentialLayout
                    | (kind == "private nested" ? TypeAttributes.NestedPrivate : kind == "protected nested" ? TypeAttributes.NestedFamily : TypeAttributes.NestedAssembly))
                : stateAssembly.InjectType("Tests", "State", app.SystemTypes.SystemValueTypeType, TypeAttributes.NotPublic | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            var field = state.InjectFieldContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
            Target = owner.InjectMethodContext("Update", reference, MethodAttributes.Private | MethodAttributes.Static,
                new ByRefTypeAnalysisContext(state), app.SystemTypes.SystemInt32Type);
            var callsAssembly = kind == "outside caller" ? app.InjectAssembly("OutsideCalls", new Version(1, 0, 0, 0)) : Assembly;
            var calls = callsAssembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Context = calls.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
                app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt32Type, reference);
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var original = Target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            var emitted = field.GetExtraData<FieldDefinition>("AsmResolverField")!;
            original.CilMethodBody = new CilMethodBody(); var il = original.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, emitted);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, emitted);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldflda, emitted); il.Add(CilOpCodes.Ret);
            RecoveredMethodAccessors.Prepare(app);
            var initial = new LocalVariable("initial", new Register(null, "rcx"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 0 };
            var delta = new LocalVariable("delta", new Register(null, "rdx"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 1 };
            var replacement = new LocalVariable("replacement", new Register(null, "r8"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 2 };
            var before = new LocalVariable("before", new Register(null, "r9"), reference) { ParameterIndex = 3 };
            var value = new LocalVariable("state", new Register(null, "state"), state);
            var alias = new LocalVariable("alias", new Register(null, "rax"), reference);
            var first = new LocalVariable("first", new Register(null, "first"), app.SystemTypes.SystemInt32Type);
            var result = new LocalVariable("result", new Register(null, "result"), app.SystemTypes.SystemInt32Type);
            var storage = new FieldReference(field, value, field.Offset);
            Context.ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, storage, initial),
                new Instruction(1, OpCode.Call, Target, alias, new AddressOf(value), delta),
                new Instruction(2, OpCode.Move, first, new MemoryOperand(alias) { WidthBits = 32 }),
                new Instruction(3, OpCode.Move, new MemoryOperand(before) { WidthBits = 32 }, first),
                new Instruction(4, OpCode.Move, new MemoryOperand(alias) { WidthBits = 32 }, replacement),
                new Instruction(5, OpCode.Call, Target, alias, new AddressOf(value), delta),
                new Instruction(6, OpCode.Move, result, storage), new Instruction(7, OpCode.Return, result),
            ]);
        }
    }

    private delegate int ManagedRun(int initial, int delta, int replacement, ref int before);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private unsafe delegate int NativeRun(int* state, int delta, int replacement, int* before);
}
