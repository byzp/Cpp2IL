using System;
using System.IO;
using System.Linq;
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
using Iced.Intel;
using R = System.Reflection;
using Instruction = Cpp2IL.Core.ISIL.Instruction;
using Register = Cpp2IL.Core.ISIL.Register;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnusedDelegateMetadataReadsTests
{
    [TestCase(true)]
    [TestCase(false)]
    public unsafe void UnusedReadsKeepNativeCallbackResultsEffectsNullTimingAndRecompiledCSharp(bool guarded)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var f = new Fixture(guarded ? "guarded" : "unguarded");
        IlGenerator.GenerateIl(f.Context, f.Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        Assert.That(f.Reads.Skip(guarded ? 0 : 1).All(instruction => instruction.OpCode == OpCode.Nop), Is.True);
        if (!guarded) Assert.That(f.Reads[0].OpCode, Is.EqualTo(OpCode.NullCheck));
        Assert.That(f.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var assembler = new Assembler(64); var noCallback = assembler.CreateLabel();
        if (guarded) { assembler.test(AssemblerRegisters.rcx, AssemblerRegisters.rcx); assembler.je(noCallback); }
        foreach (var field in f.Fields) assembler.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx + field.Offset]);
        assembler.inc(AssemblerRegisters.__dword_ptr[AssemblerRegisters.r8]);
        assembler.lea(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rdx + 3]); assembler.ret();
        assembler.Label(ref noCallback); assembler.xor(AssemblerRegisters.eax, AssemblerRegisters.eax); assembler.ret();
        using var stream = new MemoryStream(); assembler.Assemble(new StreamCodeWriter(stream), 0);
        var nativeBytes = stream.ToArray(); var before = (byte[])nativeBytes.Clone();
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
        var storage = Marshal.AllocHGlobal(f.Fields.Max(field => field.Offset) + 16);
        try
        {
            foreach (var field in f.Fields) Marshal.WriteInt64(storage, field.Offset, unchecked((long)0xFEDCBA9876543210));
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var run = (ManagedRun)R.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(ManagedRun));
                foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue })
                {
                    var expectedCount = 19; var count = 19;
                    var expected = native(storage, value, &expectedCount);
                    var seen = 0;
                    Assert.That(run(argument => { seen++; return unchecked(argument + 3); }, value, ref count), Is.EqualTo(expected));
                    Assert.That(count, Is.EqualTo(expectedCount)); Assert.That(seen, Is.EqualTo(1));
                    expectedCount = count = 23;
                    if (guarded)
                    {
                        Assert.That(run(null!, value, ref count), Is.EqualTo(native(IntPtr.Zero, value, &expectedCount)));
                        Assert.That(count, Is.EqualTo(expectedCount));
                    }
                    else
                    {
                        Assert.Throws<NullReferenceException>(() => run(null!, value, ref count));
                        Assert.That(count, Is.EqualTo(23), "the original load faults before the marker or invocation");
                    }
                }
                var trace = 5;
                Assert.Throws<InvalidOperationException>(() => run(_ => throw new InvalidOperationException("original callback"), 7, ref trace));
                Assert.That(trace, Is.EqualTo(6), "the effect before invocation must remain before callback exceptions");
            }
            foreach (var field in f.Fields) Assert.That(Marshal.ReadInt64(storage, field.Offset), Is.EqualTo(unchecked((long)0xFEDCBA9876543210)));
            Assert.That(nativeBytes, Is.EqualTo(before));
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("observed")]
    [TestCase("offset")]
    [TestCase("modified")]
    public void ObservableOrUnprovenReadsRemainAtTheirOriginalPosition(string kind)
    {
        var f = new Fixture(kind);
        var raw = f.Fields[0].BackingData!.Field.RawFieldType!; var saved = raw.NumMods;
        try
        {
            if (kind == "modified") raw.NumMods = 1;
            UnusedDelegateMetadataReads.Run(f.Context);
            Assert.That(f.Reads[0].OpCode, Is.EqualTo(OpCode.Move));
        }
        finally { raw.NumMods = saved; }
    }

    private sealed class Fixture
    {
        internal readonly AssemblyAnalysisContext Assembly;
        internal readonly MethodAnalysisContext Context;
        internal readonly FieldAnalysisContext[] Fields;
        internal readonly Instruction[] Reads;

        internal Fixture(string kind)
        {
            var app = TestGameLoader.LoadSimple2019Game();
            var corlib = app.AssembliesByName["mscorlib"];
            var func = corlib.GetTypeByFullName("System.Func`2")!;
            var callbackType = new GenericInstanceTypeAnalysisContext(func, [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt32Type]);
            var invoke = new ConcreteGenericMethodAnalysisContext(func.Methods.Single(method => method.Name == "Invoke"), callbackType.GenericArguments, []);
            Fields = corlib.GetTypeByFullName("System.Delegate")!.Fields.Where(field => field.Name is "method" or "method_code" or "invoke_impl").OrderBy(field => field.Offset).ToArray();
            Assert.That(Fields, Has.Length.EqualTo(3));
            Assembly = app.InjectAssembly("DelegateReads" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var owner = Assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
            var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
            Context = owner.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, R.MethodAttributes.Public | R.MethodAttributes.Static, callbackType, app.SystemTypes.SystemInt32Type, reference);
            var marker = owner.InjectMethodContext("Mark", app.SystemTypes.SystemVoidType, R.MethodAttributes.Public | R.MethodAttributes.Static, reference);
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var mark = marker.GetExtraData<MethodDefinition>("AsmResolverMethod")!; mark.CilMethodBody = new CilMethodBody();
            var il = mark.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4); il.Add(CilOpCodes.Ret);
            var callback = new LocalVariable("callback", new Register(null, "rcx"), callbackType) { ParameterIndex = 0 };
            var value = new LocalVariable("value", new Register(null, "rdx"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 1 };
            var trace = new LocalVariable("trace", new Register(null, "r8"), reference) { ParameterIndex = 2 };
            var pointers = Fields.Select((_, index) => new LocalVariable("metadata" + index, new Register(null, "metadata" + index), app.SystemTypes.SystemIntPtrType)).ToArray();
            Reads = Fields.Select((field, index) => new Instruction(2 + index, OpCode.Move, pointers[index], new FieldReference(field, callback, field.Offset + (kind == "offset" ? 1 : 0)))).ToArray();
            var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
            var condition = new LocalVariable("isNull", new Register(null, "ZF"), app.SystemTypes.SystemBooleanType);
            var end = new Instruction(8, OpCode.Return, new Immediate(0));
            var body = new System.Collections.Generic.List<Instruction>();
            if (kind != "unguarded")
            {
                body.Add(new Instruction(0, OpCode.CheckEqual, condition, callback, new Immediate(0)));
                body.Add(new Instruction(1, OpCode.ConditionalJump, end, condition));
            }
            body.AddRange(Reads);
            if (kind == "observed") body.Add(new Instruction(4, OpCode.Move, value, pointers[0]));
            body.Add(new Instruction(5, OpCode.CallVoid, marker, trace));
            body.Add(new Instruction(6, OpCode.Call, invoke, result, callback, value) { IsVirtualCall = true });
            body.Add(new Instruction(7, OpCode.Return, result)); body.Add(end);
            Context.ControlFlowGraph = new ISILControlFlowGraph(body);
        }
    }

    private delegate int ManagedRun(Func<int, int> callback, int value, ref int trace);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private unsafe delegate int NativeRun(IntPtr callback, int value, int* trace);
}
