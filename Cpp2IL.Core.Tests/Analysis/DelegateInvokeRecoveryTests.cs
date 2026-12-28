using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;

namespace Cpp2IL.Core.Tests.Analysis;

public class DelegateInvokeRecoveryTests
{
    [TestCase(false)]
    [TestCase(true)]
    public unsafe void ProvenDispatchMatchesTheNativeIndirectCallbackAndRecompiledCSharp(bool fieldTarget)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var f = new Fixture(fieldTarget);
        DelegateInvokeRecovery.Run(f.Context);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(f.Call.IsVirtualCall, Is.True);
        IlGenerator.GenerateIl(f.Context, f.Definition);
        Assert.That(f.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        using var caller = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("4883ec28488b4118488b4940ffd04883c428c3"));
        using var callback = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("ff018d4203c3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeRun>(caller.Address);
        var storage = Marshal.AllocHGlobal(80);
        try
        {
            Marshal.WriteIntPtr(storage, 24, callback.CodeAddress);
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var run = (Func<Func<int, int>, int, int>)System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Func<Func<int, int>, int, int>));
                Assert.Throws<NullReferenceException>(() => run(null!, 7));
                foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue })
                {
                    var nativeCount = 11; var count = 11;
                    Marshal.WriteIntPtr(storage, 64, (IntPtr)(&nativeCount));
                    Assert.That(run(argument => { count++; return unchecked(argument + 3); }, value), Is.EqualTo(native(storage, value)));
                    Assert.That(count, Is.EqualTo(nativeCount));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase(false, "constant")]
    [TestCase(true, "constant")]
    [TestCase(false, "other owner")]
    [TestCase(true, "other owner")]
    [TestCase(false, "other offset")]
    [TestCase(true, "other offset")]
    public void DispatchRequiresTheReceiverOfTheSameDelegate(bool fieldTarget, string reason)
    {
        var f = new Fixture(fieldTarget);
        var other = new LocalVariable("other", new Register(null, "other"), f.Callback.Type);
        f.Call.SetOperand(2, reason == "constant" ? new Immediate(123)
            : new MemoryOperand(reason == "other owner" ? other : f.Callback, addend: reason == "other offset" ? 72 : 64) { WidthBits = 64 });
        var operands = f.Call.Operands.ToArray();
        DelegateInvokeRecovery.Run(f.Context);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Call.Operands, Is.EqualTo(operands));
        Assert.That(f.Call.NativeArgumentRegisters, Is.Not.Null);
    }

    [TestCase("missing")]
    [TestCase("narrow")]
    public void DispatchRequiresEveryNativeStackArgumentBeforeChangingTheCall(string reason)
    {
        var f = new Fixture(false, parameterCount: 4);
        if (reason == "narrow")
        {
            f.Call.AddOperands([new Immediate(4), new Immediate(0)]);
            f.Call.NativeStackArgumentOffsets = [0x20, 0x28];
            f.Call.NativeStackArgumentWidths = [16, 64];
        }
        var operands = f.Call.Operands.ToArray();
        DelegateInvokeRecovery.Run(f.Context);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Call.Operands, Is.EqualTo(operands));
        Assert.That(f.Call.NativeArgumentRegisters, Is.Not.Null);
    }

    [Test]
    public void CompleteStackArgumentsKeepTheirValuesInCilAndRecompiledCSharp()
    {
        var f = new Fixture(false, parameterCount: 4);
        f.Call.AddOperands([f.Values[3], new Immediate(0)]);
        f.Call.NativeStackArgumentOffsets = [0x20, 0x28];
        f.Call.NativeStackArgumentWidths = [32, 64];
        DelegateInvokeRecovery.Run(f.Context);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(f.Call.NativeStackArgumentWidths, Is.Null);
        IlGenerator.GenerateIl(f.Context, f.Definition);
        Assert.That(f.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(f.Assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var assembly = System.Reflection.Assembly.Load(binary);
            var run = assembly.GetType("Tests.Calls")!.GetMethod("Run")!;
            Func<int, int, int, int, int> sum = (a, b, c, d) => unchecked(a + b * 7 + c * 13 + d * 19);
            var callback = Delegate.CreateDelegate(assembly.GetType("Tests.Callback")!, sum.Target, sum.Method);
            foreach (var last in new[] { 0, -1, int.MinValue, int.MaxValue })
                Assert.That(run.Invoke(null, [callback, 3, 5, 11, last]), Is.EqualTo(sum(3, 5, 11, last)));
        }
    }

    [Test]
    public void DispatchRetainsExactlyOneHiddenReturnBuffer()
    {
        var f = new Fixture(false, returnBuffer: true);
        var buffer = f.Call.Operands[2];
        DelegateInvokeRecovery.Run(f.Context);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(f.Call.HasNativeReturnBuffer, Is.True);
        Assert.That(f.Call.Operands, Has.Count.EqualTo(6), "target, result, receiver, value, metadata, buffer");
        Assert.That(f.Call.Operands[^1], Is.SameAs(buffer));
        Assert.That(f.Call.Operands.Count(operand => ReferenceEquals(operand, buffer)), Is.EqualTo(1));
    }

    private sealed class Fixture
    {
        internal readonly AssemblyAnalysisContext Assembly;
        internal readonly InjectedMethodAnalysisContext Context;
        internal readonly MethodDefinition Definition;
        internal readonly Instruction Call;
        internal readonly LocalVariable Callback;
        internal readonly LocalVariable[] Values;

        internal Fixture(bool fieldTarget, int parameterCount = 1, bool returnBuffer = false)
        {
            var app = TestGameLoader.LoadSimple2019Game();
            Assembly = app.InjectAssembly("DelegateDispatch" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var owner = Assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            TypeAnalysisContext resultType = app.SystemTypes.SystemInt32Type;
            if (returnBuffer)
                resultType = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Decimal")!;
            TypeAnalysisContext callbackType;
            if (parameterCount == 4)
            {
                var callback = Assembly.InjectType("Tests", "Callback", app.AssembliesByName["mscorlib"].GetTypeByFullName("System.MulticastDelegate")!, TypeAttributes.Public | TypeAttributes.Sealed);
                var constructor = callback.InjectMethodContext(".ctor", app.SystemTypes.SystemVoidType,
                    MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, app.SystemTypes.SystemObjectType, app.SystemTypes.SystemIntPtrType);
                constructor.ImplAttributes = MethodImplAttributes.Runtime | MethodImplAttributes.Managed;
                var invoke = callback.InjectMethodContext("Invoke", resultType, MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.HideBySig,
                    Enumerable.Repeat(app.SystemTypes.SystemInt32Type, parameterCount).ToArray());
                invoke.ImplAttributes = MethodImplAttributes.Runtime | MethodImplAttributes.Managed;
                callbackType = callback;
            }
            else
            {
                var generic = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Func`2")!;
                callbackType = new GenericInstanceTypeAnalysisContext(generic, [app.SystemTypes.SystemInt32Type, resultType]);
            }
            Context = owner.InjectMethodContext("Run", resultType, MethodAttributes.Public | MethodAttributes.Static,
                new[] { callbackType }.Concat(Enumerable.Repeat(app.SystemTypes.SystemInt32Type, parameterCount)).ToArray());
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            Definition = Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            Callback = new LocalVariable("callback", new Register(null, "rcx"), callbackType) { ParameterIndex = 0 };
            Values = Enumerable.Range(0, parameterCount).Select(index => new LocalVariable("value" + index,
                new Register(null, index switch { 0 => "rdx", 1 => "r8", 2 => "r9", _ => "stackValue" + index }), app.SystemTypes.SystemInt32Type) { ParameterIndex = index + 1 }).ToArray();
            var result = new LocalVariable("result", new Register(null, "rax"), resultType);
            var dispatchField = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Delegate")!.Fields.Single(field => field.Name == "invoke_impl");
            Assert.That(dispatchField.Offset, Is.EqualTo(24));
            IOperand target = fieldTarget ? new FieldReference(dispatchField, Callback, dispatchField.Offset)
                : new MemoryOperand(Callback, addend: 24) { WidthBits = 64 };
            IOperand receiver = new MemoryOperand(Callback, addend: 64) { WidthBits = 64 };
            var args = new List<IOperand> { target, result };
            if (returnBuffer) args.Add(new LocalVariable("buffer", new Register(null, "buffer"), new ByRefTypeAnalysisContext(resultType)));
            args.Add(receiver); args.Add(Values[0]);
            if (!returnBuffer) args.AddRange(Values.Skip(1).Take(2));
            while (args.Count < 6) args.Add(new Immediate(0));
            args.AddRange(Enumerable.Repeat<IOperand>(new Immediate(0), 4));
            Call = new Instruction(0, OpCode.IndirectCall, args) { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] };
            Context.ParameterLocals = new[] { Callback }.Concat(Values).ToList(); Context.Locals = new[] { Callback, result }.Concat(Values).ToList();
            Context.ControlFlowGraph = new ISILControlFlowGraph([Call, new Instruction(1, OpCode.Return, result)]);
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeRun(IntPtr callback, int value);
}
