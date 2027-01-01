using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;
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

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeInternalCallConversionExecutionTests
{
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float ReadSingle();
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int ReadInteger();

    [Test]
    public void CompleteFloatDispatchPreservesNativeConversionValuesAndCalleeFailures()
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        const string name = "UnityEngine.Time::get_deltaTime";
        var data = File.ReadAllBytes(Paths.Simple2019Game.GameAssembly);
        var nameOffset = data.AsSpan().IndexOf(Encoding.ASCII.GetBytes(name)); Assert.That(nameOffset, Is.GreaterThanOrEqualTo(0));
        var nameAddress = app.Binary.MapRawAddressToVirtual((uint)nameOffset);
        var target = KeyFunctionRecovery.ResolveInternalCallName(app, name)!;
        var keys = app.GetOrCreateKeyFunctionAddresses();
        const ulong factoryAddress = 0x181234000;
        var factories = (ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, X86ExceptionHelpers.MessageFactory?>>)
            typeof(X86ExceptionHelpers).GetField("MessageFactories", BindingFlags.Static | BindingFlags.NonPublic)!.GetValue(null)!;
        var cache = factories.GetValue(app, _ => new());
        cache[factoryAddress] = new("System.MissingMethodException", X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage);
        var previous = target.GetExtraData<MethodDefinition>("AsmResolverMethod");
        try
        {
            var assembly = new AssemblyDefinition("ConvertedDispatch" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("ConvertedDispatch.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
            var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
            var value = new FieldDefinition("Value", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Single); owner.Fields.Add(value);
            var count = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32); owner.Fields.Add(count);
            var failure = new FieldDefinition("Failure", A.FieldAttributes.Public | A.FieldAttributes.Static,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Exception").ToTypeSignature(false)); owner.Fields.Add(failure);
            var getter = new MethodDefinition("ReadValue", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Single)); owner.Methods.Add(getter);
            getter.CilMethodBody = new CilMethodBody(); var gi = getter.CilMethodBody.Instructions;
            var success = new CilInstruction(CilOpCodes.Ldsfld, value);
            gi.Add(CilOpCodes.Ldsfld, count); gi.Add(CilOpCodes.Ldc_I4_1); gi.Add(CilOpCodes.Add); gi.Add(CilOpCodes.Stsfld, count);
            gi.Add(CilOpCodes.Ldsfld, failure); gi.Add(CilOpCodes.Brfalse, success.CreateLabel()); gi.Add(CilOpCodes.Ldsfld, failure); gi.Add(CilOpCodes.Throw);
            gi.Add(success); gi.Add(CilOpCodes.Ret); target.PutExtraData("AsmResolverMethod", getter);
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, []);
            var rax = new Register(null, "rax"); var rcx = new Register(null, "rcx"); var xmm0 = new Register(null, "xmm0");
            var zf = new Register(null, "ZF"); var condition = new Register(null, "TEMP_CC");
            var slot = new MemoryOperand(addend: 0x181234560) { WidthBits = 64 };
            var call = new Instruction(12, OpCode.IndirectCall, rax, rax);
            var throwStart = new Instruction(20, OpCode.Move, rcx, new Immediate(unchecked((long)nameAddress)));
            context.ControlFlowGraph = new ISILControlFlowGraph([
                new(0, OpCode.Move, rax, slot), new(1, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)),
                new(2, OpCode.Not, condition, zf), new(3, OpCode.ConditionalJump, call, condition),
                new(4, OpCode.Move, rcx, new Immediate(unchecked((long)nameAddress))), new(5, OpCode.Call, new Immediate(unchecked((long)keys.InternalCalls_Resolve)), rax, rcx),
                new(6, OpCode.IntegerTestFlag, zf, rax, rax, new Immediate(64), new Immediate((int)IntegerFlag.Zero)), new(7, OpCode.ConditionalJump, throwStart, zf),
                new(8, OpCode.Move, slot, rax), new(9, OpCode.Jump, call), call,
                new Instruction(13, OpCode.UnknownValue, xmm0, new StringLiteral("floating return register of an indirect call")) { NativeValueProducer = call },
                new(14, OpCode.FloatToInteger, rax, xmm0, new Immediate(32), new Immediate(32)), new(15, OpCode.Return, rax), throwStart,
                new(21, OpCode.Call, new Immediate(unchecked((long)factoryAddress)), rax, rcx), new(22, OpCode.Move, rcx, rax),
                new Instruction(23, OpCode.Call, new Immediate(unchecked((long)(keys.il2cpp_codegen_raise_exception != 0 ? keys.il2cpp_codegen_raise_exception : keys.il2cpp_raise_exception))), rax, rcx) { IsNonReturning = true },
            ]);
            NativeInternalCallRecovery.Run(context, (_, _) => { });
            Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode is OpCode.UnknownValue or OpCode.IndirectCall), Is.False);
            context.ParameterOperands = app.InstructionSet.GetParameterOperandsFromMethod(context);
            StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
            DeadCodeEliminator.Run(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
            SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
            var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32)); owner.Methods.Add(run);
            IlGenerator.GenerateIl(context, run);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var rebuilt = NativeScalarStackStorageTests.Recompile(image);
            var runtimeMethods = new[] { image, rebuilt }.Select(bytes => Assembly.Load(bytes).GetType("Tests.Calls")!).ToArray();
            float input = 0; var nativeCalls = 0;
            ReadSingle read = () => { nativeCalls++; return input; };
            // Exact warm Win64 zero-argument dispatch ABI followed by CVTTSS2SI.
            var program = Convert.FromHexString("4883ec2848b8").Concat(BitConverter.GetBytes(Marshal.GetFunctionPointerForDelegate(read).ToInt64()))
                .Concat(Convert.FromHexString("ffd0f30f2cc04883c428c3")).ToArray();
            using var cpu = new X86PointerMemoryTests.NativeProgram(program); var native = Marshal.GetDelegateForFunctionPointer<ReadInteger>(cpu.Address);
            foreach (var number in new[] { 0f, -0f, 1f, -1f, 1.9f, -1.9f, 72.5f, 300f, float.MinValue, float.MaxValue, float.NaN,
                         float.PositiveInfinity, float.NegativeInfinity, 2147483520f, 2147483648f, -2147483648f, -2147483904f })
            {
                input = number; nativeCalls = 0; var expected = native(); Assert.That(nativeCalls, Is.EqualTo(1));
                foreach (var type in runtimeMethods)
                {
                    type.GetField("Value")!.SetValue(null, number); type.GetField("Count")!.SetValue(null, 0);
                    Assert.That(type.GetMethod("Run")!.Invoke(null, null), Is.EqualTo(expected)); Assert.That(type.GetField("Count")!.GetValue(null), Is.EqualTo(1));
                }
            }
            foreach (var type in runtimeMethods)
            {
                var marker = new InvalidOperationException("callee identity"); type.GetField("Failure")!.SetValue(null, marker); type.GetField("Count")!.SetValue(null, 0);
                var error = Assert.Throws<TargetInvocationException>(() => type.GetMethod("Run")!.Invoke(null, null));
                Assert.That(error!.InnerException, Is.SameAs(marker)); Assert.That(type.GetField("Count")!.GetValue(null), Is.EqualTo(1));
            }
            GC.KeepAlive(read);
        }
        finally
        {
            cache.TryRemove(factoryAddress, out _);
            if (previous == null) target.RemoveExtraData("AsmResolverMethod"); else target.PutExtraData("AsmResolverMethod", previous);
        }
    }
}
