using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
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
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeVirtualTailCallTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("integer", false)] [TestCase("integer", true)]
    [TestCase("double", false)] [TestCase("double", true)]
    [TestCase("void", false)] [TestCase("void", true)]
    public void NativeTailDispatchUsesTheOverrideResultAndOneCallback(string kind, bool loaded)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var target = kind == "double" ? app.AllTypes.SelectMany(type => type.Methods).First(method => method.IsVirtual && !method.IsStatic
            && method.GenericParameters.Count == 0 && method.Parameters.Count == 0 && method.ReturnType.FullName == "System.Double"
            && method.DeclaringType is { IsValueType: false, GenericParameters.Count: 0, Definition: { } definition }
            && method.Definition!.slot < definition.VtableCount
            && ReferenceEquals(app.ResolveContextForMethod(definition.VTable[method.Definition.slot]), method))
            : app.SystemTypes.SystemObjectType.Methods.Single(method => method.Name == (kind == "void" ? "Finalize" : "GetHashCode"));
        var receiverType = target.DeclaringType!;
        var previousType = receiverType.GetExtraData<TypeDefinition>("AsmResolverType");
        var previousMethod = target.GetExtraData<MethodDefinition>("AsmResolverMethod");
        var assembly = new AssemblyDefinition("VirtualTail" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("VirtualTail.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var baseType = new TypeDefinition("Tests", "Base", A.TypeAttributes.Public | A.TypeAttributes.Abstract, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(baseType); receiverType.PutExtraData("AsmResolverType", baseType);
        var resultType = kind == "void" ? module.CorLibTypeFactory.Void : kind == "double" ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Int32;
        var declaration = new MethodDefinition("Compute", A.MethodAttributes.Public | A.MethodAttributes.Virtual | A.MethodAttributes.Abstract | A.MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(resultType)); baseType.Methods.Add(declaration); target.PutExtraData("AsmResolverMethod", declaration);
        var derived = new TypeDefinition("Tests", "Derived", A.TypeAttributes.Public, baseType); module.TopLevelTypes.Add(derived);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); derived.Fields.Add(count);
        var value = new FieldDefinition("Value", A.FieldAttributes.Public, kind == "double" ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Int32); derived.Fields.Add(value);
        var implementation = new MethodDefinition("Compute", A.MethodAttributes.Public | A.MethodAttributes.Virtual, MethodSignature.CreateInstance(resultType));
        derived.Methods.Add(implementation); implementation.CilMethodBody = new CilMethodBody(); var il = implementation.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, count);
        if (kind != "void") { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, value); }
        il.Add(CilOpCodes.Ret);
        var offset = 0x138 + target.Definition!.slot * 16;
        var program = Convert.FromHexString("488b01488b90").Concat(BitConverter.GetBytes(offset + 8))
            .Concat(Convert.FromHexString(loaded ? "4c8b98" : "ffa0")).Concat(BitConverter.GetBytes(offset))
            .Concat(loaded ? Convert.FromHexString("41ffe3") : []).ToArray();
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", target.ReturnType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [receiverType]);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(resultType, [baseType.ToTypeSignature()])); derived.Methods.Add(run);
        try
        {
            Lift(caller, program);
            var call = caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.IsCall);
            Assert.That(call.IsVirtualCall, Is.True); Assert.That(call.Operands[0], Is.SameAs(target));
            Assert.That(call.OpCode, Is.EqualTo(kind == "void" ? OpCode.CallVoid : OpCode.Call));
            if (kind == "double") Assert.That(((LocalVariable)call.Destination!).Register.Name, Is.EqualTo("xmm0"));
            Assert.That(caller.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.IndirectJump), Is.False);
            IlGenerator.GenerateIl(caller, run); Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            var targetBytes = Convert.FromHexString("83411801" + (kind == "void" ? "" : kind == "double" ? "f20f104110" : "8b4110") + "c3");
            using var nativeTarget = new X86PointerMemoryTests.NativeProgram(targetBytes, floating: kind == "double");
            using var nativeCaller = new X86PointerMemoryTests.NativeProgram(program, floating: kind == "double");
            var table = Marshal.AllocHGlobal(offset + 16); var instance = Marshal.AllocHGlobal(32);
            try
            {
                Marshal.WriteIntPtr(table, offset, nativeTarget.CodeAddress); Marshal.WriteIntPtr(table, offset + 8, new IntPtr(0x1234));
                Marshal.WriteIntPtr(instance, table);
                foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
                {
                    var loadedAssembly = Reflection.Assembly.Load(image); var type = loadedAssembly.GetType("Tests.Derived")!; var invoke = type.GetMethod("Run")!;
                    long[] values = kind == "double" ? [0, 1, long.MinValue, 0x3ff0000000000000, 0x7ff0000000000000,
                        unchecked((long)0xfff0000000000000), 0x7ff8123456789abc, 0x7ff0123456789abc] : [0, 1, -1, int.MinValue, int.MaxValue];
                    foreach (var bits in values)
                    {
                        Marshal.WriteInt64(instance, 16, bits); Marshal.WriteInt32(instance, 24, 0);
                        var managed = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                        type.GetField("Value")!.SetValue(managed, kind == "double" ? (object)BitConverter.Int64BitsToDouble(bits) : (int)bits);
                        var actual = invoke.Invoke(null, [managed]);
                        if (kind == "double")
                        {
                            var native = Marshal.GetDelegateForFunctionPointer<DoubleCall>(nativeCaller.Address);
                            Assert.That(BitConverter.DoubleToInt64Bits((double)actual!), Is.EqualTo(BitConverter.DoubleToInt64Bits(native(instance))));
                        }
                        else if (kind == "integer")
                            Assert.That(actual, Is.EqualTo(Marshal.GetDelegateForFunctionPointer<IntegerCall>(nativeCaller.Address)(instance)));
                        else { Marshal.GetDelegateForFunctionPointer<VoidCall>(nativeCaller.Address)(instance); Assert.That(actual, Is.Null); }
                        Assert.That(type.GetField("Count")!.GetValue(managed), Is.EqualTo(1)); Assert.That(Marshal.ReadInt32(instance, 24), Is.EqualTo(1));
                    }
                    var failure = Assert.Throws<Reflection.TargetInvocationException>(() => invoke.Invoke(null, [null]));
                    Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
                }
            }
            finally { Marshal.FreeHGlobal(table); Marshal.FreeHGlobal(instance); }
        }
        finally { receiverType.PutExtraData("AsmResolverType", previousType!); target.PutExtraData("AsmResolverMethod", previousMethod!); }
    }

    [TestCase("different receiver")]
    [TestCase("unaligned slot")]
    [TestCase("incomplete registers")]
    [TestCase("incompatible return")]
    [TestCase("static target")]
    public void UnprovenTailContractsKeepTheNativeJump(string mismatch)
    {
        var type = app.SystemTypes.SystemExceptionType; var target = type.Methods.Single(method => method.Name == "get_Message");
        var attributes = target.Attributes;
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), type);
        var other = new LocalVariable("other", new Register(null, "other"), type);
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var result = new LocalVariable("staleRax", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var targetLoad = new MemoryOperand(klass, addend: 0x138 + target.Definition!.slot * 16 + (mismatch == "unaligned slot" ? 1 : 0));
        var arguments = new List<IOperand> { mismatch == "different receiver" ? other : receiver };
        arguments.AddRange(new[] { "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3" }.Select(name => new LocalVariable(name, new Register(null, name))));
        var jump = new Instruction(1, OpCode.IndirectJump, [targetLoad, result, ..arguments])
            { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] };
        if (mismatch == "incomplete registers") jump.RemoveOperandAt(jump.Operands.Count - 1);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run",
            mismatch == "incompatible return" ? app.SystemTypes.SystemInt32Type : target.ReturnType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [type])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, klass, new MemoryOperand(receiver)), jump]),
            Locals = [receiver, other, klass, result],
        };
        try
        {
            if (mismatch == "static target") target.Attributes |= Reflection.MethodAttributes.Static;
            Assert.That(MetadataResolver.ResolveVirtualCalls(caller), Is.False);
            Assert.That(jump.OpCode, Is.EqualTo(OpCode.IndirectJump)); Assert.That(jump.Operands[1], Is.SameAs(result));
            Assert.That(caller.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.Return), Is.False);
        }
        finally { target.Attributes = attributes; }
    }

    [Test]
    public void FourRegisterArgumentsDoNotRequireAnUnusedStackMethodInfo()
    {
        var type = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.IO.Stream")!;
        var target = type.Methods.Single(method => method.Name == "Write" && method.Parameters.Count == 3
            && method.Parameters[0].ParameterType is SzArrayTypeAnalysisContext);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), type);
        var klass = new LocalVariable("klass", new Register(null, "klass"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var values = new List<IOperand> { receiver,
            new LocalVariable("buffer", new Register(null, "rdx"), target.Parameters[0].ParameterType),
            new LocalVariable("offset", new Register(null, "r8"), app.SystemTypes.SystemInt32Type),
            new LocalVariable("count", new Register(null, "r9"), app.SystemTypes.SystemInt32Type) };
        values.AddRange(new[] { "xmm0", "xmm1", "xmm2", "xmm3" }.Select(name => new LocalVariable(name, new Register(null, name))));
        var jump = new Instruction(1, OpCode.IndirectJump, [new MemoryOperand(klass, addend: 0x138 + target.Definition!.slot * 16),
            new LocalVariable("stale", new Register(null, "rax")), ..values])
            { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] };
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [])
            { ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, klass, new MemoryOperand(receiver)), jump]) };
        Assert.That(MetadataResolver.ResolveVirtualCalls(caller), Is.True);
        Assert.That(jump.OpCode, Is.EqualTo(OpCode.CallVoid)); Assert.That(jump.Operands.Skip(1), Is.EqualTo(values.Take(4)));
        Assert.That(caller.ControlFlowGraph.Instructions.Last().OpCode, Is.EqualTo(OpCode.Return));
    }

    private static void Lift(MethodAnalysisContext context, byte[] bytes)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); var instructions = new List<Native.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) instructions.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, instructions));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context); StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context);
        LocalVariables.ResolveTypesAndFields(context); MetadataResolver.RemoveUnusedVirtualDispatchLookups(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int IntegerCall(IntPtr value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double DoubleCall(IntPtr value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void VoidCall(IntPtr value);
}
