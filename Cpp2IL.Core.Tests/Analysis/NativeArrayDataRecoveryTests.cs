using System;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeArrayDataRecoveryTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void ArrayDataPointerArgumentsStayPinnedThroughCompactingCollectionsAndSource(bool alias)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var assembly = app.InjectAssembly("PinnedArrayCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var element = app.SystemTypes.SystemCharType;
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var pointer = new PointerTypeAnalysisContext(element);
        var target = owner.InjectMethodContext("Read", element, MethodAttributes.Public | MethodAttributes.Static, pointer, app.SystemTypes.SystemInt32Type);
        var caller = owner.InjectMethodContext("Run", element, MethodAttributes.Public | MethodAttributes.Static, arrayType);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var read = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        read.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = true };
        var il = read.CilMethodBody.Instructions; var factory = read.DeclaringModule!.CorLibTypeFactory;
        var gc = factory.CorLibScope.CreateTypeReference("System", "GC");
        var mode = factory.CorLibScope.CreateTypeReference("System", "GCCollectionMode");
        il.Add(CilOpCodes.Ldc_I4_2); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Ldc_I4_1);
        il.Add(CilOpCodes.Call, gc.CreateMemberReference("Collect", MethodSignature.CreateStatic(factory.Void,
            [factory.Int32, mode.ToTypeSignature(true), factory.Boolean, factory.Boolean])));
        var empty = new CilInstruction(CilOpCodes.Ldc_I4_0);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Brfalse, empty.CreateLabel());
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldind_U2); il.Add(CilOpCodes.Ret); il.Add(empty); il.Add(CilOpCodes.Ret);
        var array = new LocalVariable("array", new Register(null, "rcx"), arrayType) { ParameterIndex = 0 };
        var length = new LocalVariable("length", new Register(null, "rdx"));
        var data = new LocalVariable("data", new Register(null, "rax"), pointer);
        var copy = new LocalVariable("copy", new Register(null, "copy"), new PointerTypeAnalysisContext(app.SystemTypes.SystemUInt16Type));
        var result = new LocalVariable("result", new Register(null, "result"), element);
        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.NullCheck, array),
            new(1, OpCode.Move, length, new MemoryOperand(array) { Addend = 24, WidthBits = 64 }),
            new(2, OpCode.Add, data, array, new Immediate(32)),
        };
        if (alias) instructions.Add(new Instruction(2, OpCode.Move, copy, data));
        instructions.Add(new Instruction(3, OpCode.Call, target, result, alias ? copy : data, length));
        instructions.Add(new Instruction(4, OpCode.Return, result));
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        caller.Locals.AddRange([array, length, data, copy, result]);
        ArrayRecovery.Run(caller);
        Assert.That(length.Type, Is.SameAs(app.SystemTypes.SystemInt32Type));
        Assert.That(NativeArrayDataRecovery.Run(caller), Is.True);
        Assert.That(data.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        if (alias) Assert.That(copy.Type, Is.SameAs(data.Type));
        var run = caller.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        IlGenerator.GenerateIl(caller, run);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(run.CilMethodBody!.LocalVariables.Any(local => local.VariableType is PinnedTypeSignature), Is.True);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Assembly.Load(binary);
            var execute = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var count in new[] { 0, 1, 3, 257, 90000 })
            {
                var values = new char[count];
                if (count != 0) values[0] = '\uDBFF';
                Assert.That(execute.Invoke(null, [values]), Is.EqualTo(count == 0 ? '\0' : '\uDBFF'));
                if (count != 0) Assert.That(values[0], Is.EqualTo('\uDBFF'));
            }
            Assert.That(Assert.Throws<TargetInvocationException>(() => execute.Invoke(null, [null]))!.InnerException, Is.TypeOf<NullReferenceException>());
        }
    }

    [TestCase("System.Byte")]
    [TestCase("System.Int32")]
    [TestCase("System.Double")]
    public void NativeArrayDataAddressesPreserveEmptyArraysAndReferencesThroughGcAndUnmodifiedSource(string name)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64.");
        var app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var element = app.AssembliesByName["mscorlib"].GetTypeByFullName(name)!;
        var array = new SzArrayTypeAnalysisContext(element); var reference = new ByRefTypeAnalysisContext(element);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Data", reference,
            MethodAttributes.Public | MethodAttributes.Static, [array]);
        var bytes = Convert.FromHexString("4885c97405488d4120c331c0c3");
        NativeReturnBufferMethodTests.Lift(context, bytes);
        Assert.That(NativeArrayDataRecovery.Run(context), Is.True, string.Join(Environment.NewLine, context.ControlFlowGraph!.Instructions));
        var assembly = new AssemblyDefinition("ArrayData" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ArrayData.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Data", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(reference.ToTypeSignature(), [array.ToTypeSignature()])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var native = Marshal.GetDelegateForFunctionPointer<NativeData>(cpu.Address);
        foreach (var binary in new[] { image, rebuilt })
        {
            var loaded = Assembly.Load(binary);
            if (name == "System.Byte") Check<byte>(loaded, native);
            if (name == "System.Int32") Check<int>(loaded, native);
            if (name == "System.Double") Check<double>(loaded, native);
        }
    }

    [TestCase("null input")]
    [TestCase("different offset")]
    [TestCase("integer escape")]
    [TestCase("reference elements")]
    [TestCase("escaped array")]
    [TestCase("changed array")]
    [TestCase("extra address use")]
    [TestCase("use before definition")]
    [TestCase("incoming destination")]
    [TestCase("pointer return")]
    [TestCase("alias use before definition")]
    [TestCase("alias redefinition")]
    [TestCase("incoming alias")]
    [TestCase("different alias width")]
    [TestCase("alias integer escape")]
    public void UnprovedArrayAddressSemanticsAreNotRetyped(string variant)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var element = variant == "reference elements" ? app.SystemTypes.SystemStringType : app.SystemTypes.SystemByteType;
        var reference = new ByRefTypeAnalysisContext(element); var arrayType = new SzArrayTypeAnalysisContext(element);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Data",
            variant == "integer escape" ? app.SystemTypes.SystemInt64Type : variant == "pointer return" ? new PointerTypeAnalysisContext(element) : reference,
            MethodAttributes.Public | MethodAttributes.Static, [arrayType]);
        var array = new LocalVariable("array", new Register(null, "array"), arrayType) { ParameterIndex = 0 };
        var data = new LocalVariable("data", new Register(null, "data"));
        if (variant == "incoming destination") data.ParameterIndex = 1;
        var add = new Instruction(2, OpCode.Add, data, array, new Immediate(variant == "different offset" ? 16 : 32));
        var instructions = new System.Collections.Generic.List<Instruction>();
        if (variant != "null input") instructions.Add(new Instruction(0, OpCode.NullCheck, array));
        if (variant == "changed array") instructions.Add(new Instruction(1, OpCode.Move, array, new Immediate(0)));
        if (variant == "escaped array") instructions.Add(new Instruction(1, OpCode.Move, new LocalVariable("escaped", new Register(null, "escaped")), new AddressOf(array)));
        if (variant == "use before definition") instructions.Add(new Instruction(1, OpCode.Move,
            new LocalVariable("early", new Register(null, "early"), reference), data));
        instructions.Add(add);
        if (variant.StartsWith("alias ", StringComparison.Ordinal) || variant is "incoming alias" or "different alias width")
        {
            var copy = new LocalVariable("copy", new Register(null, "copy"),
                new PointerTypeAnalysisContext(variant == "different alias width" ? app.SystemTypes.SystemInt32Type : element));
            if (variant == "incoming alias") copy.ParameterIndex = 1;
            if (variant == "alias use before definition") instructions.Add(new Instruction(3, OpCode.Move,
                new LocalVariable("early", new Register(null, "early"), reference), copy));
            instructions.Add(new Instruction(3, OpCode.Move, copy, data));
            if (variant == "alias redefinition") instructions.Add(new Instruction(3, OpCode.Move, copy, data));
            if (variant == "alias integer escape") instructions.Add(new Instruction(3, OpCode.Xor,
                new LocalVariable("bits", new Register(null, "bits"), app.SystemTypes.SystemInt64Type), copy, new Immediate(1)));
            instructions.Add(new Instruction(4, OpCode.Return, copy));
        }
        if (variant == "extra address use") instructions.Add(new Instruction(3, OpCode.Xor,
            new LocalVariable("bits", new Register(null, "bits"), app.SystemTypes.SystemInt64Type), data, new Immediate(1)));
        instructions.Add(new Instruction(4, OpCode.Return, data));
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(NativeArrayDataRecovery.Run(context), Is.False);
        Assert.That(add.OpCode, Is.EqualTo(OpCode.Add));
        Assert.That(data.Type, Is.Null);
    }

    private static void Check<T>(Assembly assembly, NativeData native) where T : unmanaged
    {
        var data = assembly.GetType("Tests.Calls")!.GetMethod("Data")!.CreateDelegate<Data<T>>();
        Assert.That(Unsafe.IsNullRef(ref data(null)), Is.True); Assert.That(native(0), Is.EqualTo((nint)0));
        foreach (var length in new[] { 0, 1, 3, 257 })
        {
            var values = new T[length];
            ref var actual = ref data(values);
            Assert.That(Unsafe.AreSame(ref actual, ref MemoryMarshal.GetArrayDataReference(values)), Is.True);
            var memory = Marshal.AllocHGlobal(32 + Math.Max(1, length * Unsafe.SizeOf<T>()));
            try { Assert.That(native(memory), Is.EqualTo(memory + 32)); }
            finally { Marshal.FreeHGlobal(memory); }
            GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
            Assert.That(Unsafe.AreSame(ref actual, ref MemoryMarshal.GetArrayDataReference(values)), Is.True);
            if (length > 0)
            {
                Unsafe.As<T, byte>(ref actual) = 0x7b;
                Assert.That(Unsafe.As<T, byte>(ref values[0]), Is.EqualTo(0x7b));
                Assert.That(MemoryMarshal.AsBytes(values.AsSpan()).ToArray().Skip(1), Is.All.Zero);
            }
        }
    }

    private delegate ref T Data<T>(T[]? array);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeData(nint array);
}
