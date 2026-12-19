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
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ExactTypeIdentityRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(true, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, true, true)]
    public void CapturedHeaderEqualityMatchesNativeIdentityAndRecompiledCSharp(bool copies, bool flags, bool different)
    {
        var (context, first, second, _) = Context(copies, flags, different);
        Assert.That(ExactTypeIdentityRecovery.Run(context), Is.True);
        Assert.That(first.OpCode, Is.EqualTo(OpCode.GetType));
        Assert.That(second.OpCode, Is.EqualTo(OpCode.GetType));
        Assert.That(ExactTypeIdentityRecovery.Run(context), Is.False);
        DeadCodeEliminator.Run(context);
        var methods = Compile(context);
        var values = Values();
        foreach (var left in values)
        foreach (var right in values)
        foreach (var method in methods)
            Assert.That(method.Invoke(null, [left, right]), Is.EqualTo((left.GetType() == right.GetType()) != different));
        foreach (var method in methods)
        {
            Fault(method, [null, new object()]); Fault(method, [new object(), null]); Fault(method, [null, null]);
        }
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires x64 native execution.");
        // Fake klass identities intentionally share their low32 bits. Only
        // pointer identity is read, so no fake klass address is dereferenced.
        var types = values.Select(value => value.GetType()).Distinct().Select((type, index) => (type, id: ((long)(index + 1) << 32) | 0x1357))
            .ToDictionary(value => value.type, value => value.id);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(different ? "488b01483b020f95c0c3" : "488b01483b020f94c0c3"));
        var execute = Marshal.GetDelegateForFunctionPointer<Native>(cpu.Address);
        var a = Marshal.AllocHGlobal(8); var b = Marshal.AllocHGlobal(8);
        try
        {
            foreach (var left in values)
            foreach (var right in values)
            {
                Marshal.WriteInt64(a, types[left.GetType()]); Marshal.WriteInt64(b, types[right.GetType()]);
                var expected = execute(a, b, 0) != 0;
                foreach (var method in methods) Assert.That(method.Invoke(null, [left, right]), Is.EqualTo(expected));
            }
        }
        finally { Marshal.FreeHGlobal(a); Marshal.FreeHGlobal(b); }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ConstantClassIdentityUsesTheExactRuntimeTypeRatherThanAssignability(bool copiedToken)
    {
        var (context, first, second, comparison) = Context(false, true, false);
        var exception = app.SystemTypes.SystemExceptionType;
        var target = new LocalVariable("target", new Register(null, "target"), new RuntimeClassTypeAnalysisContext(exception, exception.DeclaringAssembly));
        var token = new Instruction(15, OpCode.Move, target, new RuntimeClassTypeAnalysisContext(exception, exception.DeclaringAssembly));
        comparison.SetOperand(2, copiedToken ? target : exception);
        context.Locals!.Add(target);
        context.ControlFlowGraph = new ISILControlFlowGraph([first, token, comparison, new Instruction(16, OpCode.Return, comparison.Destination!)]);
        Assert.That(ExactTypeIdentityRecovery.Run(context), Is.True);
        DeadCodeEliminator.Run(context);
        foreach (var method in Compile(context))
        foreach (var input in Values())
            Assert.That(method.Invoke(null, [input, new object()]), Is.EqualTo(input.GetType() == typeof(Exception)));
        foreach (var method in Compile(context)) Fault(method, [null, new object()]);
        Assert.That(second.OpCode, Is.EqualTo(OpCode.Move), "an absent header is not retyped or emitted");
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OriginalHeaderFailuresStayOnTheirOwnSideOfAnObservableStore(bool unused)
    {
        var (context, first, second, comparison) = Context(true, true, false);
        var effectsType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var effects = new LocalVariable("effects", new Register(null, "effects"), effectsType) { ParameterIndex = 2 };
        context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemBooleanType,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType, effectsType])
        {
            Locals = [.. context.Locals!, effects], ParameterLocals = [.. context.ParameterLocals, effects],
            ControlFlowGraph = context.ControlFlowGraph,
        };
        var instructions = context.ControlFlowGraph!.Instructions.ToList();
        var store = new Instruction(14, OpCode.Move, new ArrayAccess(effects, new Immediate(0)), new Immediate(1));
        instructions.Insert(instructions.IndexOf(second), store);
        if (unused) instructions[^1].SetOperands(new Immediate(1));
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(ExactTypeIdentityRecovery.Run(context), Is.True);
        DeadCodeEliminator.Run(context);
        Assert.That(first.OpCode, Is.EqualTo(OpCode.GetType)); Assert.That(second.OpCode, Is.EqualTo(OpCode.GetType));
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Move));
        foreach (var method in Compile(context))
        {
            var counter = new int[1]; Fault(method, [null, new object(), counter]); Assert.That(counter[0], Is.Zero);
            counter[0] = 0; Fault(method, [new object(), null, counter]); Assert.That(counter[0], Is.EqualTo(1));
            counter[0] = 0; Assert.That(method.Invoke(null, [new object(), new object(), counter]), Is.True); Assert.That(counter[0], Is.EqualTo(1));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ComparingAClassTokenDoesNotRunItsStaticConstructor(bool copiedToken)
    {
        var model = TestGameLoader.LoadSimple2019Game();
        var owner = model.InjectAssembly("TypeIdentity" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var effects = owner.InjectType("Tests", "Effects", model.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        var count = effects.InjectFieldContext("Count", model.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static);
        var target = owner.InjectType("Tests", "Target", model.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Class);
        var initializer = target.InjectMethodContext(".cctor", model.SystemTypes.SystemVoidType,
            MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(model);
        var assembly = owner.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var definition = initializer.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        definition.CilMethodBody = new CilMethodBody();
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_1);
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, count.ToFieldDescriptor());
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var receiver = new LocalVariable("receiver", new Register(null, "receiver"), model.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var klass = new LocalVariable("klass", new Register(null, "klass"));
        var token = new LocalVariable("token", new Register(null, "token"));
        var result = new LocalVariable("result", new Register(null, "result"), model.SystemTypes.SystemBooleanType);
        var context = new InjectedMethodAnalysisContext(target, "Run", model.SystemTypes.SystemBooleanType, MethodAttributes.Public | MethodAttributes.Static,
            [model.SystemTypes.SystemObjectType])
        {
            ParameterLocals = [receiver], Locals = [receiver, klass, token, result],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Move, klass, new MemoryOperand(receiver) { WidthBits = model.Binary.PointerSizeBytes * 8 }),
                new Instruction(1, OpCode.Move, token, target),
                new Instruction(2, OpCode.CheckEqual, result, klass, copiedToken ? token : target), new Instruction(3, OpCode.Return, result)]),
        };
        Assert.That(ExactTypeIdentityRecovery.Run(context), Is.True);
        DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
        var module = assembly.ManifestModule!;
        var calls = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(calls);
        var run = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean, [module.CorLibTypeFactory.Object]));
        calls.Methods.Add(run); IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [bytes])[0];
        foreach (var image in new[] { bytes, recompiled })
        {
            var loaded = Assembly.Load(image); var method = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            var counter = loaded.GetType("Tests.Effects")!.GetField("Count")!;
            Assert.That(method.Invoke(null, [new object()]), Is.False);
            Assert.That(counter.GetValue(null), Is.Zero);
            Fault(method, [null]); Assert.That(counter.GetValue(null), Is.Zero);
        }
    }

    [TestCase("offset")]
    [TestCase("width")]
    [TestCase("floating")]
    [TestCase("signed")]
    [TestCase("pointer")]
    [TestCase("byref")]
    [TestCase("native-type")]
    [TestCase("generic-object")]
    [TestCase("other-reader")]
    [TestCase("ordering")]
    [TestCase("carry")]
    [TestCase("type-descriptor")]
    [TestCase("multiple-header-definitions")]
    [TestCase("multiple-alias-definitions")]
    [TestCase("bypassed-header")]
    public void UnprovenHeaderComponentsRemainNativeValues(string mutation)
    {
        var (context, first, second, comparison) = Context(true, true, false);
        var instructions = context.ControlFlowGraph!.Instructions.ToList();
        var memory = (MemoryOperand)first.Operands[1];
        if (mutation == "offset") memory.Addend = 8;
        if (mutation == "width") memory.WidthBits = 32;
        if (mutation == "floating") memory.IsFloatingPoint = true;
        if (mutation == "signed") memory.SignExtend = true;
        first.SetOperand(1, memory);
        if (mutation == "pointer") context.ParameterLocals[0].Type = new PointerTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        if (mutation == "byref") context.ParameterLocals[0].Type = new ByRefTypeAnalysisContext(app.SystemTypes.SystemObjectType);
        if (mutation == "native-type") context.ParameterLocals[0].Type = new RuntimeClassTypeAnalysisContext(app.SystemTypes.SystemObjectType, app.AssembliesByName["mscorlib"]);
        if (mutation == "generic-object") context.ParameterLocals[0].Type = new GenericParameterTypeAnalysisContext("T", 0,
            LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, context);
        if (mutation == "other-reader") instructions.Insert(2, new Instruction(11, OpCode.Move, new LocalVariable("read", new Register(null, "read")), new MemoryOperand(first.Destination, addend: 8) { WidthBits = 64 }));
        if (mutation == "ordering") comparison.OpCode = OpCode.CheckLess;
        if (mutation == "carry") comparison.SetOperand(4, new Immediate((int)IntegerFlag.Carry));
        if (mutation == "type-descriptor") comparison.SetOperand(2, new RuntimeTypeMetadataAnalysisContext(app.SystemTypes.SystemExceptionType, app.AssembliesByName["mscorlib"]));
        if (mutation == "multiple-header-definitions") instructions.Insert(2, new Instruction(11, OpCode.Move, first.Destination!, new Immediate(0)));
        if (mutation == "multiple-alias-definitions") instructions.Insert(3, new Instruction(11, OpCode.Move, comparison.Operands[1], new Immediate(0)));
        if (mutation == "bypassed-header") instructions.Insert(0, new Instruction(11, OpCode.ConditionalJump, second, new Immediate(1)));
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(ExactTypeIdentityRecovery.Run(context), Is.False);
        Assert.That(first.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(second.OpCode, Is.EqualTo(OpCode.Move));
    }

    private (MethodAnalysisContext Context, Instruction First, Instruction Second, Instruction Comparison) Context(bool copies, bool flags, bool different)
    {
        var type = app.SystemTypes.SystemObjectType;
        var a = new LocalVariable("a", new Register(null, "a"), type) { ParameterIndex = 0 };
        var b = new LocalVariable("b", new Register(null, "b"), type) { ParameterIndex = 1 };
        var first = new LocalVariable("first", new Register(null, "first"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var second = new LocalVariable("second", new Register(null, "second"), new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly));
        var firstCopy = new LocalVariable("firstCopy", new Register(null, "firstCopy"));
        var secondCopy = new LocalVariable("secondCopy", new Register(null, "secondCopy"));
        var result = new LocalVariable("result", new Register(null, "result"), app.SystemTypes.SystemBooleanType);
        var inverted = new LocalVariable("inverted", new Register(null, "inverted"), app.SystemTypes.SystemBooleanType);
        var firstRead = new Instruction(0, OpCode.Move, first, new MemoryOperand(a) { WidthBits = app.Binary.PointerSizeBytes * 8 });
        var secondRead = new Instruction(1, OpCode.Move, second, new MemoryOperand(b) { WidthBits = app.Binary.PointerSizeBytes * 8 });
        IOperand left = copies ? firstCopy : first; IOperand right = copies ? secondCopy : second;
        var compare = flags ? new Instruction(4, OpCode.IntegerCompareFlag, result, left, right, new Immediate(app.Binary.PointerSizeBytes * 8), new Immediate((int)IntegerFlag.Zero))
            : new Instruction(4, different ? OpCode.CheckNotEqual : OpCode.CheckEqual, result, left, right);
        var instructions = new List<Instruction> { firstRead, secondRead };
        if (copies) { instructions.Add(new Instruction(2, OpCode.Move, firstCopy, first)); instructions.Add(new Instruction(3, OpCode.Move, secondCopy, second)); }
        instructions.Add(compare);
        if (flags && different) instructions.Add(new Instruction(5, OpCode.Not, inverted, result));
        instructions.Add(new Instruction(6, OpCode.Return, flags && different ? inverted : result));
        return (new InjectedMethodAnalysisContext(type, "Run", app.SystemTypes.SystemBooleanType, MethodAttributes.Public | MethodAttributes.Static, [type, type])
        { Locals = [a, b, first, second, firstCopy, secondCopy, result, inverted], ParameterLocals = [a, b], ControlFlowGraph = new ISILControlFlowGraph(instructions) }, firstRead, secondRead, compare);
    }

    private static MethodInfo[] Compile(MethodAnalysisContext context)
    {
        LocalVariables.RemoveUnused(context);
        var methods = NativeArrayHelperTests.Compile(context);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return methods;
    }
    private static void Fault(MethodInfo method, object?[] arguments) => Assert.That(() => method.Invoke(null, arguments),
        Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    private static object[] Values() => [new object(), new object(), new Exception(), new InvalidOperationException(), new EqualException(), "text", new string(['x']),
        42, 43L, new int[1], new string[1], new object[1]];
    private sealed class EqualException : Exception { public override bool Equals(object? obj) => true; public override int GetHashCode() => 0; }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate byte Native(IntPtr a, IntPtr b, long scratch);
}
