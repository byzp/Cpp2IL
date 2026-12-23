using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class ThrowHelperRecoveryTests
{
    private const ulong Factory = 0x2000;
    private const ulong Raise = 0x3000;
    private const ulong ClassFromName = 0x4000;
    private const ulong ObjectNew = 0x5000;
    private const ulong Initialize = 0x6000;
    private const ulong Corlib = 0x7000;
    private const ulong Name = 0x8000;
    private const ulong Namespace = 0x9000;
    private static readonly X86ExceptionHelpers.Functions Functions = new(Corlib, new HashSet<ulong> { ClassFromName },
        new HashSet<ulong> { ObjectNew }, new HashSet<ulong> { Initialize }, new HashSet<ulong> { Raise });

    [TestCase("tail", true)]
    [TestCase("call", true)]
    [TestCase("conditional", false)]
    [TestCase("return", false)]
    [TestCase("side effect", false)]
    [TestCase("changed object", false)]
    [TestCase("other call", false)]
    [TestCase("indirect", false)]
    [TestCase("trap", false)]
    [TestCase("cycle", false)]
    public void AThrowReachableFromSomePathDoesNotProveAPureRaiser(string kind, bool expected)
    {
        var terminal = Call(Raise);
        List<Native.Instruction> body = kind switch
        {
            "tail" => [Jump(Raise)],
            "call" => [Sub(0x28), terminal, Trap()],
            "conditional" => [Native.Instruction.CreateBranch(Native.Code.Je_rel32_64, 0x1000), terminal, Ret()],
            "return" => [terminal, Ret()],
            "side effect" => [Sub(0x28), Native.Instruction.Create(Native.Code.Mov_rm64_r64, new Native.MemoryOperand(Native.Register.RDX), Native.Register.RCX), terminal, Trap()],
            "changed object" => [Sub(0x28), Move(Native.Register.RCX, Native.Register.RDX), terminal, Trap()],
            "other call" => [Sub(0x28), Call(0xA000), terminal, Trap()],
            "indirect" => [Native.Instruction.Create(Native.Code.Jmp_rm64, Native.Register.RAX)],
            "trap" => [Trap(), terminal],
            _ => [Jump(0x1000)],
        };
        Assert.That(X86ExceptionHelpers.ProvePureRaiser(0x1000, Functions.Raise, address => address == 0x1000 ? body : null), Is.EqualTo(expected));
    }

    [Test]
    public void PureRaiserChainsMustEndAtAKnownRaiseWithTheOriginalObject()
    {
        var bodies = new Dictionary<ulong, IReadOnlyList<Native.Instruction>>
        {
            [0x1000] = [Jump(0x1100)], [0x1100] = [Sub(0x28), Call(Raise), Trap()],
        };
        Assert.That(X86ExceptionHelpers.ProvePureRaiser(0x1000, Functions.Raise, Read), Is.True);
        bodies[0x1100] = [Sub(0x28), Move(Native.Register.RCX, Native.Register.RAX), Call(Raise), Trap()];
        Assert.That(X86ExceptionHelpers.ProvePureRaiser(0x1000, Functions.Raise, Read), Is.False);
        Assert.That(X86ExceptionHelpers.ProvePureRaiser(0, Functions.Raise, Read), Is.False);
        IReadOnlyList<Native.Instruction>? Read(ulong address) => bodies.GetValueOrDefault(address);
    }

    [Test]
    public void ThrownTypeRequiresTheCompleteFactoryAndOriginalExceptionDataflow()
    {
        var factory = FactoryBody();
        var wrapper = ThrowBody();
        IReadOnlyList<Native.Instruction>? Read(ulong address) => address switch { 0x1000 => wrapper, Factory => factory, _ => null };
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.EqualTo("System.IndexOutOfRangeException"));
        Assert.That(X86ExceptionHelpers.FindThrownType(Factory, Functions, Read, ReadString), Is.Null, "a returning factory is not a throw helper");

        // Every native operation must contribute to the proof. An extra call,
        // store, bypass branch or constructor parameter cannot be dropped.
        foreach (var body in new[] { factory, wrapper })
            for (var i = 0; i < body.Count; i++)
            {
                var original = body[i];
                body[i] = Native.Instruction.Create(Native.Code.Nopd);
                Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.Null, $"changed {body == factory} instruction {i}");
                body[i] = original;
            }
        wrapper.Insert(1, Call(0xA000));
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.Null, "preserve other work before constructing/raising");
    }

    [Test]
    public void DecodedWindowsFactoryAndNestedThrowWrappersMatchWithoutScanningOtherCallees()
    {
        var factory = Hex("40 53 48 83 ec 20 48 8b 0d 00 00 00 00 4c 8d 05 00 00 00 00 48 8d 15 00 00 00 00 e8 00 00 00 00 " +
            "48 8b c8 e8 00 00 00 00 33 d2 48 8b c8 48 8b d8 e8 00 00 00 00 48 8b c3 48 83 c4 20 5b c3");
        Relocate(factory, Factory, 9, Corlib); Relocate(factory, Factory, 16, Name); Relocate(factory, Factory, 23, Namespace);
        Relocate(factory, Factory, 28, ClassFromName); Relocate(factory, Factory, 36, ObjectNew); Relocate(factory, Factory, 49, Initialize);
        var wrapper = Hex("48 83 ec 28 e8 00 00 00 00 48 8b c8 33 d2 e8 00 00 00 00 cc");
        Relocate(wrapper, 0x1100, 5, Factory); Relocate(wrapper, 0x1100, 15, Raise);
        var thunk = Hex("48 83 ec 28 e8 00 00 00 00 cc"); Relocate(thunk, 0x1000, 5, 0x1100);
        IReadOnlyList<Native.Instruction>? Read(ulong address) => address switch
        {
            0x1000 => Decode(thunk, address), 0x1100 => Decode(wrapper, address), Factory => Decode(factory, address), _ => null,
        };
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.EqualTo("System.IndexOutOfRangeException"));
        Assert.That(X86ExceptionHelpers.ProvePureRaiser(0x1000, Functions.Raise, Read), Is.False,
            "a helper constructing its own exception is not a raise of its incoming argument");
        Relocate(factory, Factory, 49, 0xA000);
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.Null,
            "an unrelated callee cannot be ignored even when the type name is present");
    }

    [TestCase("namespace")]
    [TestCase("name")]
    [TestCase("corlib")]
    [TestCase("class")]
    [TestCase("allocation")]
    [TestCase("constructor")]
    [TestCase("raiser")]
    [TestCase("receiver")]
    public void PlausibleExceptionNamesCannotReplaceMissingEvidence(string missing)
    {
        var factory = FactoryBody(); var wrapper = ThrowBody();
        var functions = missing == "corlib" ? Functions with { CorlibSlot = 0xA000 } : Functions;
        if (missing == "class") factory[5] = Call(0xA000);
        if (missing == "allocation") factory[7] = Call(0xA000);
        if (missing == "constructor") factory[11] = Call(0xA000);
        if (missing == "raiser") wrapper[4] = Call(0xA000);
        if (missing == "receiver") wrapper[2] = Move(Native.Register.RCX, Native.Register.RDX);
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, functions,
            address => address == 0x1000 ? wrapper : address == Factory ? factory : null,
            address => missing == "namespace" && address == Namespace ? "Other" : missing == "name" && address == Name ? null : ReadString(address)), Is.Null);
    }

    [Test]
    public void ReturningFactoriesRequireEveryOperationAndDoNotBecomeThrowWrappers()
    {
        var factory = FactoryBody();
        var bodies = new Dictionary<ulong, IReadOnlyList<Native.Instruction>>
        { [0x1000] = [Jump(Factory)], [Factory] = factory };
        IReadOnlyList<Native.Instruction>? Read(ulong address) => bodies.GetValueOrDefault(address);
        Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(0x1000, Functions, Read, ReadString), Is.EqualTo("System.IndexOutOfRangeException"));
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.Null);
        for (var i = 0; i < factory.Count; i++)
        {
            var saved = factory[i]; factory[i] = Native.Instruction.Create(Native.Code.Nopd);
            Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(0x1000, Functions, Read, ReadString), Is.Null, $"changed factory operation {i}");
            factory[i] = saved;
        }
        factory.Insert(8, Call(0xA000));
        Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(0x1000, Functions, Read, ReadString), Is.Null);
        bodies[0x1000] = [Jump(0x1000)];
        Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(0x1000, Functions, Read, ReadString), Is.Null);
    }

    [Test]
    public void EmptyLocalStringsRequireAProvenCapacityBranchAndTheCompleteTakenReturnPath()
    {
        var bytes = Hex("40 53 48 83 ec 40 33 c0 48 89 44 24 20 48 89 44 24 30 48 c7 44 24 38 07 00 00 00 66 89 44 24 20 " +
            "4c 8d 05 00 00 00 00 48 8d 15 00 00 00 00 48 8b 0d 00 00 00 00 e8 00 00 00 00 48 8b c8 e8 00 00 00 00 " +
            "48 8b d8 33 d2 48 8b c8 e8 00 00 00 00 90 48 8b 54 24 38 48 83 fa 08 72 34");
        Relocate(bytes, Factory, 35, Name); Relocate(bytes, Factory, 42, Namespace); Relocate(bytes, Factory, 49, Corlib);
        Relocate(bytes, Factory, 54, ClassFromName); Relocate(bytes, Factory, 62, ObjectNew); Relocate(bytes, Factory, 75, Initialize);
        var prefix = Decode(bytes, Factory).ToList();
        var epilogueAddress = prefix[^1].NearBranchTarget;
        var epilogue = Decode(Hex("48 8b c3 48 83 c4 40 5b c3"), epilogueAddress).ToList();
        IReadOnlyList<Native.Instruction>? Read(ulong address) => address == Factory ? prefix : address == epilogueAddress ? epilogue : null;
        Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(Factory, Functions, Read, ReadString), Is.EqualTo("System.IndexOutOfRangeException"));
        foreach (var body in new[] { prefix, epilogue })
            for (var i = 0; i < body.Count; i++)
            {
                var saved = body[i]; body[i] = saved.Mnemonic == Native.Mnemonic.Nop ? Call(0xA000) : Native.Instruction.Create(Native.Code.Nopd);
                Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(Factory, Functions, Read, ReadString), Is.Null, $"changed local-string operation {i}");
                body[i] = saved;
            }
        var capacity = prefix[5];
        bytes[23] = 8; prefix[5] = Decode(bytes, Factory)[5];
        Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(Factory, Functions, Read, ReadString), Is.Null, "a heap-capacity string may execute cleanup");
        prefix[5] = capacity;
        prefix[15] = Move(Native.Register.RCX, Native.Register.RSP);
        Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(Factory, Functions, Read, ReadString), Is.Null, "the initializer cannot receive the local string's address");
    }

    [Test]
    public void NullThrowWrappersMayInitializeOnlyProvenLocalScratchBeforeAnInputIndependentThrow()
    {
        const ulong scratchAddress = 0xA000;
        var wrapper = Decode(Hex("48 83 ec 38 48 8d 4c 24 20 e8 00 00 00 00 48 8b c8 e8 00 00 00 00 cc"), 0x1000).ToList();
        wrapper[2] = Call(scratchAddress); wrapper[4] = Call(0x1100);
        var scratch = Decode(Hex("33 c0 48 89 01 48 89 41 08 48 8b c1 c3"), scratchAddress).ToList();
        var thrower = ThrowBody(); var factory = FactoryBody();
        IReadOnlyList<Native.Instruction>? Read(ulong address) => address switch
        { 0x1000 => wrapper, 0x1100 => thrower, scratchAddress => scratch, Factory => factory, _ => null };
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.EqualTo("System.IndexOutOfRangeException"));
        foreach (var body in new[] { wrapper, scratch })
            for (var i = 0; i < body.Count; i++)
            {
                var saved = body[i]; body[i] = Native.Instruction.Create(Native.Code.Nopd);
                Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.Null, $"changed scratch operation {i}");
                body[i] = saved;
            }
        thrower[2] = Move(Native.Register.RCX, Native.Register.RDX);
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.Null, "the next call cannot consume the scratch object as its exception");
    }

    [Test]
    public void MessageFactoriesMayUseTheDefaultConstructorOnlyAfterTheCallerProvesAnEmptySpan()
    {
        const ulong scratchAddress = 0xB000, sharedAddress = 0xA000, epilogueAddress = 0xA100;
        var wrapper = Decode(Hex("48 83 ec 38 48 8d 4c 24 20 e8 00 00 00 00 48 8b c8 e8 00 00 00 00 cc"), 0x1000).ToList();
        wrapper[2] = Call(scratchAddress); wrapper[4] = Call(0x1100);
        var scratch = Decode(Hex("33 c0 48 89 01 48 89 41 08 48 8b c1 c3"), scratchAddress).ToList();
        var namedBytes = Hex("4c 8b c9 4c 8d 05 00 00 00 00 48 8b 0d 00 00 00 00 48 8d 15 00 00 00 00 e9 00 00 00 00");
        Relocate(namedBytes, Factory, 6, Name); Relocate(namedBytes, Factory, 13, Corlib);
        Relocate(namedBytes, Factory, 20, Namespace); Relocate(namedBytes, Factory, 25, sharedAddress);
        var named = Decode(namedBytes, Factory).ToList();
        var sharedBytes = Hex("48 89 6c 24 18 57 48 83 ec 20 49 8b f9 e8 00 00 00 00 48 8b c8 e8 00 00 00 00 " +
            "33 d2 48 8b c8 48 8b e8 e8 00 00 00 00 48 83 7f 08 00 0f 86 00 00 00 00");
        Relocate(sharedBytes, sharedAddress, 14, ClassFromName); Relocate(sharedBytes, sharedAddress, 22, ObjectNew);
        Relocate(sharedBytes, sharedAddress, 35, Initialize); Relocate(sharedBytes, sharedAddress, 46, epilogueAddress);
        var shared = Decode(sharedBytes, sharedAddress).ToList();
        var epilogue = Decode(Hex("48 8b c5 48 8b 6c 24 40 48 83 c4 20 5f c3"), epilogueAddress).ToList();
        var thrower = ThrowBody();
        IReadOnlyList<Native.Instruction>? Read(ulong address) => address switch
        { 0x1000 => wrapper, 0x1100 => thrower, Factory => named, sharedAddress => shared, epilogueAddress => epilogue, scratchAddress => scratch, _ => null };
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.EqualTo("System.IndexOutOfRangeException"));
        Assert.That(X86ExceptionHelpers.FindThrownType(0x1100, Functions, Read, ReadString), Is.Null, "an arbitrary incoming message may be nonempty");
        Assert.That(X86ExceptionHelpers.FindDefaultFactoryType(Factory, Functions, Read, ReadString), Is.Null, "do not erase returning factories' message inputs");
        foreach (var body in new[] { wrapper, scratch, named, shared, epilogue })
            for (var i = 0; i < body.Count; i++)
            {
                var saved = body[i]; body[i] = Native.Instruction.Create(Native.Code.Nopd);
                Assert.That(X86ExceptionHelpers.FindThrownType(0x1000, Functions, Read, ReadString), Is.Null, $"changed empty-message operation {i}");
                body[i] = saved;
            }
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    public void MetadataResolutionKeepsFactoriesArgumentsAndNormalSuccessors(bool voidCall, bool usedResult)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        const ulong target = 0x111100000;
        // The old name cache was sufficient to fabricate a new exception or throw.
        app.ThrowHelperNamesByAddress[target] = "NullReferenceException";
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemObjectType);
        var argument = new LocalVariable("message", new Register(null, "rcx"), app.SystemTypes.SystemStringType);
        var call = voidCall ? new Instruction(0, OpCode.CallVoid, Imm(target), argument)
            : new Instruction(0, OpCode.Call, Imm(target), result, argument);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            System.Reflection.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph([call,
                new Instruction(1, OpCode.Return, usedResult ? result : new Immediate(0))]) };
        var operands = call.Operands.ToArray();
        MetadataResolver.ResolveAll(context);
        Assert.That(call.OpCode, Is.EqualTo(voidCall ? OpCode.CallVoid : OpCode.Call));
        Assert.That(call.Operands, Is.EqualTo(operands));
        Assert.That(context.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Return), Is.True);
    }

    [Test]
    public void MessageFactoriesProveWrapperAndExportContracts()
    {
        const ulong fromNameMsg = 0xB000, argNull = 0xC000, wrapper = 0xD000;
        var functions = Functions with
        {
            FromNameMsg = new HashSet<ulong> { fromNameMsg },
            ArgumentNullFactory = new HashSet<ulong> { argNull },
        };
        var body = new List<Native.Instruction>
        {
            Move(Native.Register.R9, Native.Register.RCX),
            Rip(Native.Code.Lea_r64_m, Native.Register.R8, Name),
            Rip(Native.Code.Mov_r64_rm64, Native.Register.RCX, Corlib),
            Rip(Native.Code.Lea_r64_m, Native.Register.RDX, Namespace),
            Jump(fromNameMsg),
        };
        var bodies = new Dictionary<ulong, IReadOnlyList<Native.Instruction>>
        {
            [wrapper] = body,
            [0xD100] = [Jump(wrapper)],
            [0xD200] = [Jump(argNull)],
        };
        IReadOnlyList<Native.Instruction>? Read(ulong address) => bodies.GetValueOrDefault(address);
        Assert.That(X86ExceptionHelpers.FindMessageFactory(wrapper, functions, Read, ReadString),
            Is.EqualTo(new X86ExceptionHelpers.MessageFactory("System.IndexOutOfRangeException", X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage)));
        Assert.That(X86ExceptionHelpers.FindMessageFactory(0xD100, functions, Read, ReadString),
            Is.EqualTo(new X86ExceptionHelpers.MessageFactory("System.IndexOutOfRangeException", X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage)));
        Assert.That(X86ExceptionHelpers.FindMessageFactory(0xD200, functions, Read, ReadString),
            Is.EqualTo(new X86ExceptionHelpers.MessageFactory("System.ArgumentNullException", X86ExceptionHelpers.MessageFactoryKind.ArgumentNullParamName)));

        for (var i = 0; i < body.Count; i++)
        {
            var original = body[i];
            body[i] = Native.Instruction.Create(Native.Code.Nopd);
            Assert.That(X86ExceptionHelpers.FindMessageFactory(wrapper, functions, Read, ReadString), Is.Null, $"mutated instruction {i}");
            body[i] = original;
        }
    }

    [Test]
    public void StringExceptionConstructorsRequireMatchingParameterSemantics()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var missingMethod = app.ResolveContextForType(app.LibCpp2IlContext.ReflectionCache.GetType("MissingMethodException", "System")!)!;
        var argNull = app.ResolveContextForType(app.LibCpp2IlContext.ReflectionCache.GetType("ArgumentNullException", "System")!)!;

        Assert.That(ThrowHelperRecovery.FindStringConstructor(missingMethod, X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage), Is.Not.Null);
        Assert.That(ThrowHelperRecovery.FindStringConstructor(missingMethod, X86ExceptionHelpers.MessageFactoryKind.ArgumentNullParamName), Is.Null);
        Assert.That(ThrowHelperRecovery.FindStringConstructor(argNull, X86ExceptionHelpers.MessageFactoryKind.ArgumentNullParamName), Is.Not.Null);
        Assert.That(ThrowHelperRecovery.FindStringConstructor(argNull, X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage), Is.Null);
    }

    [Test]
    public void MessageFactoryNewExceptionGeneratesAndPreservesMessage()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new Cpp2IL.Core.OutputFormats.AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var missingMethod = app.ResolveContextForType(app.LibCpp2IlContext.ReflectionCache.GetType("MissingMethodException", "System")!)!;
        var ctor = ThrowHelperRecovery.FindStringConstructor(missingMethod, X86ExceptionHelpers.MessageFactoryKind.ExceptionMessage)!;

        var dest = new LocalVariable("ex", new Register(null, "rax"), missingMethod);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "ThrowMissing", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        {
            Locals = [dest],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.NewException, dest, ctor, new StringLiteral("UnityEngine.Application::Quit(System.Int32)")),
                new Instruction(1, OpCode.Throw, dest),
            ]),
        };

        var assembly = new AsmResolver.DotNet.AssemblyDefinition("MsgEx" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new AsmResolver.DotNet.ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new AsmResolver.DotNet.TypeDefinition("Tests", "Runner", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var method = new AsmResolver.DotNet.MethodDefinition("ThrowMissing",
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);

        using var stream = new System.IO.MemoryStream();
        assembly.WriteManifest(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        var ex = Assert.Throws<System.Reflection.TargetInvocationException>(() => loaded.GetType("Tests.Runner")!.GetMethod("ThrowMissing")!.Invoke(null, null));
        Assert.That(ex!.InnerException, Is.InstanceOf<MissingMethodException>());
        Assert.That(ex.InnerException!.Message, Is.EqualTo("UnityEngine.Application::Quit(System.Int32)"));
    }

    private static List<Native.Instruction> FactoryBody() =>
    [
        Native.Instruction.Create(Native.Code.Push_r64, Native.Register.RBX), Sub(0x20), Rip(Native.Code.Mov_r64_rm64, Native.Register.RCX, Corlib),
        Rip(Native.Code.Lea_r64_m, Native.Register.R8, Name), Rip(Native.Code.Lea_r64_m, Native.Register.RDX, Namespace), Call(ClassFromName),
        Move(Native.Register.RCX, Native.Register.RAX), Call(ObjectNew), ZeroEdx(), Move(Native.Register.RCX, Native.Register.RAX),
        Move(Native.Register.RBX, Native.Register.RAX), Call(Initialize), Move(Native.Register.RAX, Native.Register.RBX),
        Native.Instruction.Create(Native.Code.Add_rm64_imm8, Native.Register.RSP, 0x20), Native.Instruction.Create(Native.Code.Pop_r64, Native.Register.RBX), Ret(),
    ];
    private static List<Native.Instruction> ThrowBody() => [Sub(0x28), Call(Factory), Move(Native.Register.RCX, Native.Register.RAX), ZeroEdx(), Call(Raise), Trap()];
    private static string? ReadString(ulong address) => address == Name ? "IndexOutOfRangeException" : address == Namespace ? "System" : null;
    private static Native.Instruction Rip(Native.Code code, Native.Register register, ulong address) =>
        Native.Instruction.Create(code, register, new Native.MemoryOperand(Native.Register.RIP, (long)address, 8));
    private static Native.Instruction Call(ulong address) => Native.Instruction.CreateBranch(Native.Code.Call_rel32_64, address);
    private static Native.Instruction Jump(ulong address) => Native.Instruction.CreateBranch(Native.Code.Jmp_rel32_64, address);
    private static Native.Instruction Sub(int value) => Native.Instruction.Create(Native.Code.Sub_rm64_imm8, Native.Register.RSP, value);
    private static Native.Instruction Move(Native.Register to, Native.Register from) => Native.Instruction.Create(Native.Code.Mov_r64_rm64, to, from);
    private static Native.Instruction ZeroEdx() => Native.Instruction.Create(Native.Code.Xor_rm32_r32, Native.Register.EDX, Native.Register.EDX);
    private static Native.Instruction Ret() => Native.Instruction.Create(Native.Code.Retnq);
    private static Native.Instruction Trap() => Native.Instruction.Create(Native.Code.Int3);
    private static Immediate Imm(ulong value) => new() { Value = unchecked((long)value) };
    private static byte[] Hex(string value) => value.Split(' ').Select(s => Convert.ToByte(s, 16)).ToArray();
    private static void Relocate(byte[] bytes, ulong address, int displacement, ulong target) =>
        BitConverter.GetBytes(unchecked((int)(target - address - (ulong)(displacement + 4)))).CopyTo(bytes, displacement);
    private static IReadOnlyList<Native.Instruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<Native.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode());
        return result;
    }
}
