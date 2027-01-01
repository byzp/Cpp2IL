using System;
using System.Collections.Generic;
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
using Native = Iced.Intel;
using Reflection = System.Reflection;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeSharedCallRecoveryTests
{
    [TestCase("valid", true)]
    [TestCase("type initializer", false)]
    [TestCase("instance alias", false)]
    [TestCase("different parameter", false)]
    [TestCase("different return", false)]
    [TestCase("different entry", false)]
    [TestCase("reads metadata", false)]
    [TestCase("missing argument", false)]
    [TestCase("same array", true)]
    [TestCase("same ranked array", true)]
    [TestCase("same generic", true)]
    [TestCase("different array rank", false)]
    [TestCase("different array element", false)]
    public void StaticAliasesAcrossTypesRequireTheCompleteSameSignatureAndNoInitializers(string mutation, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = Owner(app);
        var alternateOwner = app.AssembliesByName["Assembly-CSharp"].InjectType("Tests", "InternalAlias",
            app.SystemTypes.SystemObjectType, Reflection.TypeAttributes.NotPublic);
        var first = new NativeMethod(owner, 0x1000, "Echo", app.SystemTypes.SystemObjectType, [app.SystemTypes.SystemObjectType]);
        var second = new NativeMethod(alternateOwner, 0x1000, "EchoAlias", first.ReturnType, [app.SystemTypes.SystemObjectType]);
        first.OverrideAttributes = second.OverrideAttributes = Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static;
        var result = new LocalVariable("result", new Register(null, "rax"), first.ReturnType);
        var argument = new LocalVariable("argument", new Register(null, "rcx"), app.SystemTypes.SystemObjectType);
        var call = new Instruction(0, OpCode.Call, new Immediate(0x1000), result, argument, new Immediate(0));
        var caller = new InjectedMethodAnalysisContext(owner, "Call", first.ReturnType, Reflection.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]) };
        var program = Convert.FromHexString("4889c8c3"); // mov rax, rcx; ret: RDX MethodInfo is unused
        switch (mutation)
        {
            case "same array":
            case "same ranked array":
            case "same generic":
            case "different array rank":
            case "different array element":
                TypeAnalysisContext Type(bool alternate) => mutation == "same generic"
                    ? new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!, [app.SystemTypes.SystemObjectType])
                    : mutation == "same ranked array" || mutation == "different array rank" && alternate
                        ? new ArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType, 2)
                        : new SzArrayTypeAnalysisContext(mutation == "different array element" && alternate ? app.SystemTypes.SystemStringType : app.SystemTypes.SystemObjectType);
                first = new NativeMethod(owner, 0x1000, "EchoArray", first.ReturnType, [Type(false)]) { OverrideAttributes = first.OverrideAttributes };
                second = new NativeMethod(alternateOwner, 0x1000, "OtherArray", first.ReturnType, [Type(true)]) { OverrideAttributes = first.OverrideAttributes };
                argument.Type = first.Parameters[0].ParameterType;
                break;
            case "type initializer": alternateOwner.Methods.Add(new InjectedMethodAnalysisContext(alternateOwner, ".cctor", app.SystemTypes.SystemVoidType, Reflection.MethodAttributes.Static, [])); break;
            case "instance alias": second.OverrideAttributes = Reflection.MethodAttributes.Public; break;
            case "different parameter": second = new NativeMethod(alternateOwner, 0x1000, "Other", first.ReturnType, [app.SystemTypes.SystemStringType]) { OverrideAttributes = first.OverrideAttributes }; break;
            case "different return": second = new NativeMethod(alternateOwner, 0x1000, "Other", app.SystemTypes.SystemStringType, [app.SystemTypes.SystemObjectType]) { OverrideAttributes = first.OverrideAttributes }; break;
            case "different entry": second = new NativeMethod(alternateOwner, 0x2000, "Other", first.ReturnType, [app.SystemTypes.SystemObjectType]) { OverrideAttributes = first.OverrideAttributes }; break;
            case "reads metadata": program = Convert.FromHexString("4889d0c3"); break;
            case "missing argument": call.SetOperand(2, new LocalVariable("unknown", new Register(null, "rcx"))); break;
        }
        var before = call.ToString();
        var found = NativeSharedCallRecovery.Find(caller, call, [second, first], Inputs(program, 0x1000));
        Assert.That(found != null, Is.EqualTo(expected));
        Assert.That(call.ToString(), Is.EqualTo(before));
        if (expected)
        {
            Assert.That(found, Is.SameAs(first), "prefer the accessible declaration of the identical native body");
            NativeSharedCallRecovery.Bind(call, found!);
            Assert.That(call.Operands[2], Is.SameAs(argument));
        }
    }

    [TestCase(false, "string")]
    [TestCase(true, "string")]
    [TestCase(false, "array")]
    [TestCase(false, "matrix")]
    [TestCase(false, "generic")]
    public void SharedReferenceDeclarationsKeepIdentityInNativeIlAndUnchangedCSharp(bool rawLayout, string referenceKind)
    {
        RequireNative();
        var program = Convert.FromHexString("4889d0c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<ReferenceCall>(cpu.Address);
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = Owner(app);
        var canonical = new NativeMethod(owner, (ulong)cpu.CodeAddress, "Echo", app.SystemTypes.SystemObjectType, [app.SystemTypes.SystemObjectType]);
        var alternateType = referenceKind switch
        {
            "array" => new SzArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType),
            "matrix" => new ArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType, 2),
            "generic" => new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!,
                [app.SystemTypes.SystemObjectType]),
            _ => app.SystemTypes.SystemStringType,
        };
        var alternate = new NativeMethod(owner, canonical.UnderlyingPointer, "EchoReference", app.SystemTypes.SystemObjectType, [alternateType]);
        var (caller, call) = Caller(owner, canonical.ReturnType, [app.SystemTypes.SystemObjectType]);
        call.SetOperand(0, new Immediate(unchecked((long)canonical.UnderlyingPointer)));
        if (rawLayout)
        {
            call.AddOperands([new Immediate(99), new FloatLiteral(1), new FloatLiteral(2), new FloatLiteral(3), new FloatLiteral(4)]);
            call.NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];
        }
        app.MethodsByAddress[canonical.UnderlyingPointer] = [alternate, canonical];
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, Inputs(program, canonical.UnderlyingPointer)), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(canonical));
        CallArgumentTrimmer.Run(caller);
        var images = Emit(caller, canonical);
        object?[] values = [null, new object(), "same", new string(['s', 'a', 'm', 'e']), new object[] { 1 }, new object[1, 2], new List<object>()];
        foreach (var image in images)
        {
            var type = Reflection.Assembly.Load(image).GetType("Tests.Calls")!;
            var receiver = Activator.CreateInstance(type)!;
            for (var index = 0; index < values.Length; index++)
            {
                var token = index == 0 ? 0 : index * 16;
                Assert.That(native(55, token, 0), Is.EqualTo(token));
                Assert.That(ReferenceEquals(type.GetMethod("Run")!.Invoke(null, [receiver, values[index]]), values[index]), Is.True);
            }
        }
    }

    [Test]
    public void SharedEnumAndDwordDeclarationsKeepEveryInputBitThroughRecompilation()
    {
        RequireNative();
        var program = Convert.FromHexString("4489c0c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<DwordCall>(cpu.Address);
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = Owner(app); var enumeration = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DayOfWeek")!;
        var canonical = new NativeMethod(owner, (ulong)cpu.CodeAddress, "Key", app.SystemTypes.SystemInt32Type,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        var alternate = new NativeMethod(owner, canonical.UnderlyingPointer, "EnumKey", canonical.ReturnType, [app.SystemTypes.SystemObjectType, enumeration]);
        var (caller, call) = Caller(owner, canonical.ReturnType, [app.SystemTypes.SystemObjectType, enumeration]);
        call.SetOperand(0, new Immediate(unchecked((long)canonical.UnderlyingPointer)));
        app.MethodsByAddress[canonical.UnderlyingPointer] = [alternate, canonical];
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, Inputs(program, canonical.UnderlyingPointer)), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(canonical)); CallArgumentTrimmer.Run(caller);
        foreach (var image in Emit(caller, canonical))
        {
            var type = Reflection.Assembly.Load(image).GetType("Tests.Calls")!; var receiver = Activator.CreateInstance(type)!;
            var method = type.GetMethod("Run")!; var enumType = method.GetParameters()[2].ParameterType;
            foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, unchecked((int)0xdeadbeef) })
                Assert.That(method.Invoke(null, [receiver, new object(), Enum.ToObject(enumType, bits)]), Is.EqualTo(native(55, 16, bits, 0)));
        }
    }

    [TestCase("insert")]
    [TestCase("insert block")]
    [TestCase("extract")]
    [TestCase("signed extract")]
    public void ProvenDwordTemporariesKeepTheirBitsThroughSharedCalls(string projection)
    {
        RequireNative();
        var program = Convert.FromHexString("4489c0c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<DwordCall>(cpu.Address);
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = Owner(app); var enumeration = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DayOfWeek")!;
        var canonical = new NativeMethod(owner, (ulong)cpu.CodeAddress, "Key", app.SystemTypes.SystemInt32Type,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        var alternate = new NativeMethod(owner, canonical.UnderlyingPointer, "EnumKey", canonical.ReturnType, [app.SystemTypes.SystemObjectType, enumeration]);
        var (caller, call) = Caller(owner, canonical.ReturnType, [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt64Type]);
        call.SetOperand(0, new Immediate(unchecked((long)canonical.UnderlyingPointer)));
        var projected = new LocalVariable("bits", new Register(null, "bits"), app.SystemTypes.SystemInt64Type);
        var source = call.Operands[4];
        var instruction = projection.StartsWith("insert", StringComparison.Ordinal)
            ? new Instruction(0, OpCode.IntegerInsert, projected, new Immediate(-1), source, new Immediate(32), new Immediate(0))
            : new Instruction(0, OpCode.IntegerExtract, projected, source, new Immediate(32), new Immediate(0), new Immediate(projection == "signed extract" ? 1 : 0));
        call.SetOperand(4, projected); call.Index = projection == "insert block" ? 2 : 1;
        var body = new List<Instruction> { instruction };
        if (projection == "insert block") body.Add(new Instruction(1, OpCode.Jump, call));
        body.Add(call); body.Add(new Instruction(call.Index + 1, OpCode.Return, call.Operands[1]));
        caller.ControlFlowGraph = new ISILControlFlowGraph(body);
        app.MethodsByAddress[canonical.UnderlyingPointer] = [alternate, canonical];
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, Inputs(program, canonical.UnderlyingPointer)), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(canonical));
        IntegerCallArgumentRecovery.Run(caller); CallArgumentTrimmer.Run(caller);
        foreach (var image in Emit(caller, canonical))
        {
            var type = Reflection.Assembly.Load(image).GetType("Tests.Calls")!; var receiver = Activator.CreateInstance(type)!;
            var method = type.GetMethod("Run")!;
            foreach (var bits in new[] { 0L, -1L, long.MinValue, long.MaxValue, 0x1234567889abcdefL, 0x7fffffff80000000L })
                Assert.That(method.Invoke(null, [receiver, new object(), bits]), Is.EqualTo(native(55, 16, unchecked((int)bits), 0)));
        }
    }

    [TestCase(false, "signed")]
    [TestCase(true, "signed")]
    [TestCase(false, "unsigned")]
    [TestCase(true, "unsigned")]
    [TestCase(false, "enum")]
    [TestCase(true, "enum")]
    public void SharedDwordReturnDeclarationsKeepEveryReturnBit(bool rawLayout, string returnKind)
    {
        RequireNative();
        var program = Convert.FromHexString("4489c0c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<DwordCall>(cpu.Address);
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = Owner(app); var enumeration = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DayOfWeek")!;
        var returned = returnKind switch { "unsigned" => app.SystemTypes.SystemUInt32Type, "enum" => enumeration, _ => app.SystemTypes.SystemInt32Type };
        var canonical = new NativeMethod(owner, (ulong)cpu.CodeAddress, "Key", app.SystemTypes.SystemInt32Type,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        var alternate = new NativeMethod(owner, canonical.UnderlyingPointer, "OtherKey",
            returnKind == "signed" ? app.SystemTypes.SystemUInt32Type : returned,
            [app.SystemTypes.SystemStringType, enumeration]);
        var (caller, call) = Caller(owner, returned, [app.SystemTypes.SystemObjectType, enumeration]);
        call.SetOperand(0, new Immediate(unchecked((long)canonical.UnderlyingPointer)));
        if (rawLayout)
        {
            call.AddOperands([new FloatLiteral(1), new FloatLiteral(2), new FloatLiteral(3), new FloatLiteral(4)]);
            call.NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];
        }
        app.MethodsByAddress[canonical.UnderlyingPointer] = [alternate, canonical];
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, Inputs(program, canonical.UnderlyingPointer)), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(canonical)); CallArgumentTrimmer.Run(caller);
        foreach (var image in Emit(caller, canonical))
        {
            var type = Reflection.Assembly.Load(image).GetType("Tests.Calls")!; var receiver = Activator.CreateInstance(type)!;
            var method = type.GetMethod("Run")!; var enumType = method.GetParameters()[2].ParameterType;
            foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, unchecked((int)0xdeadbeef) })
            {
                var actual = unchecked((uint)Convert.ToInt64(method.Invoke(null, [receiver, new object(), Enum.ToObject(enumType, bits)])));
                Assert.That(actual, Is.EqualTo(unchecked((uint)native(55, 16, bits, 0))));
            }
        }
    }

    [TestCase("byte")]
    [TestCase("wide")]
    [TestCase("floating")]
    [TestCase("reference")]
    [TestCase("metadata")]
    [TestCase("owner")]
    [TestCase("pointer")]
    [TestCase("no canonical")]
    [TestCase("hidden result")]
    [TestCase("argument")]
    public void SharedDwordReturnsStillRequireTheNativeSignatureAndMetadataProof(string mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var owner = Owner(app);
        var enumeration = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.DayOfWeek")!;
        var returned = mismatch switch
        {
            "byte" => app.SystemTypes.SystemByteType,
            "wide" => app.SystemTypes.SystemInt64Type,
            "floating" => app.SystemTypes.SystemSingleType,
            "reference" => app.SystemTypes.SystemObjectType,
            "pointer" => app.SystemTypes.SystemIntPtrType,
            _ => enumeration,
        };
        var canonical = new NativeMethod(owner, 0x1000, "Key", mismatch == "no canonical" ? app.SystemTypes.SystemUInt32Type : app.SystemTypes.SystemInt32Type,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        var alternate = new NativeMethod(mismatch == "owner" ? Owner(app) : owner, 0x1000, "OtherKey", returned,
            [app.SystemTypes.SystemStringType, enumeration]);
        var (caller, call) = Caller(owner, canonical.ReturnType, [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        if (mismatch == "hidden result") call.HasNativeReturnBuffer = true;
        if (mismatch == "argument") ((LocalVariable)call.Operands[4]).Type = app.SystemTypes.SystemInt64Type;
        app.MethodsByAddress[0x1000] = [alternate, canonical];
        Assert.That(NativeSharedCallRecovery.Find(caller, call, [alternate, canonical],
            Inputs(Convert.FromHexString(mismatch == "metadata" ? "4489c8c3" : "4489c0c3"), 0x1000)), Is.Null);
        Assert.That(call.Operands[0], Is.TypeOf<Immediate>());
    }

    [TestCase(false)]
    [TestCase(true)]
    public void SharedDwordReturnWideObservationsKeepTheNativeBits(bool unsigned)
    {
        RequireNative(); var program = Convert.FromHexString("4489c0c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<WideDwordCall>(cpu.Address);
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = Owner(app);
        var canonical = new NativeMethod(owner, (ulong)cpu.CodeAddress, "Key", app.SystemTypes.SystemInt32Type,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        var alternate = new NativeMethod(owner, canonical.UnderlyingPointer, "OtherKey", app.SystemTypes.SystemUInt32Type,
            [app.SystemTypes.SystemStringType, app.SystemTypes.SystemInt32Type]);
        var (caller, call) = Caller(owner, unsigned ? app.SystemTypes.SystemUInt64Type : app.SystemTypes.SystemInt64Type,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        call.SetOperand(0, new Immediate(unchecked((long)canonical.UnderlyingPointer)));
        app.MethodsByAddress[canonical.UnderlyingPointer] = [alternate, canonical];
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, Inputs(program, canonical.UnderlyingPointer)), Is.True);
        LocalVariables.ResolveTypesAndFields(caller); CallArgumentTrimmer.Run(caller);
        foreach (var image in Emit(caller, canonical))
        {
            var type = Reflection.Assembly.Load(image).GetType("Tests.Calls")!; var receiver = Activator.CreateInstance(type)!;
            foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
                Assert.That(Convert.ToUInt64(type.GetMethod("Run")!.Invoke(null, [receiver, new object(), bits])),
                    Is.EqualTo(native(55, 16, bits, 0)));
        }
    }

    [TestCase("48b80000000001000000c3")]
    [TestCase("b001c3")]
    [TestCase("e800010000c3")]
    [TestCase("85c97406b800000000c348b80000000001000000c3")]
    [TestCase("b80000000085c97401c3cc")]
    public void MixedDwordReturnsRequireAllNormalReturnsToClearTheHighDword(string program)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var owner = Owner(app);
        var canonical = new NativeMethod(owner, 0x1000, "Key", app.SystemTypes.SystemInt32Type,
            [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        var alternate = new NativeMethod(owner, 0x1000, "OtherKey", app.SystemTypes.SystemUInt32Type,
            [app.SystemTypes.SystemStringType, app.SystemTypes.SystemInt32Type]);
        var (caller, call) = Caller(owner, canonical.ReturnType, [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt32Type]);
        Assert.That(NativeSharedCallRecovery.Find(caller, call, [alternate, canonical], Inputs(Convert.FromHexString(program), 0x1000)), Is.Null);
        Assert.That(call.Operands[0], Is.TypeOf<Immediate>());
    }

    [TestCase("unprojected")]
    [TestCase("width")]
    [TestCase("offset")]
    [TestCase("pointer")]
    [TestCase("multiple definitions")]
    [TestCase("after call")]
    [TestCase("conditional")]
    public void ASharedDwordDeclarationRequiresAUniqueValidIntegerProjection(string mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var owner = Owner(app);
        var canonical = new NativeMethod(owner, 0x1000, "Key", app.SystemTypes.SystemInt32Type, [app.SystemTypes.SystemInt32Type]);
        var alternate = new NativeMethod(owner, 0x1000, "Other", canonical.ReturnType, [app.SystemTypes.SystemUInt32Type]);
        var (caller, call) = Caller(owner, canonical.ReturnType, [app.SystemTypes.SystemInt64Type]);
        var argument = (LocalVariable)call.Operands[3];
        if (mismatch == "pointer") argument.Type = app.SystemTypes.SystemIntPtrType;
        var definition = new Instruction(0, OpCode.IntegerInsert, argument, new Immediate(0), new Immediate(7),
            new Immediate(mismatch == "width" ? 64 : 32), new Immediate(mismatch == "offset" ? 8 : 0));
        var instructions = new List<Instruction>();
        if (mismatch == "conditional") instructions.Add(new Instruction(0, OpCode.ConditionalJump, call, new Immediate(1)));
        if (mismatch != "unprojected" && mismatch != "after call") instructions.Add(definition);
        if (mismatch == "multiple definitions") instructions.Add(new Instruction(1, OpCode.Move, argument, new Immediate(8)));
        instructions.Add(call);
        if (mismatch == "after call") instructions.Add(definition);
        for (var index = 0; index < instructions.Count; index++) instructions[index].Index = index;
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(NativeSharedCallRecovery.Find(caller, call, [canonical, alternate], Inputs(Convert.FromHexString("89d0c3"), 0x1000)), Is.Null);
        Assert.That(call.Operands[0], Is.TypeOf<Immediate>());
    }

    [TestCase("metadata")]
    [TestCase("pointer")]
    [TestCase("unknown")]
    [TestCase("numeric")]
    [TestCase("layout")]
    public void UnprovenInputsOrAReadOfHiddenMetadataCannotChooseACommonReferenceSignature(string mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var owner = Owner(app);
        const ulong address = 0x1000;
        var first = new NativeMethod(owner, address, "Echo", app.SystemTypes.SystemObjectType, [app.SystemTypes.SystemObjectType]);
        var secondType = mismatch == "pointer" ? new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType) : app.SystemTypes.SystemStringType;
        var second = new NativeMethod(owner, address, "Other", first.ReturnType, [secondType]);
        var (caller, call) = Caller(owner, first.ReturnType, [app.SystemTypes.SystemObjectType]); call.SetOperand(0, new Immediate((long)address));
        if (mismatch == "unknown") ((LocalVariable)call.Operands[3]).Type = null;
        if (mismatch == "numeric") call.SetOperand(3, new Immediate(7));
        if (mismatch == "layout") call.NativeArgumentRegisters = ["rdx", "rcx", "r8"];
        var program = Convert.FromHexString(mismatch == "metadata" ? "4c89c0c3" : "4889d0c3");
        app.MethodsByAddress[address] = [first, second];
        Assert.That(NativeSharedCallRecovery.Find(caller, call, [first, second], Inputs(program, address)), Is.Null);
        Assert.That(call.Operands[0], Is.TypeOf<Immediate>());
    }

    [Test]
    public void MatchingManagedSignaturesDoNotMakeAnObservedMethodInfoInterchangeable()
    {
        var app = TestGameLoader.LoadSimple2019Game(); var owner = Owner(app);
        var first = new NativeMethod(owner, 0x1000, "First", app.SystemTypes.SystemObjectType, [app.SystemTypes.SystemObjectType]);
        var second = new NativeMethod(owner, 0x1000, "Second", first.ReturnType, [app.SystemTypes.SystemObjectType]);
        var (caller, call) = Caller(owner, first.ReturnType, [app.SystemTypes.SystemObjectType]);
        app.MethodsByAddress[0x1000] = [first, second];
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, Inputs(Convert.FromHexString("4c89c0c3"), 0x1000)), Is.False);
        Assert.That(call.Operands[0], Is.TypeOf<Immediate>());
    }

    [Test]
    public void ManagedSemanticInputsIncludeTheHiddenMethodInfoSlot()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = app.SystemTypes.SystemObjectType.Methods.First(method => method.Name == "Equals" && !method.IsStatic && method.Parameters.Count == 1);
        Assert.That(method.UnderlyingPointer, Is.Not.Zero);
        app.MethodsByAddress[method.UnderlyingPointer] = [method];
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.RCX), Is.False);
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.RDX), Is.False);
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.R8), Is.False, "MethodInfo is a real semantic input");
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.R9), Is.True);
    }

    [Test]
    public void AManagedStructureReturnKeepsBothItsBufferAndItsMethodInfoInput()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Decimal")!.Methods.First(method => method.IsStatic
            && method.ReturnType.FullName == "System.Decimal" && method.Parameters.Count == 1 && method.UnderlyingPointer != 0);
        app.MethodsByAddress[method.UnderlyingPointer] = [method];
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.RCX), Is.False, "return buffer");
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.RDX), Is.False, "argument");
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.R8), Is.False, "MethodInfo");
        Assert.That(X86RegisterInputs.SemanticCallDoesNotRead(app, method.UnderlyingPointer, Native.Register.R9), Is.True);
    }

    [Test]
    public void SharedBooleanAndSingleIdenticalParametersAndQwordReturnsRecover()
    {
        var app = TestGameLoader.LoadSimple2019Game(); var owner = Owner(app);
        const ulong address = 0x1000;
        var boolType = app.SystemTypes.SystemBooleanType;
        var singleType = app.SystemTypes.SystemSingleType;
        var int64Type = app.SystemTypes.SystemInt64Type;
        var uint64Type = app.SystemTypes.SystemUInt64Type;

        // 1. Identical Boolean parameter with movzx (IntegerExtract 8 -> IntegerInsert 32)
        var bFirst = new NativeMethod(owner, address, "WrapBool", app.SystemTypes.SystemVoidType, [app.SystemTypes.SystemObjectType, boolType]);
        var bSecond = new NativeMethod(owner, address, "WrapBoolStr", app.SystemTypes.SystemVoidType, [app.SystemTypes.SystemStringType, boolType]);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var objArg = new LocalVariable("obj", new Register(null, "rdx"), app.SystemTypes.SystemStringType) { ParameterIndex = 1 };
        var boolParam = new LocalVariable("flag", new Register(null, "r8"), boolType) { ParameterIndex = 2 };
        var ext = new LocalVariable("ext", new Register(null, "ext"), int64Type);
        var ins = new LocalVariable("ins", new Register(null, "r8_1"), int64Type);
        var bCall = new Instruction(2, OpCode.CallVoid, new Immediate((long)address), receiver, objArg, ins);
        var bCaller = new InjectedMethodAnalysisContext(owner, "CallBool", app.SystemTypes.SystemVoidType, Reflection.MethodAttributes.Static, [owner, app.SystemTypes.SystemStringType, boolType])
        {
            ParameterLocals = [receiver, objArg, boolParam],
            Locals = [receiver, objArg, boolParam, ext, ins],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.IntegerExtract, ext, boolParam, new Immediate(8), new Immediate(0), new Immediate(0)),
                new Instruction(1, OpCode.IntegerInsert, ins, new Immediate(0), ext, new Immediate(32), new Immediate(0)),
                bCall, new Instruction(3, OpCode.Return),
            ]),
        };
        var resolvedBool = NativeSharedCallRecovery.Find(bCaller, bCall, [bFirst, bSecond], Inputs(Convert.FromHexString("c3"), address));
        Assert.That(resolvedBool, Is.SameAs(bFirst));

        // 2. Identical Single parameter
        var fFirst = new NativeMethod(owner, address, "WrapFloat", app.SystemTypes.SystemVoidType, [app.SystemTypes.SystemObjectType, singleType]);
        var fSecond = new NativeMethod(owner, address, "WrapFloatStr", app.SystemTypes.SystemVoidType, [app.SystemTypes.SystemStringType, singleType]);
        var fArg = new LocalVariable("f", new Register(null, "xmm2"), singleType) { ParameterIndex = 2 };
        var fCall = new Instruction(0, OpCode.CallVoid, new Immediate((long)address), receiver, objArg, fArg);
        var fCaller = new InjectedMethodAnalysisContext(owner, "CallFloat", app.SystemTypes.SystemVoidType, Reflection.MethodAttributes.Static, [owner, app.SystemTypes.SystemStringType, singleType])
        {
            ParameterLocals = [receiver, objArg, fArg],
            Locals = [receiver, objArg, fArg],
            ControlFlowGraph = new ISILControlFlowGraph([fCall, new Instruction(1, OpCode.Return)]),
        };
        var resolvedFloat = NativeSharedCallRecovery.Find(fCaller, fCall, [fFirst, fSecond], Inputs(Convert.FromHexString("c3"), address));
        Assert.That(resolvedFloat, Is.SameAs(fFirst));

        // 3. Mixed Int64/UInt64 return (IntPtr must still be rejected)
        var qFirst = new NativeMethod(owner, address, "WrapI64", int64Type, [app.SystemTypes.SystemObjectType]);
        var qSecond = new NativeMethod(owner, address, "WrapU64", uint64Type, [app.SystemTypes.SystemStringType]);
        var qPtr = new NativeMethod(owner, address, "WrapPtr", app.SystemTypes.SystemIntPtrType, [app.SystemTypes.SystemStringType]);
        var qRes = new LocalVariable("res", new Register(null, "rax"), int64Type);
        var qCall = new Instruction(0, OpCode.Call, new Immediate((long)address), qRes, receiver, objArg);
        var qCaller = new InjectedMethodAnalysisContext(owner, "CallQword", int64Type, Reflection.MethodAttributes.Static, [owner, app.SystemTypes.SystemStringType])
        {
            ParameterLocals = [receiver, objArg],
            Locals = [receiver, objArg, qRes],
            ControlFlowGraph = new ISILControlFlowGraph([qCall, new Instruction(1, OpCode.Return, qRes)]),
        };
        Assert.That(NativeSharedCallRecovery.Find(qCaller, qCall, [qFirst, qSecond], Inputs(Convert.FromHexString("c3"), address)), Is.SameAs(qFirst));
        Assert.That(NativeSharedCallRecovery.Find(qCaller, qCall, [qFirst, qPtr], Inputs(Convert.FromHexString("c3"), address)), Is.Null,
            "IntPtr cannot merge with Int64");
    }

    [Test]
    public void StackMethodInfoProofEnforcesNonAliasingAndRejectsUnsafeStackReads()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var refMethod = app.SystemTypes.SystemObjectType.Methods.First(m => m.Name == "Equals" && !m.IsStatic && m.Parameters.Count == 1);
        Assert.That(X86StackInputs.IsManagedNonAliasingCallee(refMethod), Is.True);

        var intMethod = app.SystemTypes.SystemInt32Type.Methods.First(m => m.Name == "ToString" && !m.IsStatic && m.Parameters.Count == 0);
        Assert.That(X86StackInputs.IsManagedNonAliasingCallee(intMethod), Is.False);

        Assert.That(X86StackInputs.DoesNotRead(app, refMethod.UnderlyingPointer, 0x20), Is.False);
        Assert.That(X86StackInputs.DoesNotRead(app, refMethod.UnderlyingPointer, 0x29), Is.False);
    }

    private static InjectedTypeAnalysisContext Owner(ApplicationAnalysisContext app)
        => app.AssembliesByName["Assembly-CSharp"].InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, Reflection.TypeAttributes.Public);

    private static (InjectedMethodAnalysisContext Caller, Instruction Call) Caller(TypeAnalysisContext owner, TypeAnalysisContext returned, TypeAnalysisContext[] parameters)
    {
        var context = new InjectedMethodAnalysisContext(owner, "Run", returned, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static,
            new[] { owner }.Concat(parameters).ToArray());
        var result = new LocalVariable("result", new Register(null, "rax"), returned);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var arguments = parameters.Select((type, index) => (IOperand)new LocalVariable("value" + index,
            new Register(null, index == 0 ? "rdx" : "r8"), type) { ParameterIndex = index + 1 }).ToArray();
        var call = new Instruction(0, OpCode.Call, new Immediate(0x1000), result, receiver);
        call.AddOperands(arguments); call.AddOperands([new Immediate(0)]);
        context.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]);
        return (context, call);
    }

    private static byte[][] Emit(InjectedMethodAnalysisContext caller, NativeMethod target)
    {
        var assembly = new AssemblyDefinition("SharedCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("SharedCalls.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        caller.DeclaringType!.PutExtraData("AsmResolverType", owner);
        var constructor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)); owner.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        constructor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var method = new MethodDefinition(target.Name, A.MethodAttributes.Public,
            MethodSignature.CreateInstance(target.ReturnType.ToTypeSignature(), target.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature()).ToArray())); owner.Methods.Add(method);
        target.PutExtraData("AsmResolverMethod", method);
        var parameter = new LocalVariable("value", new Register(null, target.Parameters.Count == 1 ? "rdx" : "r8"), target.ReturnType) { ParameterIndex = target.Parameters.Count - 1 };
        target.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return, parameter)]);
        IlGenerator.GenerateIl(target, method);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(caller.ReturnType.ToTypeSignature(), caller.Parameters.Select(parameter => parameter.ParameterType.ToTypeSignature()).ToArray())); owner.Methods.Add(run);
        IlGenerator.GenerateIl(caller, run);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        return [image, NativeScalarStackStorageTests.Recompile(image)];
    }

    private static X86RegisterInputs Inputs(byte[] program, ulong address)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(program)); decoder.IP = address;
        var map = new Dictionary<ulong, Native.Instruction>();
        while (decoder.IP < address + (ulong)program.Length) { var instruction = decoder.Decode(); map.Add(instruction.IP, instruction); }
        return new X86RegisterInputs(pointer => map.TryGetValue(pointer, out var instruction) ? instruction : null);
    }

    private sealed class NativeMethod(TypeAnalysisContext owner, ulong address, string name, TypeAnalysisContext returned, TypeAnalysisContext[] parameters)
        : InjectedMethodAnalysisContext(owner, name, returned, Reflection.MethodAttributes.Public, parameters)
    {
        public override ulong UnderlyingPointer => address;
    }
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long ReferenceCall(long receiver, long value, long metadata);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int DwordCall(long receiver, long value, int bits, long metadata);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong WideDwordCall(long receiver, long value, int bits, long metadata);
}
