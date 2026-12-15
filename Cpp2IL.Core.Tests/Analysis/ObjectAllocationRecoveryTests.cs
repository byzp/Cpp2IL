using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ObjectAllocationRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void UninitializedAllocationNeverInvokesAnExistingInstanceConstructor(bool parameterless, bool throws)
    {
        var fixture = new Fixture(app, parameterless, throws);
        var context = fixture.Context([fixture.Allocation(), fixture.Return()]);
        foreach (var assembly in fixture.Compile(context, true))
        {
            var first = fixture.Run(assembly, 123)!; var second = fixture.Run(assembly, 456)!;
            Assert.That(first, Is.Not.Null.And.Not.SameAs(second));
            Assert.That(first.GetType().FullName, Is.EqualTo("Tests.Allocated"));
            Assert.That(fixture.Value(first), Is.Zero);
            Assert.That(fixture.Trace(assembly), Is.Zero);
        }
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    public void OnlyAlreadyEvaluatedArgumentsOnALinearPathCanFuse(bool separateBlock, bool throws)
    {
        var fixture = new Fixture(app, false, throws);
        var allocation = fixture.Allocation(); var call = fixture.ConstructorCall(fixture.Parameter);
        var instructions = new List<Instruction> { allocation };
        if (separateBlock) instructions.Add(new Instruction(1, OpCode.Jump, call));
        instructions.Add(call); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, fixture.Owner), Is.SameAs(call));
        foreach (var assembly in fixture.Compile(context, true))
        {
            if (throws)
            {
                var failure = Assert.Throws<TargetInvocationException>(() => fixture.Run(assembly, 51));
                Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("original instance constructor failure"));
            }
            else Assert.That(fixture.Value(fixture.Run(assembly, 51)!), Is.EqualTo(51));
            Assert.That(fixture.Trace(assembly), Is.EqualTo(3));
        }
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [TestCase("effect")]
    [TestCase("late-value")]
    [TestCase("conditional")]
    [TestCase("self")]
    [TestCase("base-constructor")]
    public void UnsafeFusionKeepsAllocationAndConstructorAtTheirOriginalPositions(string kind)
    {
        var fixture = new Fixture(app, false, false, kind == "self");
        var argument = new LocalVariable("argument", new Register(null, "argument"), app.SystemTypes.SystemInt32Type);
        var allocation = fixture.Allocation();
        var call = fixture.ConstructorCall(kind == "self" ? fixture.Object : kind is "effect" or "late-value" ? argument : fixture.Parameter);
        var instructions = new List<Instruction> { allocation };
        if (kind == "effect") instructions.Add(new Instruction(1, OpCode.Call, fixture.Record, argument));
        if (kind == "late-value") instructions.Add(new Instruction(1, OpCode.Move, argument, new Immediate(123)));
        if (kind == "conditional")
        {
            instructions.Add(new Instruction(1, OpCode.ConditionalJump, call, fixture.Parameter));
            instructions.Add(fixture.Return());
        }
        if (kind == "base-constructor")
        {
            var derived = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Derived", fixture.Owner, TypeAttributes.Public);
            var definition = new TypeDefinition("Tests", "Derived", IlAttributes.TypeAttributes.Public, fixture.TargetDefinition);
            fixture.Module.TopLevelTypes.Add(definition); derived.PutExtraData("AsmResolverType", definition);
            allocation.SetOperand(1, derived); fixture.Object.Type = derived;
        }
        instructions.Add(call); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions, argument);
        var allocatedType = ObjectAllocationRecovery.ResolveType(context, allocation);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, allocatedType), Is.Null);
        var assembly = fixture.Compile(context, false).Single();
        if (kind == "conditional")
        {
            Assert.That(fixture.Value(fixture.Run(assembly, 0)!), Is.Zero);
            Assert.That(fixture.Trace(assembly), Is.Zero);
        }
        var result = fixture.Run(assembly, 51)!;
        Assert.That(fixture.Value(result), Is.EqualTo(kind switch { "effect" => 41, "late-value" => 123, "self" => 7, _ => 51 }));
        Assert.That(fixture.Trace(assembly), Is.EqualTo(kind == "effect" ? 23 : 3));
        if (kind == "self") Assert.That(result.GetType().GetField("Parent")!.GetValue(result), Is.SameAs(result));
        if (kind == "base-constructor") Assert.That(result.GetType().FullName, Is.EqualTo("Tests.Derived"));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [TestCase("same-block")]
    [TestCase("prior-block")]
    [TestCase("both-paths")]
    public void PreviouslyProvenClassInitializationKeepsOneTimeEffects(string kind)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation();
        var init = new Instruction(0, OpCode.RunClassConstructor, fixture.Owner);
        var instructions = new List<Instruction>();
        if (kind == "both-paths")
        {
            var other = new Instruction(0, OpCode.RunClassConstructor, fixture.Owner);
            instructions.Add(new Instruction(0, OpCode.ConditionalJump, other, fixture.Parameter));
            instructions.Add(init); instructions.Add(new Instruction(0, OpCode.Jump, allocation)); instructions.Add(other);
        }
        else
        {
            instructions.Add(init);
            if (kind == "prior-block") instructions.Add(new Instruction(0, OpCode.Jump, allocation));
        }
        instructions.Add(allocation); instructions.Add(fixture.Return());
        foreach (var assembly in fixture.Compile(fixture.Context(instructions), true))
        {
            var first = fixture.Run(assembly, 0)!; var second = fixture.Run(assembly, 1)!;
            Assert.That(first, Is.Not.SameAs(second));
            Assert.That(fixture.Value(first), Is.Zero); Assert.That(fixture.Value(second), Is.Zero);
            Assert.That(fixture.Trace(assembly), Is.EqualTo(1));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AnUnprovenClassInitializationPathCannotChangeAllocationOrder(bool onePathInitialized)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation(); var instructions = new List<Instruction>();
        if (onePathInitialized)
        {
            instructions.Add(new Instruction(0, OpCode.ConditionalJump, allocation, fixture.Parameter));
            instructions.Add(new Instruction(0, OpCode.RunClassConstructor, fixture.Owner));
        }
        instructions.Add(allocation); instructions.Add(fixture.Return());
        Assert.That(() => fixture.Compile(fixture.Context(instructions), false),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
    }

    [Test]
    public void MissingConstructorArgumentsNeverBecomeDefaultValues()
    {
        var fixture = new Fixture(app, false, false);
        var call = fixture.ConstructorCall();
        var context = fixture.Context([fixture.Allocation(), call, fixture.Return()]);
        Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>().With.Message.Contains("missing arguments"));
    }

    [Test]
    public void AVoidConstructorResultCannotBecomeADefaultObject()
    {
        var fixture = new Fixture(app, false, false);
        var result = new LocalVariable("voidResult", new Register(null, "voidResult"), app.SystemTypes.SystemObjectType);
        var call = new Instruction(1, OpCode.Call, fixture.Constructor, result, fixture.Object, fixture.Parameter);
        var context = fixture.Context([fixture.Allocation(), call, new Instruction(2, OpCode.Return, result)], result);
        Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>().With.Message.Contains("observed void constructor result"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InitializationProofChecksTheFirstIterationOfALoop(bool initializedBeforeEntry)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation(); var init = new Instruction(0, OpCode.RunClassConstructor, fixture.Owner);
        var instructions = new List<Instruction>();
        if (initializedBeforeEntry) instructions.Add(init);
        instructions.Add(allocation);
        if (!initializedBeforeEntry) instructions.Add(init);
        instructions.Add(new Instruction(0, OpCode.ConditionalJump, allocation, fixture.Parameter)); instructions.Add(fixture.Return());
        var context = fixture.Context(instructions);
        if (!initializedBeforeEntry)
            Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
        else
            foreach (var assembly in fixture.Compile(context, true))
            {
                Assert.That(fixture.Value(fixture.Run(assembly, 0)!), Is.Zero);
                Assert.That(fixture.Value(fixture.Run(assembly, 0)!), Is.Zero);
                Assert.That(fixture.Trace(assembly), Is.EqualTo(1));
            }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ClosedGenericAllocationPreservesItsExactType(bool valueArgument)
    {
        var fixture = new Fixture(app, false, false);
        fixture.Owner.Name = "Allocated`1"; fixture.TargetDefinition.Name = "Allocated`1";
        fixture.Owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, fixture.Owner)); fixture.TargetDefinition.GenericParameters.Add(new GenericParameter("T"));
        // A compiler uses a constructed self type even inside its own generic
        // constructor. An unbound FieldDef receiver cannot be expressed in C#.
        var selfType = new GenericInstanceTypeSignature(fixture.TargetDefinition, false,
            [new GenericParameterSignature(GenericParameterType.Type, 0)]).ToTypeDefOrRef();
        foreach (var method in fixture.TargetDefinition.Methods)
            foreach (var instruction in method.CilMethodBody!.Instructions)
                if (instruction.Operand is FieldDefinition field && field.DeclaringType == fixture.TargetDefinition)
                    instruction.Operand = new MemberReference(selfType, field.Name, new FieldSignature(field.Signature!.FieldType));
        var type = new GenericInstanceTypeAnalysisContext(fixture.Owner, [valueArgument ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemStringType]);
        var allocation = fixture.Allocation(); allocation.SetOperand(1, type); fixture.Object.Type = type;
        foreach (var assembly in fixture.Compile(fixture.Context([allocation, fixture.Return()]), true))
        {
            var result = fixture.Run(assembly, 123)!;
            Assert.That(result.GetType().GetGenericArguments(), Is.EqualTo(new[] { valueArgument ? typeof(int) : typeof(string) }));
            Assert.That(fixture.Value(result), Is.Zero); Assert.That(fixture.Trace(assembly), Is.Zero);
        }
    }

    [TestCase("string")]
    [TestCase("value")]
    [TestCase("array")]
    [TestCase("abstract")]
    [TestCase("dynamic-type")]
    public void AnUnprovenAllocationTypeIsNeverAConstructorOrNullFallback(string kind)
    {
        var fixture = new Fixture(app, false, false);
        var allocation = fixture.Allocation();
        if (kind == "string") allocation.SetOperand(1, app.SystemTypes.SystemStringType);
        if (kind == "value") allocation.SetOperand(1, app.SystemTypes.SystemInt32Type);
        if (kind == "array") allocation.SetOperand(1, new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        if (kind == "abstract") fixture.Owner.Attributes |= TypeAttributes.Abstract;
        if (kind == "dynamic-type") allocation.SetOperand(1, new LocalVariable("dynamicType", new Register(null, "dynamicType"), new RuntimeClassTypeAnalysisContext(fixture.Owner, fixture.Owner.DeclaringAssembly)));
        var context = fixture.Context([allocation, fixture.Return()]);
        Assert.That(() => fixture.Compile(context, false), Throws.TypeOf<DecompilerException>());
    }

    [TestCase(false)]
    [TestCase(true)]
    public void DeepInitializationPathsAreCheckedWithoutRecursiveStackGrowth(bool initialized)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var allocation = fixture.Allocation(); var context = fixture.Context([allocation, fixture.Return()]);
        var cfg = context.ControlFlowGraph!; var destination = cfg.FindBlockByInstruction(allocation)!;
        var previous = cfg.EntryBlock; previous.Successors.Clear(); destination.Predecessors.Clear();
        for (var i = 0; i < 5000; i++)
        {
            var block = new Block { ID = i + 100, BlockType = BlockType.Fall, Instructions = [i == 0 && initialized
                ? new Instruction(i, OpCode.RunClassConstructor, fixture.Owner) : new Instruction(i, OpCode.Nop)] };
            previous.Successors.Add(block); block.Predecessors.Add(previous); cfg.Blocks.Add(block); previous = block;
        }
        previous.Successors.Add(destination); destination.Predecessors.Add(previous);
        if (initialized) Assert.DoesNotThrow(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, fixture.Owner));
        else Assert.That(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, fixture.Owner),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ABaseTypeInitializerAlsoRequiresProof(bool initialized)
    {
        var fixture = new Fixture(app, false, false); fixture.AddClassInitializer();
        var derived = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Derived", fixture.Owner, TypeAttributes.Public);
        var allocation = fixture.Allocation(); allocation.SetOperand(1, derived); fixture.Object.Type = derived;
        var instructions = new List<Instruction>();
        if (initialized) instructions.Add(new Instruction(0, OpCode.RunClassConstructor, fixture.Owner));
        instructions.Add(allocation); instructions.Add(fixture.Return()); var context = fixture.Context(instructions);
        if (initialized) Assert.DoesNotThrow(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, derived));
        else Assert.That(() => ObjectAllocationRecovery.RequireInitializedHierarchy(context, allocation, derived),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("initialization order is not proven"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AReferenceConstructorCannotWriteBeforeAnInterveningLocalCopy(bool copyBeforeConstructor)
    {
        var fixture = new Fixture(app, false, false); fixture.UseReferenceConstructor();
        var copy = new LocalVariable("copy", new Register(null, "copy"), app.SystemTypes.SystemInt32Type);
        var allocation = fixture.Allocation(); var call = fixture.ConstructorCall(new AddressOf(fixture.Parameter));
        var instructions = new List<Instruction> { allocation };
        if (copyBeforeConstructor) instructions.Add(new Instruction(0, OpCode.Move, copy, fixture.Parameter));
        instructions.Add(call);
        if (copyBeforeConstructor)
        {
            var field = new InjectedFieldAnalysisContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, fixture.Owner);
            field.PutExtraData("AsmResolverField", fixture.TargetDefinition.Fields.Single(f => f.Name == "Value"));
            instructions.Add(new Instruction(0, OpCode.Move, new FieldReference(field, fixture.Object, 0), copy));
        }
        instructions.Add(fixture.Return()); var context = fixture.Context(instructions, copy);
        Assert.That(ObjectAllocationRecovery.FindConstructorCall(context, allocation, fixture.Owner), copyBeforeConstructor ? Is.Null : Is.SameAs(call));
        foreach (var assembly in fixture.Compile(context, !copyBeforeConstructor))
        {
            Assert.That(fixture.Value(fixture.Run(assembly, 51)!), Is.EqualTo(copyBeforeConstructor ? 51 : 7));
            Assert.That(fixture.Trace(assembly), Is.EqualTo(3));
        }
    }

    private sealed class Fixture
    {
        private readonly ApplicationAnalysisContext app;
        private readonly AssemblyDefinition assembly;
        public readonly ModuleDefinition Module;
        public readonly TypeDefinition TargetDefinition;
        public readonly TypeAnalysisContext Owner;
        public readonly MethodAnalysisContext Constructor;
        public readonly MethodAnalysisContext Record;
        public readonly LocalVariable Object;
        public readonly LocalVariable Parameter;
        private readonly FieldDefinition trace;
        private readonly bool parameterless;

        public Fixture(ApplicationAnalysisContext app, bool parameterless, bool throws, bool self = false)
        {
            this.app = app; this.parameterless = parameterless;
            Owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Allocated", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Object = new LocalVariable("instance", new Register(null, "instance"), Owner);
            Parameter = new LocalVariable("value", new Register(null, "value"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 0 };
            assembly = new AssemblyDefinition("Allocation" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            Module = new ModuleDefinition("Allocation.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(Module);
            TargetDefinition = new TypeDefinition("Tests", "Allocated", IlAttributes.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type);
            Module.TopLevelTypes.Add(TargetDefinition); Owner.PutExtraData("AsmResolverType", TargetDefinition);
            var effects = new TypeDefinition("Tests", "Effects", IlAttributes.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type); Module.TopLevelTypes.Add(effects);
            trace = new FieldDefinition("Trace", IlAttributes.FieldAttributes.Public | IlAttributes.FieldAttributes.Static, Module.CorLibTypeFactory.Int32); effects.Fields.Add(trace);
            var value = new FieldDefinition("Value", IlAttributes.FieldAttributes.Public, Module.CorLibTypeFactory.Int32); TargetDefinition.Fields.Add(value);
            var parent = new FieldDefinition("Parent", IlAttributes.FieldAttributes.Public, Module.CorLibTypeFactory.Object); TargetDefinition.Fields.Add(parent);
            Constructor = new InjectedMethodAnalysisContext(Owner, ".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public,
                parameterless ? [] : [self ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemInt32Type]);
            Owner.Methods.Add(Constructor);
            var ctor = new MethodDefinition(".ctor", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName,
                MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void, parameterless ? [] : [self ? Module.CorLibTypeFactory.Object : Module.CorLibTypeFactory.Int32]));
            TargetDefinition.Methods.Add(ctor); Constructor.PutExtraData("AsmResolverMethod", ctor); ctor.CilMethodBody = new CilMethodBody();
            var il = ctor.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, Module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void)));
            TraceEvent(il, 3);
            il.Add(CilOpCodes.Ldarg_0);
            if (parameterless || self) il.Add(CilOpCodes.Ldc_I4, 7); else il.Add(CilOpCodes.Ldarg_1);
            il.Add(CilOpCodes.Stfld, value);
            if (self) { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, parent); }
            if (throws)
            {
                var failure = Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                    .CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void, [Module.CorLibTypeFactory.String]));
                il.Add(CilOpCodes.Ldstr, "original instance constructor failure"); il.Add(CilOpCodes.Newobj, failure); il.Add(CilOpCodes.Throw);
            }
            else il.Add(CilOpCodes.Ret);
            Record = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Record", app.SystemTypes.SystemInt32Type,
                MethodAttributes.Public | MethodAttributes.Static, []);
            var record = new MethodDefinition("Record", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static, MethodSignature.CreateStatic(Module.CorLibTypeFactory.Int32));
            effects.Methods.Add(record); Record.PutExtraData("AsmResolverMethod", record); record.CilMethodBody = new CilMethodBody();
            TraceEvent(record.CilMethodBody.Instructions, 2); record.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 41); record.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }

        public void AddClassInitializer()
        {
            Owner.Methods.Add(new InjectedMethodAnalysisContext(Owner, ".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Private | MethodAttributes.Static, []));
            var initializer = new MethodDefinition(".cctor", IlAttributes.MethodAttributes.Private | IlAttributes.MethodAttributes.Static
                | IlAttributes.MethodAttributes.SpecialName | IlAttributes.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateStatic(Module.CorLibTypeFactory.Void));
            TargetDefinition.Methods.Add(initializer); initializer.CilMethodBody = new CilMethodBody();
            TraceEvent(initializer.CilMethodBody.Instructions, 1); initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }

        public void UseReferenceConstructor()
        {
            Constructor.Parameters[0].ParameterType = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
            var ctor = TargetDefinition.Methods.Single(m => m.Name == ".ctor");
            ctor.Signature!.ParameterTypes[0] = Module.CorLibTypeFactory.Int32.MakeByReferenceType();
            var il = ctor.CilMethodBody!.Instructions; il.Clear();
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, Module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(Module.CorLibTypeFactory.Void)));
            TraceEvent(il, 3); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldc_I4, 123); il.Add(CilOpCodes.Stind_I4);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4, 7); il.Add(CilOpCodes.Stfld, TargetDefinition.Fields.Single(f => f.Name == "Value")); il.Add(CilOpCodes.Ret);
        }

        private void TraceEvent(CilInstructionCollection il, int digit)
        {
            il.Add(CilOpCodes.Ldsfld, trace); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul);
            il.Add(CilOpCodes.Ldc_I4, digit); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, trace);
        }

        public Instruction Allocation() => new(0, OpCode.Newobj, Object, Owner);
        public Instruction Return() => new(0, OpCode.Return, Object);
        public Instruction ConstructorCall(params IOperand[] arguments) => new(0, OpCode.CallVoid, new List<IOperand> { Constructor, Object }.Concat(arguments).ToList());
        public MethodAnalysisContext Context(List<Instruction> instructions, params LocalVariable[] extra)
        {
            for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
            return new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
                [app.SystemTypes.SystemInt32Type]) { Locals = new[] { Object, Parameter }.Concat(extra).ToList(), ParameterLocals = [Parameter],
                ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        }
        public int Value(object instance) => (int)instance.GetType().GetField("Value")!.GetValue(instance)!;
        public int Trace(Assembly loaded) => (int)loaded.GetType("Tests.Effects")!.GetField("Trace")!.GetValue(null)!;
        public object? Run(Assembly loaded, int value) => loaded.GetType("Tests.Caller")!.GetMethod("Run")!.Invoke(null, [value]);

        public Assembly[] Compile(MethodAnalysisContext context, bool csharp)
        {
            var caller = new TypeDefinition("Tests", "Caller", IlAttributes.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type); Module.TopLevelTypes.Add(caller);
            var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                MethodSignature.CreateStatic(Module.CorLibTypeFactory.Object, [Module.CorLibTypeFactory.Int32])); caller.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            using var stream = new MemoryStream(); assembly.WriteManifest(stream); var bytes = stream.ToArray();
            var direct = Assembly.Load(bytes);
            if (!csharp) return [direct];
            var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            var resolver = new UniversalAssemblyResolver("Allocation.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
            using var pe = new PEFile("Allocation.dll", new MemoryStream(bytes));
            var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
            var compilation = CSharpCompilation.Create("AllocationSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
                new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Runtime.Serialization.Formatters.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var output = new MemoryStream(); var emit = compilation.Emit(output);
            Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
            return [direct, Assembly.Load(output.ToArray())];
        }
    }
}
