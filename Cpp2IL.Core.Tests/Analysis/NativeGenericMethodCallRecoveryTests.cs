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
using LibCpp2IL;
using R = System.Reflection;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeGenericMethodCallRecoveryTests
{
    private static readonly string[] Raw = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];

    [TestCase(false)]
    [TestCase(true)]
    public void CachedOriginsStillRequireDominanceAndDefinitionBeforeTheUse(bool negativeFirst)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemObjectType, R.MethodAttributes.Static, []);
        var token = new RuntimeMethodInfoAnalysisContext(target, target.CustomAttributeAssembly);
        var first = new LocalVariable("first", new Register(null, "first"));
        var second = new LocalVariable("second", new Register(null, "second"));
        var before = new Instruction(0, OpCode.Nop);
        var definition = new Instruction(1, OpCode.Move, first, token);
        var positive = new Instruction(2, OpCode.Nop);
        var invalidCopy = new Instruction(3, OpCode.Move, second, first);
        var negative = new Instruction(4, OpCode.Nop);
        var mergeUse = new Instruction(5, OpCode.Nop);
        var cfg = new ISILControlFlowGraph([]);
        var left = new Block { ID = 2, Instructions = [before, definition, positive] };
        var right = new Block { ID = 3, Instructions = [invalidCopy, negative] };
        var merge = new Block { ID = 4, Instructions = [mergeUse] };
        cfg.Blocks.AddRange([left, right, merge]);
        Edge(cfg.EntryBlock, left); Edge(cfg.EntryBlock, right); Edge(left, merge); Edge(right, merge); Edge(merge, cfg.ExitBlock);
        var homes = cfg.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var proof = new NativeGenericMethodCallRecovery.MethodInfoOrigins(MetadataValueProof.Definitions(cfg.Instructions), homes, new DominatorInfo(cfg));
        if (negativeFirst) Assert.That(proof.Resolve(second, negative), Is.Null);
        Assert.That(proof.Resolve(first, positive), Is.SameAs(token));
        Assert.That(proof.Resolve(first, negative), Is.Null);
        Assert.That(proof.Resolve(second, negative), Is.Null);
        Assert.That(proof.Resolve(first, before), Is.Null);
        Assert.That(proof.Resolve(first, mergeUse), Is.Null);
        Assert.That(proof.Resolve(first, positive), Is.SameAs(token), "rejected uses must not poison valid cached definitions");

        static void Edge(Block source, Block destination) { source.Successors.Add(destination); destination.Predecessors.Add(source); }
    }

    [Test]
    public void LongRepeatedCopyChainsShareTheirProvenMethodInfoOrigin()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", app.SystemTypes.SystemObjectType, R.MethodAttributes.Static, []);
        var token = new RuntimeMethodInfoAnalysisContext(target, target.CustomAttributeAssembly);
        var locals = Enumerable.Range(0, 5000).Select(index => new LocalVariable("copy" + index, new Register(null, "copy" + index))).ToArray();
        var instructions = locals.Select((local, index) => new Instruction(index, OpCode.Move, local, index == 0 ? token : (IOperand)locals[index - 1])).ToList();
        var use = new Instruction(5000, OpCode.Nop); instructions.Add(use);
        var cfg = new ISILControlFlowGraph(instructions);
        var homes = cfg.Blocks.SelectMany(block => block.Instructions.Select(instruction => (instruction, block)))
            .ToDictionary(pair => pair.instruction, pair => pair.block);
        var proof = new NativeGenericMethodCallRecovery.MethodInfoOrigins(MetadataValueProof.Definitions(cfg.Instructions), homes, new DominatorInfo(cfg));
        Assert.That(proof.Resolve(locals[^1], use), Is.SameAs(token));
        foreach (var local in locals) Assert.That(proof.Resolve(local, use), Is.SameAs(token));
    }

    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    public void ActualGenericTypesAndPhysicalArgumentsKeepNativeEffectsInIlAndUnchangedCSharp(bool stack, bool copied, bool dword)
    {
        RequireNative();
        var (app, definition, entries) = Fixture(stack, dword);
        using var body = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(stack
            ? "4C8B542428F2480F2CC04801D04C01C84903421041894010498B4018C3"
            : dword ? "418B4010014A10014210488B4218C3" : "8B4210014110488B4118C3"));
        foreach (var entry in entries) entry.MethodRef!.GenericVariantPtr = (ulong)body.CodeAddress;
        app.MethodsByAddress[(ulong)body.CodeAddress] = [entries[0]];
        using var dispatch = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(stack
            ? "4989CA4883EC38F2410F1002498B52084D8B42104D8B4A184D8B5A204C895C242041FF52284883C438C3"
            : dword ? "4989CA498B0A498B52084D8B4210498B4218FFE0" : "488B4110488B5108488B09FFE0"));
        var assembly = new AssemblyDefinition("GenericDirect" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("GenericDirect.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var helper = new TypeDefinition("System.Runtime.CompilerServices", "JitHelpers", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        var effects = new TypeDefinition("Tests", "Effects", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(calls); module.TopLevelTypes.Add(effects); module.TopLevelTypes.Add(helper);
        definition.DeclaringType!.PutExtraData("AsmResolverType", helper);
        AddConstructor(module, effects);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        var value = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Object);
        effects.Fields.Add(count); effects.Fields.Add(value);
        var markers = new[] { Marker(app, "First"), Marker(app, "Second") };
        foreach (var marker in markers)
        {
            var type = new TypeDefinition("Tests", marker.Name, A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(type); AddConstructor(module, type); marker.PutExtraData("AsmResolverType", type);
        }
        var parameters = stack ? new TypeSignature[] { module.CorLibTypeFactory.Double, module.CorLibTypeFactory.Int64,
            module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Int64 } : dword ? [module.CorLibTypeFactory.UInt32, module.CorLibTypeFactory.Object]
            : [module.CorLibTypeFactory.Object];
        var callerParameters = dword ? new TypeSignature[] { module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Object } : parameters;
        var genericType = new GenericParameterSignature(GenericParameterType.Method, 0);
        var echo = new MethodDefinition("UnsafeCast", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(genericType, 1, parameters)); echo.GenericParameters.Add(new GenericParameter("T")); helper.Methods.Add(echo);
        definition.PutExtraData("AsmResolverMethod", echo); echo.CilMethodBody = new CilMethodBody();
        var il = echo.CilMethodBody.Instructions;
        void LoadEffects() { il.Add(stack ? CilOpCodes.Ldarg_2 : dword ? CilOpCodes.Ldarg_1 : CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Castclass, effects); }
        LoadEffects();
        if (stack)
        {
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Conv_I8); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Add);
        }
        else
        {
            LoadEffects(); il.Add(CilOpCodes.Ldfld, count); il.Add(CilOpCodes.Conv_I8);
            if (dword) { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Conv_U8); il.Add(CilOpCodes.Add); }
        }
        il.Add(CilOpCodes.Ldtoken, genericType.ToTypeDefOrRef());
        var runtimeType = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type");
        var fromHandle = runtimeType.CreateMemberReference("GetTypeFromHandle", MethodSignature.CreateStatic(runtimeType.ToTypeSignature(false),
            [module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
        il.Add(CilOpCodes.Call, fromHandle); il.Add(CilOpCodes.Ldtoken, markers[0].GetExtraData<TypeDefinition>("AsmResolverType")!);
        il.Add(CilOpCodes.Call, fromHandle); il.Add(CilOpCodes.Ceq);
        var alternate = new CilInstruction(CilOpCodes.Ldc_I8, 2L); var add = new CilInstruction(CilOpCodes.Add);
        il.Add(CilOpCodes.Brfalse, alternate.CreateLabel()); il.Add(CilOpCodes.Ldc_I8, 1L); il.Add(CilOpCodes.Br, add.CreateLabel());
        il.Add(alternate); il.Add(add); il.Add(CilOpCodes.Conv_I4); il.Add(CilOpCodes.Stfld, count);
        LoadEffects(); il.Add(CilOpCodes.Ldfld, value); il.Add(CilOpCodes.Unbox_Any, genericType.ToTypeDefOrRef()); il.Add(CilOpCodes.Ret);
        foreach (var marker in markers)
        {
            var actual = new ConcreteGenericMethodAnalysisContext(definition, [], [marker]);
            var (caller, call) = Caller(app, actual, (ulong)body.CodeAddress, stack, copied, dword);
            MetadataResolver.ResolveAll(caller);
            Assert.That(call.Operands[0], Is.TypeOf<Immediate>(), "a unique native registration must not bind its canonical managed types");
            CallArgumentTrimmer.Run(caller); DeadCodeEliminator.Run(caller);
            Assert.That(call.Operands.Count, Is.EqualTo(2 + 8 + (stack ? 1 : 0)), "actual metadata must remain live until the complete layout is proven");
            LocalVariables.ResolveTypesAndFields(caller);
            Assert.That(call.Operands[0], Is.TypeOf<ConcreteGenericMethodAnalysisContext>());
            var target = (ConcreteGenericMethodAnalysisContext)call.Operands[0];
            Assert.That(target.MethodGenericParameters[0], Is.SameAs(marker)); Assert.That(target.ReturnType, Is.SameAs(marker));
            Assert.That(target.UnderlyingPointer, Is.EqualTo((ulong)body.CodeAddress));
            Assert.That(target.NativeBodyRegistration, Is.SameAs(entries[0].MethodRef));
            Assert.That(call.NativeStackArgumentOffsets, Is.Null);
            CallArgumentTrimmer.Run(caller); IntegerCallArgumentRecovery.Run(caller); DeadCodeEliminator.Run(caller);
            if (dword) Assert.That(caller.ControlFlowGraph!.Instructions.Any(instruction => instruction.OpCode == OpCode.IntegerInsert), Is.False,
                "the unavailable old class pointer must not participate in the proven dword argument");
            var run = new MethodDefinition("Run" + marker.Name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Object, callerParameters)); calls.Methods.Add(run);
            IlGenerator.GenerateIl(caller, run);
            Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        using var output = new MemoryStream(); assembly.WriteManifest(output); var image = output.ToArray();
        var native = Marshal.GetDelegateForFunctionPointer<NativeDispatch>(dispatch.Address);
        long* metadata = stackalloc long[3]; long* storage = stackalloc long[4]; long* arguments = stackalloc long[6];
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = R.Assembly.Load(bytes); var effectsType = loaded.GetType("Tests.Effects")!;
            var countField = effectsType.GetField("Count")!; var valueField = effectsType.GetField("Value")!;
            for (var index = 0; index < markers.Length; index++)
            {
                var run = loaded.GetType("Tests.Calls")!.GetMethod("Run" + markers[index].Name)!;
                var state = Activator.CreateInstance(effectsType)!;
                var original = Activator.CreateInstance(loaded.GetType("Tests." + markers[index].Name)!)!;
                var handle = GCHandle.Alloc(original);
                try
                {
                    var token = GCHandle.ToIntPtr(handle).ToInt64();
                    metadata[0] = (long)body.CodeAddress; metadata[1] = metadata[0]; metadata[2] = index + 1;
                    foreach (var number in stack ? new[] { -7.9, 0, 1.9, 13 } : new[] { 0.0 })
                    foreach (var integer in stack || dword ? new[] { long.MinValue, -1L, 0, long.MaxValue, 0x1122334400000001L } : new[] { 0L })
                    {
                        countField.SetValue(state, 5); valueField.SetValue(state, original); storage[2] = 5; storage[3] = token;
                        if (stack) { arguments[0] = BitConverter.DoubleToInt64Bits(number); arguments[1] = integer; arguments[2] = (long)storage;
                            arguments[3] = 17; arguments[4] = (long)metadata; arguments[5] = (long)body.CodeAddress; }
                        else if (dword) { arguments[0] = integer; arguments[1] = (long)storage; arguments[2] = (long)metadata; arguments[3] = (long)body.CodeAddress; }
                        else { arguments[0] = (long)storage; arguments[1] = (long)metadata; arguments[2] = (long)body.CodeAddress; }
                        Assert.That(native(arguments), Is.EqualTo(token));
                        Assert.That(run.Invoke(null, stack ? [number, integer, state, 17L] : dword ? [integer, state] : [state]), Is.SameAs(original));
                        Assert.That(countField.GetValue(state), Is.EqualTo(*(int*)(storage + 2)), "actual types and every physical argument select the original effects");
                    }
                    countField.SetValue(state, 5); valueField.SetValue(state, "wrong actual type");
                    var failure = Assert.Throws<R.TargetInvocationException>(() => run.Invoke(null, stack ? [0.0, 0L, state, 0L] : dword ? [0L, state] : [state]));
                    Assert.That(failure!.InnerException, Is.TypeOf<InvalidCastException>());
                    Assert.That(countField.GetValue(state), Is.EqualTo((stack ? 0 : 5) + index + 1), "effects before the cast must survive");
                }
                finally { handle.Free(); }
            }
        }
    }

    [TestCase("missing metadata")]
    [TestCase("type only")]
    [TestCase("wrong address")]
    [TestCase("zero address")]
    [TestCase("wrong register")]
    [TestCase("wrong parameter")]
    [TestCase("wrong return")]
    [TestCase("missing stack")]
    [TestCase("wrong stack")]
    [TestCase("adjustor")]
    [TestCase("zero registration")]
    [TestCase("conflicting registration")]
    [TestCase("incomplete registration")]
    [TestCase("metadata store")]
    [TestCase("atomic metadata store")]
    [TestCase("arithmetic metadata store")]
    [TestCase("non-dominating metadata")]
    [TestCase("virtual call")]
    [TestCase("return buffer")]
    public void UnprovenGenericCallsKeepAllOperandsAndMetadata(string mismatch)
    {
        var stack = mismatch is "missing stack" or "wrong stack";
        var (app, definition, entries) = Fixture(stack);
        foreach (var entry in entries) entry.MethodRef!.GenericVariantPtr = 0x1000;
        var actual = new ConcreteGenericMethodAnalysisContext(definition, [], [Marker(app, "Actual")]);
        var (caller, call) = Caller(app, actual, 0x1000, stack, true);
        var cfg = caller.ControlFlowGraph!;
        switch (mismatch)
        {
            case "missing metadata": call.SetOperand(3, new Immediate(0)); break;
            case "type only": cfg.Instructions.Single(i => i.Index == 1).OpCode = OpCode.UnknownValue; break;
            case "wrong address": call.SetOperand(0, new Immediate(0x2000)); break;
            case "zero address": call.SetOperand(0, new Immediate(0)); break;
            case "wrong register": call.NativeArgumentRegisters![0] = "rdx"; break;
            case "wrong parameter": call.SetOperand(2, new FloatLiteral(1)); break;
            case "wrong return": ((LocalVariable)call.Operands[1]).Register = new Register(null, "xmm0"); break;
            case "missing stack": call.RemoveOperandAt(call.Operands.Count - 1); call.NativeStackArgumentOffsets = null; break;
            case "wrong stack": call.NativeStackArgumentOffsets = [0x28]; break;
            case "adjustor": foreach (var entry in entries) entry.MethodRef!.AdjustorThunkPtr = 1; break;
            case "zero registration": foreach (var entry in entries) entry.MethodRef!.GenericVariantPtr = 0; break;
            case "incomplete registration": app.ConcreteGenericMethodsByRef.Remove(entries[0].MethodRef!); break;
            case "conflicting registration":
                var index = app.Metadata.genericMethodTables.First(table => ReferenceEquals(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), entries[0].MethodRef)).GenericMethodIndex;
                var conflict = new Cpp2IlMethodRef(app.Metadata.GetMethodSpec(index)) { GenericVariantPtr = 0x2000 };
                app.Binary.ConcreteGenericMethods[definition.Definition!].Add(conflict);
                app.ConcreteGenericMethodsByRef.Add(conflict, new ConcreteGenericMethodAnalysisContext(conflict, app)); break;
            case "metadata store":
                cfg.FindBlockByInstruction(call)!.Instructions.Insert(0, new Instruction(-1, OpCode.Move,
                    new MemoryOperand(new RuntimeMethodInfoAnalysisContext(actual, actual.CustomAttributeAssembly), addend: 0x38) { WidthBits = 64 }, new Immediate(0))); break;
            case "atomic metadata store":
                cfg.FindBlockByInstruction(call)!.Instructions.Insert(0, new Instruction(-1, OpCode.AtomicOr,
                    new LocalVariable("bits", new Register(null, "bits")), new MemoryOperand(new RuntimeMethodInfoAnalysisContext(actual, actual.CustomAttributeAssembly),
                        addend: 0x38) { WidthBits = 64 }, new Immediate(1), new Immediate(64))); break;
            case "arithmetic metadata store":
                var memory = new MemoryOperand(new RuntimeMethodInfoAnalysisContext(actual, actual.CustomAttributeAssembly), addend: 0x38) { WidthBits = 64 };
                cfg.FindBlockByInstruction(call)!.Instructions.Insert(0, new Instruction(-1, OpCode.Add, memory, memory, new Immediate(1))); break;
            case "non-dominating metadata":
                var body = cfg.Instructions.ToList(); body.Insert(1, new Instruction(0, OpCode.ConditionalJump, call, caller.ParameterLocals[0]));
                caller.ControlFlowGraph = new ISILControlFlowGraph(body); break;
            case "virtual call": call.IsVirtualCall = true; break;
            case "return buffer": call.HasNativeReturnBuffer = true; break;
        }
        var before = call.Operands.ToArray(); var identities = call.NativeArgumentRegisters; var offsets = call.NativeStackArgumentOffsets;
        Assert.That(NativeGenericMethodCallRecovery.Run(caller), Is.False);
        Assert.That(call.Operands, Is.EqualTo(before)); Assert.That(call.NativeArgumentRegisters, Is.SameAs(identities));
        Assert.That(call.NativeStackArgumentOffsets, Is.SameAs(offsets));
    }

    [Test]
    public void GenericNativeLiftingPreservesEveryPhysicalSlotBeforeSsa()
    {
        var (app, _, entries) = Fixture(false);
        app.MethodsByAddress[0x1000] = [entries[0]];
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            R.MethodAttributes.Static, []);
        var call = Iced.Intel.Instruction.CreateBranch(Iced.Intel.Code.Call_rel32_64, 0x1000); call.IP = 0x2000;
        var ret = Iced.Intel.Instruction.Create(Iced.Intel.Code.Retnq); ret.IP = 0x2005;
        var converted = new X86InstructionSet().ConvertMethodInstructions(caller, new List<Iced.Intel.Instruction> { call, ret });
        var lifted = converted.Single(i => i.OpCode == OpCode.Call);
        Assert.That(lifted.Operands.Count, Is.EqualTo(10)); Assert.That(lifted.NativeArgumentRegisters, Is.EqualTo(Raw));
        Assert.That(lifted.Operands.Skip(2).Cast<Register>().Select(register => register.Name), Is.EqualTo(Raw));
        Assert.That(lifted.HasNativeReturnBuffer, Is.False);
    }

    [Test]
    public void ASeparatelyObservedActualMethodInfoRemainsLiveAfterBinding()
    {
        var (app, definition, entries) = Fixture(false);
        foreach (var entry in entries) entry.MethodRef!.GenericVariantPtr = 0x1000;
        var actual = new ConcreteGenericMethodAnalysisContext(definition, [], [Marker(app, "Actual")]);
        var (caller, call) = Caller(app, actual, 0x1000, false, true);
        var metadata = caller.ControlFlowGraph!.Instructions.Single(i => i.Index == 1);
        var observation = new Instruction(3, OpCode.Move, new LocalVariable("observed", new Register(null, "observed")),
            new MemoryOperand(metadata.Destination!, addend: 0x38) { WidthBits = 64 });
        caller.ControlFlowGraph.FindBlockByInstruction(call)!.Instructions.Add(observation);
        Assert.That(NativeGenericMethodCallRecovery.Run(caller), Is.True);
        CallArgumentTrimmer.Run(caller); DeadCodeEliminator.Run(caller);
        Assert.That(metadata.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(observation.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(call.Operands.Count, Is.EqualTo(3));
    }

    [Test]
    public void AnExactRegisteredGenericCallRetainsItsCanonicalManagedContext()
    {
        var (app, _, entries) = Fixture(false);
        foreach (var entry in entries) entry.MethodRef!.GenericVariantPtr = 0x1000;
        var (caller, call) = Caller(app, entries[0], 0x1000, false, false);
        Assert.That(NativeGenericMethodCallRecovery.Run(caller), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(entries[0]));
        Assert.That(entries[0].NativeBodyRegistration, Is.Null);
    }

    private static (ApplicationAnalysisContext App, MethodAnalysisContext Definition, ConcreteGenericMethodAnalysisContext[] Entries) Fixture(bool stack, bool dword = false)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var entry = app.ConcreteGenericMethodsByRef.Values.First(method => method.Name == "UnsafeCast" && method.IsStatic
            && method.DeclaringType!.FullName == "System.Runtime.CompilerServices.JitHelpers" && method.MethodGenericParameters.Count == 1
            && ReferenceEquals(method.MethodGenericParameters[0], app.SystemTypes.SystemObjectType) && method.UnderlyingPointer != 0);
        var definition = entry.BaseMethodContext;
        var entries = app.ConcreteGenericMethodsByRef.Values.Where(method => ReferenceEquals(method.BaseMethodContext, definition)
            && ReferenceEquals(method.MethodGenericParameters.Single(), app.SystemTypes.SystemObjectType)).ToArray();
        if (stack || dword)
        {
            definition.Parameters.Clear();
            foreach (var type in stack ? new[] { app.SystemTypes.SystemDoubleType, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemObjectType, app.SystemTypes.SystemInt64Type }
                : new[] { app.AssembliesByName["mscorlib"].GetTypeByFullName("System.UInt32")!, app.SystemTypes.SystemObjectType })
                definition.Parameters.Add(new InjectedParameterAnalysisContext(null, type, R.ParameterAttributes.None, definition.Parameters.Count, definition));
        }
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        return (app, definition, entries);
    }

    private static (MethodAnalysisContext Context, Instruction Call) Caller(ApplicationAnalysisContext app, ConcreteGenericMethodAnalysisContext actual,
        ulong address, bool stack, bool copied, bool dword = false)
    {
        var info = new RuntimeMethodInfoAnalysisContext(actual, actual.CustomAttributeAssembly);
        var parameters = actual.Parameters.Select((parameter, index) => new LocalVariable("arg" + index,
            new Register(null, stack ? new[] { "xmm0", "rdx", "r8", "r9" }[index] : dword ? new[] { "rcx", "rdx" }[index] : "rcx"),
            dword && index == 0 ? app.SystemTypes.SystemInt64Type : parameter.ParameterType) { ParameterIndex = index }).ToList();
        var result = new LocalVariable("result", new Register(null, "rax"));
        var metadata = new LocalVariable("metadata", new Register(null, "r11"), info);
        var copy = new LocalVariable("metadataCopy", new Register(null, "r10"), info);
        var tag = new LocalVariable("tagBits", new Register(null, "rcx"), app.SystemTypes.SystemInt64Type);
        var operands = Raw.Select(_ => (IOperand)new Immediate(0)).ToList();
        if (stack) { operands[4] = parameters[0]; operands[1] = parameters[1]; operands[2] = parameters[2]; operands[3] = parameters[3]; }
        else if (dword) { operands[0] = tag; operands[1] = parameters[1]; operands[2] = copied ? copy : info; }
        else { operands[0] = parameters[0]; operands[1] = copied ? copy : info; }
        if (stack) operands.Add(copied ? copy : info);
        var call = new Instruction(2, OpCode.Call, new Immediate(unchecked((long)address)), result);
        call.AddOperands(operands); call.NativeArgumentRegisters = Raw.ToList(); if (stack) call.NativeStackArgumentOffsets = [0x20];
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, parameters.Select(parameter => parameter.Type!).ToArray())
        {
            Locals = [.. parameters, result, metadata, copy, tag], ParameterLocals = parameters,
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Move, metadata, info), new Instruction(1, OpCode.Move, copy, metadata),
                call, new Instruction(3, OpCode.Return, result)]),
        };
        if (dword) context.ControlFlowGraph!.FindBlockByInstruction(call)!.Instructions.Insert(2,
            new Instruction(1, OpCode.IntegerInsert, tag, app.SystemTypes.SystemObjectType, parameters[0], new Immediate(32), new Immediate(0)));
        return (context, call);
    }

    private static InjectedTypeAnalysisContext Marker(ApplicationAnalysisContext app, string name)
        => app.SystemTypes.SystemObjectType.DeclaringAssembly.InjectType("Tests", name, app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
    private static void AddConstructor(ModuleDefinition module, TypeDefinition type)
    {
        var ctor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)); type.Methods.Add(ctor); ctor.CilMethodBody = new CilMethodBody();
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
    }
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeDispatch(long* arguments);
}
