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
using LibCpp2IL.BinaryStructures;
using Reflection = System.Reflection;
using Native = Iced.Intel;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeMethodInfoDispatchRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    private static readonly string[] RawRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"];

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(0, "inline", false)]
    [TestCase(0, "load", false)]
    [TestCase(0, "copied load", true)]
    [TestCase(8, "inline", false)]
    [TestCase(8, "load", true)]
    [TestCase(8, "copied load", true)]
    public void ExactEntryPointersPreserveIntegerBitsInNativeIlAndUnchangedCSharp(int offset, string form, bool copyMetadata)
    {
        RequireNative();
        var program = Convert.FromHexString("8D4107C3");
        using var targetCode = new X86PointerMemoryTests.NativeProgram(program);
        using var unrelated = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("8D415BC3"));
        using var dispatch = new X86PointerMemoryTests.NativeProgram(offset == 0
            ? Convert.FromHexString("488B02FFE0") : Convert.FromHexString("488B4208FFE0"));
        var target = Target((ulong)targetCode.CodeAddress, [app.SystemTypes.SystemInt32Type]);
        var value = Parameter("value", "rcx", app.SystemTypes.SystemInt32Type, 0);
        var info = Info(target);
        var (caller, call, load) = Caller(target, offset, form, copyMetadata, [value, info], ["rcx", "rdx"]);
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller, Inputs(program, target.UnderlyingPointer)), Is.True);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.IsVirtualCall, Is.False);
        Assert.That(call.Operands[0], Is.SameAs(target));
        Assert.That(call.Operands[2], Is.SameAs(value));
        if (load != null) Assert.That(load.IsRuntimeDispatchLookup, Is.True);
        MetadataResolver.RemoveUnusedVirtualDispatchLookups(caller);
        CallArgumentTrimmer.Run(caller);
        var images = Emit(caller, target, method =>
        {
            method.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_7);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        });
        long* metadata = stackalloc long[3];
        metadata[0] = targetCode.CodeAddress.ToInt64(); metadata[1] = metadata[0]; metadata[2] = unrelated.CodeAddress.ToInt64();
        var native = Marshal.GetDelegateForFunctionPointer<IntegerDispatch>(dispatch.Address);
        foreach (var image in images)
        {
            var run = Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var bits in new[] { int.MinValue, -7, 0, 1, int.MaxValue, unchecked((int)0xdeadbeef) })
                Assert.That(run.Invoke(null, [bits]), Is.EqualTo(native(bits, metadata)));
        }
    }

    [TestCase(0, false)]
    [TestCase(8, false)]
    [TestCase(8, true)]
    public void RawFloatingAndIntegerSlotsAreRemappedBeforeBinding(int offset, bool nullMetadata)
    {
        RequireNative();
        var program = Convert.FromHexString("F30F2CC101C84401C0C3"); // (int)xmm1 + ecx + r8d
        using var targetCode = new X86PointerMemoryTests.NativeProgram(program);
        var dispatchBytes = (OperatingSystem.IsWindows() ? Array.Empty<byte>() : Convert.FromHexString("4D89C14189D00F28C8"))
            .Concat(offset == 0 ? Convert.FromHexString("498B01FFE0") : Convert.FromHexString("498B4108FFE0")).ToArray();
        using var dispatch = new X86PointerMemoryTests.NativeProgram(dispatchBytes);
        var target = Target((ulong)targetCode.CodeAddress,
            [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemSingleType, app.SystemTypes.SystemInt32Type]);
        var integer = Parameter("integer", "rcx", app.SystemTypes.SystemInt32Type, 0);
        var floating = Parameter("floating", "xmm1", app.SystemTypes.SystemSingleType, 1);
        var other = Parameter("other", "r8", app.SystemTypes.SystemInt32Type, 2);
        IOperand hidden = nullMetadata ? new Immediate(0) : Info(target);
        var (caller, call, _) = Caller(target, offset, "inline", true,
            [integer, new Immediate(91), other, hidden, new FloatLiteral(123), floating, new FloatLiteral(321), new FloatLiteral(456)], RawRegisters);
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller, Inputs(program, target.UnderlyingPointer)), Is.True);
        Assert.That(call.Operands.Skip(2), Is.EqualTo(new[] { (IOperand)integer, floating, other, hidden }));
        Assert.That(call.NativeArgumentRegisters, Is.Null);
        CallArgumentTrimmer.Run(caller);
        MetadataResolver.RemoveUnusedVirtualDispatchLookups(caller);
        var images = Emit(caller, target, method =>
        {
            var il = method.CilMethodBody!.Instructions;
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Conv_I4); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Add);
        });
        long* metadata = stackalloc long[2]; metadata[0] = targetCode.CodeAddress.ToInt64(); metadata[1] = metadata[0];
        var native = Marshal.GetDelegateForFunctionPointer<MixedDispatch>(dispatch.Address);
        foreach (var image in images)
        {
            var run = Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var integerValue in new[] { int.MinValue, -9, 0, int.MaxValue })
            foreach (var floatValue in new[] { -17.75f, -0.0f, 0.0f, 12.25f })
                Assert.That(run.Invoke(null, [integerValue, floatValue, 13]), Is.EqualTo(native(integerValue, floatValue, 13, metadata)));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NullOrMissingHiddenMetadataRequiresNativeNonUse(bool missing)
    {
        var target = Target(0x1000, [app.SystemTypes.SystemInt32Type]);
        IOperand[] args = missing ? [new Immediate(3)] : [new Immediate(3), new Immediate(0)];
        string[] registers = missing ? ["rcx"] : ["rcx", "rdx"];
        var (caller, call, _) = Caller(target, 8, "inline", false, args, registers);
        var before = call.Operands.ToArray();
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller, Inputs(Convert.FromHexString("8D040AC3"), 0x1000)), Is.False,
            "the native method reads the hidden RDX input");
        Assert.That(call.Operands, Is.EqualTo(before));
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller, Inputs(Convert.FromHexString("8D4107C3"), 0x1000)), Is.True);
    }

    [TestCase(0, true)]
    [TestCase(8, false)]
    public void LegacyMethodInfoOnlyHasTheOrdinaryEntryPointer(int offset, bool recovered)
    {
        var legacy = TestGameLoader.LoadSimple2019Game();
        Assert.That(legacy.MetadataVersion, Is.LessThan(29));
        var target = new NativeMethod(legacy.SystemTypes.SystemObjectType, 0x1000, legacy.SystemTypes.SystemInt32Type, [legacy.SystemTypes.SystemInt32Type]);
        var result = new LocalVariable("result", new Register(null, "rax"), target.ReturnType);
        var call = new Instruction(0, OpCode.IndirectCall, new MemoryOperand(Info(target), addend: offset) { WidthBits = 64 }, result, new Immediate(7), Info(target))
            { NativeArgumentRegisters = ["rcx", "rdx"] };
        var caller = new InjectedMethodAnalysisContext(target.DeclaringType!, "Run", target.ReturnType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [])
            { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]) };
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller), Is.EqualTo(recovered));
        Assert.That(call.OpCode, Is.EqualTo(recovered ? OpCode.Call : OpCode.IndirectCall));
    }

    [Test]
    public void AnObservedEntryPointerRemainsAnUnrecoveredNativeValue()
    {
        var target = Target(0x1000, [app.SystemTypes.SystemInt32Type]);
        var (caller, call, load) = Caller(target, 8, "load", false, [new Immediate(3), Info(target)], ["rcx", "rdx"]);
        var instructions = caller.ControlFlowGraph!.Instructions.ToList();
        instructions[^1].SetOperand(0, load!.Destination!);
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller), Is.True);
        MetadataResolver.RemoveUnusedVirtualDispatchLookups(caller);
        Assert.That(call.Operands[0], Is.SameAs(target));
        Assert.That(load.OpCode, Is.EqualTo(OpCode.Move), "a second observation of the pointer cannot become a managed default");
        Assert.That(instructions[^1].Operands[0], Is.SameAs(load.Destination));
    }

    [TestCase(0)]
    [TestCase(8)]
    public void ConstructorBindingRetainsInitializationEffectsThroughRecompilation(int offset)
    {
        RequireNative();
        var program = Convert.FromHexString("FF0189510444894108C3"); // ++count; value=edx; flag=r8d
        using var targetCode = new X86PointerMemoryTests.NativeProgram(program);
        using var dispatch = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("4D89C14531C0")
            .Concat(offset == 0 ? Convert.FromHexString("498B01FFE0") : Convert.FromHexString("498B4108FFE0")).ToArray());
        var owner = Target(1, []).DeclaringType!;
        var target = new NativeMethod(owner, (ulong)targetCode.CodeAddress, app.SystemTypes.SystemVoidType,
            [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemBooleanType], false, ".ctor"); owner.Methods.Add(target);
        var countField = ((InjectedTypeAnalysisContext)owner).InjectFieldContext("Count", app.SystemTypes.SystemInt32Type, Reflection.FieldAttributes.Public);
        var valueField = ((InjectedTypeAnalysisContext)owner).InjectFieldContext("Value", app.SystemTypes.SystemInt32Type, Reflection.FieldAttributes.Public);
        var flagField = ((InjectedTypeAnalysisContext)owner).InjectFieldContext("Flag", app.SystemTypes.SystemBooleanType, Reflection.FieldAttributes.Public);
        var receiver = new LocalVariable("created", new Register(null, "rcx"), owner);
        var value = Parameter("value", "rdx", app.SystemTypes.SystemInt32Type, 0);
        var unknown = new LocalVariable("nativeResult", new Register(null, "rax"));
        var result = new LocalVariable("result", new Register(null, "result"), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(1, OpCode.IndirectCall, new MemoryOperand(Info(target), addend: offset) { WidthBits = 64 }, unknown,
            receiver, value, new Immediate(0), new Immediate(0), new FloatLiteral(1), new FloatLiteral(2), new FloatLiteral(3), new FloatLiteral(4))
            { NativeArgumentRegisters = RawRegisters.ToList() };
        var caller = new InjectedMethodAnalysisContext(owner, "Run", app.SystemTypes.SystemInt32Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemInt32Type])
        {
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Newobj, receiver, owner), call,
                new Instruction(2, OpCode.Add, result, new FieldReference(valueField, receiver, 0), new FieldReference(countField, receiver, 0)),
                new Instruction(3, OpCode.Return, result)]),
            Locals = [receiver, unknown, result], ParameterOperands = [value]
        };
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller, Inputs(program, target.UnderlyingPointer)), Is.True);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        CallResultRecovery.Run(caller); CallArgumentTrimmer.Run(caller); DeadCodeEliminator.Run(caller);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
        var assembly = new AssemblyDefinition("EntryConstructors" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("EntryConstructors.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var emittedOwner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(emittedOwner);
        owner.PutExtraData("AsmResolverType", emittedOwner);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        var storedValue = new FieldDefinition("Value", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32);
        var flag = new FieldDefinition("Flag", A.FieldAttributes.Public, module.CorLibTypeFactory.Boolean);
        emittedOwner.Fields.Add(count); emittedOwner.Fields.Add(storedValue); emittedOwner.Fields.Add(flag);
        countField.PutExtraData("AsmResolverField", count); valueField.PutExtraData("AsmResolverField", storedValue); flagField.PutExtraData("AsmResolverField", flag);
        var ctor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Boolean]));
        emittedOwner.Methods.Add(ctor); ctor.CilMethodBody = new CilMethodBody();
        var il = ctor.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, count);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stfld, storedValue);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Stfld, flag); il.Add(CilOpCodes.Ret);
        target.PutExtraData("AsmResolverMethod", ctor);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32])); emittedOwner.Methods.Add(run);
        IlGenerator.GenerateIl(caller, run);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(run.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode == CilOpCodes.Newobj), Is.EqualTo(1));
        using var binary = new MemoryStream(); assembly.WriteManifest(binary); var image = binary.ToArray();
        long* metadata = stackalloc long[2]; metadata[0] = targetCode.CodeAddress.ToInt64(); metadata[1] = metadata[0];
        var native = Marshal.GetDelegateForFunctionPointer<ConstructorDispatch>(dispatch.Address);
        var data = stackalloc int[3];
        foreach (var recovered in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var method = Reflection.Assembly.Load(recovered).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var bits in new[] { int.MinValue, -1, 0, 1, int.MaxValue })
            {
                data[0] = data[1] = data[2] = 0;
                native(data, bits, metadata);
                Assert.That(data[0], Is.EqualTo(1)); Assert.That(data[1], Is.EqualTo(bits)); Assert.That(data[2], Is.EqualTo(0));
                Assert.That(method.Invoke(null, [bits]), Is.EqualTo(unchecked(data[0] + data[1])));
            }
        }
    }

    [TestCase("mutable")]
    [TestCase("type only")]
    [TestCase("late origin")]
    [TestCase("late pointer")]
    [TestCase("conditional origin")]
    [TestCase("cycle")]
    [TestCase("wrong hidden")]
    [TestCase("hidden register")]
    [TestCase("raw register")]
    [TestCase("unidentified layout")]
    [TestCase("offset")]
    [TestCase("width")]
    [TestCase("index")]
    [TestCase("scale")]
    [TestCase("float pointer")]
    [TestCase("sign extension")]
    [TestCase("upper clearing")]
    [TestCase("alignment")]
    [TestCase("local storage")]
    [TestCase("entry store")]
    [TestCase("zero target")]
    [TestCase("abstract")]
    [TestCase("overridable")]
    [TestCase("virtual dispatch")]
    [TestCase("return buffer")]
    [TestCase("return register")]
    [TestCase("floating return")]
    [TestCase("nonreturning")]
    [TestCase("stack metadata")]
    [TestCase("bad argument")]
    [TestCase("metadata reference argument")]
    [TestCase("named reference argument")]
    [TestCase("open method")]
    [TestCase("open owner")]
    [TestCase("value type virtual pointer")]
    public void UnprovenBindingsPreserveEveryOriginalOperandAndLookup(string mismatch)
    {
        var target = Target(mismatch == "zero target" ? 0UL : 0x1000, [app.SystemTypes.SystemInt32Type]);
        if (mismatch == "abstract") target.OverrideAttributes = target.Attributes | Reflection.MethodAttributes.Abstract;
        if (mismatch == "overridable") target.OverrideAttributes = target.Attributes | Reflection.MethodAttributes.Virtual;
        if (mismatch is "open method" or "open owner")
        {
            HasGenericParameters owner = mismatch == "open method" ? target : target.DeclaringType!;
            owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0,
                mismatch == "open method" ? Il2CppTypeEnum.IL2CPP_TYPE_MVAR : Il2CppTypeEnum.IL2CPP_TYPE_VAR, Reflection.GenericParameterAttributes.None, owner));
        }
        if (mismatch == "stack metadata") target.Parameters.AddRange(new[] { app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemInt32Type,
            app.SystemTypes.SystemInt32Type }.Select((type, index) => new InjectedParameterAnalysisContext(null, type,
                Reflection.ParameterAttributes.None, index + 1, target)));
        if (mismatch == "value type virtual pointer")
            target = new NativeMethod(app.SystemTypes.SystemInt32Type, 0x1000, target.ReturnType, [app.SystemTypes.SystemInt32Type]);
        var (caller, call, load) = Caller(target, 8, "load", true, [new Immediate(3), Info(target)], ["rcx", "rdx"]);
        var instructions = caller.ControlFlowGraph!.Instructions.ToList();
        var origin = instructions[0]; var copied = instructions[1];
        var memory = (MemoryOperand)load!.Operands[1];
        switch (mismatch)
        {
            case "mutable": instructions.Insert(2, new Instruction(2, OpCode.Move, origin.Operands[0], new Immediate(0))); break;
            case "type only": instructions.Remove(origin); break;
            case "late origin": instructions.Remove(origin); instructions.Insert(instructions.IndexOf(call), origin); break;
            case "late pointer": instructions.Remove(load); instructions.Add(load); break;
            case "conditional origin": instructions.Insert(0, new Instruction(0, OpCode.ConditionalJump, copied)); break;
            case "cycle": origin.SetOperand(1, copied.Operands[0]); break;
            case "wrong hidden": call.SetOperand(3, Info(Target(0x2000, [app.SystemTypes.SystemInt32Type]))); break;
            case "hidden register": call.NativeArgumentRegisters![1] = "r8"; break;
            case "raw register": call.AddOperands([new Immediate(0), new Immediate(0), new FloatLiteral(0), new FloatLiteral(0), new FloatLiteral(0), new FloatLiteral(0)]);
                call.NativeArgumentRegisters = RawRegisters.Reverse().ToList(); break;
            case "unidentified layout": call.NativeArgumentRegisters = null; break;
            case "offset": memory.Addend = 16; break;
            case "width": memory.WidthBits = 32; break;
            case "index": memory.Index = new Immediate(0); break;
            case "scale": memory.Scale = 1; break;
            case "float pointer": memory.IsFloatingPoint = true; break;
            case "sign extension": memory.SignExtend = true; break;
            case "upper clearing": memory.ClearUpper32 = true; break;
            case "alignment": memory.RequiredAlignment = 16; break;
            case "local storage": memory.IsLocalStorage = true; break;
            case "entry store": instructions.Insert(2, new Instruction(2, OpCode.Move, memory, new Immediate(0))); break;
            case "virtual dispatch": call.IsVirtualCall = true; break;
            case "return buffer": call.HasNativeReturnBuffer = true; break;
            case "return register": call.SetOperand(1, new LocalVariable("wrongResult", new Register(null, "xmm0"), app.SystemTypes.SystemInt32Type)); break;
            case "floating return": target.OverrideReturnType = app.SystemTypes.SystemSingleType; break;
            case "nonreturning": call.IsNonReturning = true; break;
            case "bad argument": call.SetOperand(2, new StringLiteral("incompatible")); break;
            case "metadata reference argument": target.Parameters[0].OverrideParameterType = app.SystemTypes.SystemObjectType;
                call.SetOperand(2, new LocalVariable("native", new Register(null, "rcx"), Info(target))); break;
            case "named reference argument": target.Parameters[0].OverrideParameterType = app.SystemTypes.SystemStringType;
                call.SetOperand(2, new LocalVariable("unrelated", new Register(null, "rcx"),
                    new InjectedTypeAnalysisContext(target.DeclaringType!.DeclaringAssembly, "System", "String", app.SystemTypes.SystemObjectType, Reflection.TypeAttributes.Public))); break;
        }
        load.SetOperand(1, memory);
        for (var index = 0; index < instructions.Count; index++) instructions[index].Index = index;
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var before = instructions.Select(instruction => (instruction.OpCode, Operands: instruction.Operands.ToArray(),
            Registers: instruction.NativeArgumentRegisters?.ToArray(), instruction.IsRuntimeDispatchLookup)).ToArray();
        Assert.That(NativeMethodInfoDispatchRecovery.Run(caller, Inputs(Convert.FromHexString("8D4107C3"), 0x1000)), Is.False);
        for (var index = 0; index < instructions.Count; index++)
        {
            Assert.That(instructions[index].OpCode, Is.EqualTo(before[index].OpCode));
            Assert.That(instructions[index].Operands, Is.EqualTo(before[index].Operands));
            Assert.That(instructions[index].NativeArgumentRegisters, Is.EqualTo(before[index].Registers));
            Assert.That(instructions[index].IsRuntimeDispatchLookup, Is.EqualTo(before[index].IsRuntimeDispatchLookup));
        }
    }

    private NativeMethod Target(ulong address, TypeAnalysisContext[] parameters)
        => new(app.SystemTypes.SystemObjectType.DeclaringAssembly.InjectType("Tests", "Calls" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, Reflection.TypeAttributes.Public), address, app.SystemTypes.SystemInt32Type, parameters);

    private static LocalVariable Parameter(string name, string register, TypeAnalysisContext type, int index)
        => new(name, new Register(null, register), type) { ParameterIndex = index };

    private static RuntimeMethodInfoAnalysisContext Info(MethodAnalysisContext target) => new(target, target.DeclaringType!.DeclaringAssembly);

    private (InjectedMethodAnalysisContext Caller, Instruction Call, Instruction? Load) Caller(NativeMethod target, int offset, string form,
        bool copyMetadata, IOperand[] arguments, string[] registers)
    {
        var info = Info(target);
        var origin = new LocalVariable("info", new Register(null, "r10"), info);
        var copy = new LocalVariable("copy", new Register(null, "r11"), info);
        var result = new LocalVariable("result", new Register(null, "rax"), target.ReturnType);
        var instructions = new List<Instruction> { new(0, OpCode.Move, origin, info) };
        if (copyMetadata) instructions.Add(new Instruction(1, OpCode.Move, copy, origin));
        IOperand pointer = new MemoryOperand(copyMetadata ? copy : origin, addend: offset) { WidthBits = 64 };
        Instruction? load = null;
        if (form != "inline")
        {
            var loaded = new LocalVariable("entry", new Register(null, "r12"), app.SystemTypes.SystemIntPtrType);
            load = new Instruction(instructions.Count, OpCode.Move, loaded, pointer); instructions.Add(load); pointer = loaded;
            if (form == "copied load")
            {
                var alias = new LocalVariable("entryCopy", new Register(null, "r13"), app.SystemTypes.SystemIntPtrType);
                instructions.Add(new Instruction(instructions.Count, OpCode.Move, alias, pointer)); pointer = alias;
            }
        }
        var call = new Instruction(instructions.Count, OpCode.IndirectCall, pointer, result)
            { NativeArgumentRegisters = registers.ToList() };
        call.AddOperands(arguments); instructions.Add(call); instructions.Add(new Instruction(instructions.Count, OpCode.Return, result));
        var caller = new InjectedMethodAnalysisContext(target.DeclaringType!, "Run", target.ReturnType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, target.Parameters.Select(parameter => parameter.ParameterType).ToArray())
            { ControlFlowGraph = new ISILControlFlowGraph(instructions), Locals = [origin, copy, result] };
        caller.Locals.AddRange(instructions.Select(instruction => instruction.Destination).OfType<LocalVariable>().Except(caller.Locals));
        caller.ParameterOperands = arguments.OfType<LocalVariable>().Where(local => local.ParameterIndex >= 0).Cast<IOperand>().ToList();
        return (caller, call, load);
    }

    private static byte[][] Emit(InjectedMethodAnalysisContext caller, NativeMethod target, Action<MethodDefinition> body)
    {
        var assembly = new AssemblyDefinition("EntryCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("EntryCalls.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var parameters = target.Parameters.Select(parameter => parameter.ParameterType.FullName == "System.Single"
            ? module.CorLibTypeFactory.Single : module.CorLibTypeFactory.Int32).Cast<TypeSignature>().ToArray();
        var method = new MethodDefinition("Target", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, parameters)); owner.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody(); body(method); method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        target.PutExtraData("AsmResolverMethod", method);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, parameters)); owner.Methods.Add(run);
        IlGenerator.GenerateIl(caller, run);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(run.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Callvirt), Is.False);
        using var binary = new MemoryStream(); assembly.WriteManifest(binary); var image = binary.ToArray();
        return [image, NativeScalarStackStorageTests.Recompile(image)];
    }

    private static X86RegisterInputs Inputs(byte[] program, ulong address)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(program)); decoder.IP = address;
        var instructions = new Dictionary<ulong, Native.Instruction>();
        while (decoder.IP < address + (ulong)program.Length) { var instruction = decoder.Decode(); instructions.Add(instruction.IP, instruction); }
        return new X86RegisterInputs(pointer => instructions.TryGetValue(pointer, out var instruction) ? instruction : null);
    }

    private sealed class NativeMethod(TypeAnalysisContext owner, ulong address, TypeAnalysisContext returned, TypeAnalysisContext[] parameters,
        bool isStatic = true, string name = "Target")
        : InjectedMethodAnalysisContext(owner, name, returned, Reflection.MethodAttributes.Public | (isStatic ? Reflection.MethodAttributes.Static : 0), parameters)
    { public override ulong UnderlyingPointer => address; }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int IntegerDispatch(int value, long* metadata);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int MixedDispatch(int integer, float floating, int other, long* metadata);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void ConstructorDispatch(int* receiver, int value, long* metadata);
}
