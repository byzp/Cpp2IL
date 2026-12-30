using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using Encoding = System.Text.Encoding;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using NativeInstruction = Iced.Intel.Instruction;
using Instruction = Cpp2IL.Core.ISIL.Instruction;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeRegisteredExceptionRecoveryTests
{
    [TestCase(0)]
    [TestCase(13)]
    [TestCase(23)]
    public void CompleteFactoryUsesTheSelectedNativeLiteralAndExactPublicConstructor(int argument)
    {
        var fixture = new Fixture(argument);
        var plan = fixture.Find();
        Assert.That(plan, Is.Not.Null);
        Assert.That(plan!.ParamName, Is.EqualTo("name" + argument));
        Assert.That(plan.Message, Is.EqualTo("original message\0中文"));
        Assert.That(plan.Constructor, Is.SameAs(fixture.Constructor));
        Assert.That(plan.NameInitializationCount, Is.EqualTo(25));
    }

    [TestCase("factory call")]
    [TestCase("name call")]
    [TestCase("base constructor")]
    [TestCase("constructor base call")]
    [TestCase("hresult")]
    [TestCase("constructor hresult")]
    [TestCase("factory guard")]
    [TestCase("name guard")]
    [TestCase("name bypass")]
    [TestCase("name slot")]
    [TestCase("table entry")]
    [TestCase("writable table")]
    [TestCase("mutable code")]
    [TestCase("missing message")]
    [TestCase("missing metadata")]
    [TestCase("unknown initializer")]
    [TestCase("unknown allocator")]
    [TestCase("unknown null raiser")]
    [TestCase("unknown stack reset")]
    [TestCase("wrong factory type")]
    [TestCase("synchronized helper")]
    [TestCase("synchronized constructor")]
    [TestCase("extra effect")]
    [TestCase("unproven bypass slots")]
    public void AnIncompleteOrChangedClosureIsRejected(string reason)
    {
        var f = new Fixture(13); var savedHelper = f.Target.ImplAttributes; var savedCtor = f.Constructor.ImplAttributes;
        try
        {
            if (reason == "factory call") f.Branch(f.Raiser, 7, f.Names.UnderlyingPointer);
            if (reason == "name call") f.Branch(f.FactoryBody, 14, f.Target.UnderlyingPointer);
            if (reason == "base constructor") f.Branch(f.FactoryBody, 25, f.Constructor.UnderlyingPointer);
            if (reason == "constructor base call") f.Branch(f.ConstructorBody, 7, f.Target.UnderlyingPointer);
            if (reason is "hresult" or "constructor hresult") f.Displacement(reason == "hresult" ? f.FactoryBody : f.ConstructorBody, reason == "hresult" ? 28 : 8, 4);
            if (reason == "factory guard") f.Rip(f.FactoryBody, 11, f.NameFlag);
            if (reason == "name guard") f.Rip(f.NameBody, 80, f.FactoryFlag);
            if (reason == "name bypass") f.Branch(f.NameBody, 4, f.Names.UnderlyingPointer + 20);
            if (reason == "name slot") f.Rip(f.NameBody, 87 + 13 * 4, f.TypeSlot);
            if (reason == "table entry") BitConverter.GetBytes(1).CopyTo(f.NameBody.Bytes, f.TableOffset + 13 * 4);
            if (reason == "extra effect") f.FactoryBody.Bytes[0] = 0x90;
            if (reason == "unproven bypass slots") f.SlotsAvailable = false;
            if (reason == "writable table") f.DataAvailable = false;
            if (reason == "mutable code") f.CodeAvailable = false;
            if (reason == "missing message") f.Metadata.Remove(f.MessageSlot);
            if (reason == "missing metadata") f.Metadata.Remove(f.ThrowSlot);
            if (reason == "unknown initializer") f.InitializerAvailable = false;
            if (reason == "unknown allocator") f.AllocatorAvailable = false;
            if (reason == "unknown null raiser") f.NullAvailable = false;
            if (reason == "unknown stack reset") f.ResetAvailable = false;
            if (reason == "wrong factory type") f.Metadata[f.TypeSlot] = f.App.SystemTypes.SystemObjectType;
            if (reason == "synchronized helper") f.Target.ImplAttributes |= MethodImplAttributes.Synchronized;
            if (reason == "synchronized constructor") f.Constructor.ImplAttributes |= MethodImplAttributes.Synchronized;
            Assert.That(f.Find(), Is.Null);
        }
        finally { f.Target.ImplAttributes = savedHelper; f.Constructor.ImplAttributes = savedCtor; }
    }

    [TestCase("factory call")]
    [TestCase("base constructor")]
    [TestCase("constructor base call")]
    [TestCase("public base constructor")]
    [TestCase("factory hresult")]
    [TestCase("constructor hresult")]
    [TestCase("base hresult")]
    [TestCase("parameter storage")]
    [TestCase("factory guard")]
    [TestCase("message guard")]
    [TestCase("message slot")]
    [TestCase("missing message")]
    [TestCase("missing metadata")]
    [TestCase("wrong allocated type")]
    [TestCase("unknown initializer")]
    [TestCase("unknown allocator")]
    [TestCase("unknown null raiser")]
    [TestCase("unknown stack reset")]
    [TestCase("unproven bypass slots")]
    [TestCase("unproven write barrier")]
    [TestCase("barrier flag")]
    [TestCase("barrier bitmap")]
    [TestCase("barrier edge")]
    [TestCase("extra constructor effect")]
    [TestCase("mutable code")]
    [TestCase("synchronized helper")]
    [TestCase("synchronized constructor")]
    [TestCase("synchronized common constructor")]
    public void AChangedParameterlessFactoryOrPublicConstructorClosureIsRejected(string reason)
    {
        var f = new Fixture(13, true); var savedHelper = f.Target.ImplAttributes;
        var savedCtor = f.Constructor.ImplAttributes; var savedCommon = f.CommonConstructor.ImplAttributes;
        try
        {
            Assert.That(f.Find(), Is.Not.Null, "the complete closure is proved before mutation");
            if (reason == "factory call") f.Branch(f.Raiser, 3, f.Names.UnderlyingPointer);
            if (reason == "base constructor") f.Branch(f.FactoryBody, 22, f.Constructor.UnderlyingPointer);
            if (reason == "constructor base call") f.Branch(f.ConstructorBody, 7, f.Target.UnderlyingPointer);
            if (reason == "public base constructor") f.Branch(f.BaseConstructorBody!, 6, f.Target.UnderlyingPointer);
            if (reason == "factory hresult") f.Displacement(f.FactoryBody, 24, 4);
            if (reason == "constructor hresult") f.Displacement(f.ConstructorBody, 8, 4);
            if (reason == "base hresult") f.Displacement(f.BaseConstructorBody!, 26, 4);
            if (reason == "parameter storage") f.Displacement(f.BaseConstructorBody!, 8, 4);
            if (reason == "factory guard") f.Rip(f.FactoryBody, 7, f.NameFlag);
            if (reason == "message guard") f.Rip(f.FactoryBody, 18, f.FactoryFlag);
            if (reason == "message slot") f.Rip(f.FactoryBody, 19, f.TypeSlot);
            if (reason == "missing message") f.Metadata.Remove(f.MessageSlot);
            if (reason == "missing metadata") f.Metadata.Remove(f.ThrowSlot);
            if (reason == "wrong allocated type") f.Metadata[f.TypeSlot] = f.App.SystemTypes.SystemObjectType;
            if (reason == "unknown initializer") f.InitializerAvailable = false;
            if (reason == "unknown allocator") f.AllocatorAvailable = false;
            if (reason == "unknown null raiser") f.NullAvailable = false;
            if (reason == "unknown stack reset") f.ResetAvailable = false;
            if (reason == "unproven bypass slots") f.SlotsAvailable = false;
            if (reason == "unproven write barrier") f.BarrierAvailable = false;
            if (reason == "barrier flag") f.Rip(f.BaseConstructorBody!, 7, f.BarrierFlag + 4);
            if (reason == "barrier bitmap") f.Rip(f.BaseConstructorBody!, 12, f.BarrierBitmap + 8);
            if (reason == "barrier edge") f.Branch(f.BaseConstructorBody!, 24, f.BaseConstructorBody!.Address);
            if (reason == "extra constructor effect") f.BaseConstructorBody!.Bytes[0] = 0x90;
            if (reason == "mutable code") f.CodeAvailable = false;
            if (reason == "synchronized helper") f.Target.ImplAttributes |= MethodImplAttributes.Synchronized;
            if (reason == "synchronized constructor") f.Constructor.ImplAttributes |= MethodImplAttributes.Synchronized;
            if (reason == "synchronized common constructor") f.CommonConstructor.ImplAttributes |= MethodImplAttributes.Synchronized;
            Assert.That(f.Find(), Is.Null);
        }
        finally { f.Target.ImplAttributes = savedHelper; f.Constructor.ImplAttributes = savedCtor; f.CommonConstructor.ImplAttributes = savedCommon; }
    }

    [TestCase(false, "en-US")]
    [TestCase(true, "en-US")]
    [TestCase(true, "fr-FR")]
    [TestCase(true, "zh-CN")]
    public void AProvenCallHasNoNormalSuccessorAndPreservesExceptionStateInCilAndUnchangedCSharp(bool defaultFactory, string culture)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        using var language = new Language(culture);
        var f = new Fixture(13, defaultFactory); var plan = f.Find(); Assert.That(plan, Is.Not.Null);
        using var native = f.Native();
        var assembly = new AssemblyDefinition("RegisteredException" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("RegisteredException.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); owner.Methods.Add(method);
        var call = new Instruction(0, OpCode.CallVoid, f.Target);
        var context = new InjectedMethodAnalysisContext(f.App.SystemTypes.SystemObjectType, "Run", f.App.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]) };
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(context, method), "the original private helper is unavailable without recovery");
        NativeRegisteredExceptionRecovery.Run(context, _ => plan);
        Assert.That(call.IsNonReturning, Is.True);
        Assert.That(context.ControlFlowGraph.Instructions.Any(instruction => instruction.OpCode == OpCode.Return), Is.False);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(method.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode.Code == AsmResolver.PE.DotNet.Cil.CilCode.Newobj), Is.EqualTo(1));
        var state = f.App.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var definitions = new[] { state, assembly }; var binary = definitions.Select(MetadataInitializationFlagRecoveryTests.Serialize).ToArray();
        var recompiled = MetadataInitializationFlagRecoveryTests.Recompile(definitions, binary);
        foreach (var images in new[] { binary, recompiled })
        {
            var loader = new AssemblyLoadContext("RegisteredThrow" + Guid.NewGuid().ToString("N"), true);
            try
            {
                var flags = loader.LoadFromStream(new MemoryStream(images[0])); loader.Resolving += (_, name) => name.Name == flags.GetName().Name ? flags : null;
                var run = (Action)loader.LoadFromStream(new MemoryStream(images[1])).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Action));
                var fields = flags.GetTypes().SelectMany(type => type.GetFields()).ToArray();
                foreach (var factoryFlag in new byte[] { 0, 1, 255 })
                foreach (var nameFlag in new byte[] { 0, 1, 255 })
                {
                    var factory = fields.Single(field => field.Name == plan!.FactoryGuard.Name); var names = fields.Single(field => field.Name == plan!.NameGuard.Name);
                    factory.SetValue(null, factoryFlag); names.SetValue(null, nameFlag);
                    var exception = Assert.Throws<ArgumentOutOfRangeException>(() => run())!;
                    var original = native.Run(factoryFlag, nameFlag, plan!);
                    var expected = new ArgumentOutOfRangeException(original.ParamName, original.Message);
                    Assert.That(exception.ParamName, Is.EqualTo(expected.ParamName)); Assert.That(exception.Message, Is.EqualTo(expected.Message));
                    Assert.That(exception.HResult, Is.EqualTo(original.HResult)); Assert.That(exception.ActualValue, Is.Null);
                    Assert.That(factory.GetValue(null), Is.EqualTo(original.FactoryFlag));
                    Assert.That(names.GetValue(null), Is.EqualTo(original.NameFlag));
                }
            }
            finally { loader.Unload(); }
        }
    }

    [TestCase(true)]
    [TestCase(false)]
    public void UnprovenCallsAndExtraManagedArgumentsRetainTheirOriginalControlFlow(bool extraArgument)
    {
        var f = new Fixture(13); var call = new Instruction(0, OpCode.CallVoid, f.Target);
        if (extraArgument) call.AddOperands([new Immediate(0)]);
        var ret = new Instruction(1, OpCode.Return);
        var context = new InjectedMethodAnalysisContext(f.App.SystemTypes.SystemObjectType, "Run", f.App.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([call, ret]) };
        NativeRegisteredExceptionRecovery.Run(context, _ => extraArgument ? f.Find() : null);
        Assert.That(call.IsNonReturning, Is.False); Assert.That(context.ControlFlowGraph.Instructions, Does.Contain(ret));
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void AnAllocatedTypeInitializerRequiresTheOriginalAllocatorProof(bool proven, bool defaultFactory)
    {
        var f = new Fixture(13, defaultFactory); var type = f.Constructor.DeclaringType!;
        var initializer = new InjectedMethodAnalysisContext(type, ".cctor", f.App.SystemTypes.SystemVoidType,
            MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, []);
        type.Methods.Add(initializer);
        f.AllocatorInitializesClass = proven;
        var plan = f.Find(); Assert.That(plan != null, Is.EqualTo(proven));
        if (plan != null) Assert.That(plan.InitializesAllocatedClass, Is.True);
    }

    [Test]
    public void ABaseInitializerWithoutBeforeFieldInitRemainsUnproven()
    {
        var f = new Fixture(13); var type = f.App.SystemTypes.SystemExceptionType; var saved = type.Attributes;
        try { type.Attributes &= ~TypeAttributes.BeforeFieldInit; Assert.That(f.Find(), Is.Null); }
        finally { type.Attributes = saved; }
    }

    [Test]
    public void AProvenCallCannotBeEmittedAfterChangingItsTarget()
    {
        var f = new Fixture(13); var call = new Instruction(0, OpCode.CallVoid, f.Target);
        var context = new InjectedMethodAnalysisContext(f.App.SystemTypes.SystemObjectType, "Run", f.App.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]) };
        NativeRegisteredExceptionRecovery.Run(context, _ => f.Find());
        Assert.That(call.IsNonReturning, Is.True);
        call.SetOperand(0, f.Names);
        Assert.Throws<DecompilerException>(() => NativeRegisteredExceptionRecovery.TryEmit(context, call, null!));
    }

    private sealed class Fixture
    {
        internal readonly ApplicationAnalysisContext App;
        internal readonly MethodAnalysisContext Target, Factory, Names, Constructor;
        internal readonly Region Raiser, FactoryBody, ConstructorBody, NameBody;
        internal readonly Region? DefaultConstructorBody, BaseConstructorBody;
        internal readonly MethodAnalysisContext CommonConstructor;
        internal readonly bool DefaultFactory;
        internal readonly ulong BarrierFlag, BarrierBitmap;
        internal readonly Dictionary<ulong, IOperand> Metadata = new();
        internal readonly ulong FactoryFlag, NameFlag, MessageSlot, TypeSlot, ThrowSlot;
        internal readonly int TableOffset;
        internal bool DataAvailable = true, CodeAvailable = true, InitializerAvailable = true, AllocatorAvailable = true, NullAvailable = true, ResetAvailable = true, AllocatorInitializesClass, SlotsAvailable = true, BarrierAvailable = true;
        private readonly ulong initializer, allocator, nullRaiser, reset;
        internal readonly Region[] Regions;

        internal Fixture(int argument, bool defaultFactory = false)
        {
            App = TestGameLoader.LoadSimple2022Game();
            var helper = App.AssembliesByName["mscorlib"].GetTypeByFullName("System.ThrowHelper")!;
            DefaultFactory = defaultFactory;
            Target = helper.Methods.Single(method => method.Name == (defaultFactory ? "ThrowArgumentOutOfRangeException" : "ThrowArgumentOutOfRange_IndexException") && method.Parameters.Count == 0);
            Factory = helper.Methods.Single(method => defaultFactory ? method.Name == "CreateArgumentOutOfRangeException" && method.Parameters.Count == 0 : method.Name == "GetArgumentOutOfRangeException" && method.Parameters[1].ParameterType.FullName == "System.String");
            Names = helper.Methods.Single(method => method.Name == "GetArgumentName");
            var exceptionType = App.AssembliesByName["mscorlib"].GetTypeByFullName("System.ArgumentOutOfRangeException")!;
            Constructor = exceptionType.Methods.Single(method => method.Name == ".ctor" && method.Parameters.Count == 2 && method.Parameters.All(parameter => parameter.ParameterType.FullName == "System.String"));
            var baseCtor = exceptionType.BaseType!.Methods.Single(method => method.Name == ".ctor" && method.Parameters.Count == 2 && method.Parameters.All(parameter => parameter.ParameterType.FullName == "System.String"));
            CommonConstructor = defaultFactory ? exceptionType.BaseType.BaseType!.Methods.Single(method => method.Name == ".ctor" && method.Parameters.Count == 1 && method.Parameters[0].ParameterType.FullName == "System.String") : baseCtor;
            var start = Target.UnderlyingPointer + 0x100000;
            initializer = start; allocator = start + 0x100; nullRaiser = start + 0x200; reset = start + 0x300;
            FactoryFlag = start + 0x400; NameFlag = start + 0x408; MessageSlot = start + 0x410; TypeSlot = start + 0x418; ThrowSlot = start + 0x420;
            BarrierFlag = start + 0x430; BarrierBitmap = start + 0x440;
            MetadataInitializationFlagRecovery.Install(App, [FactoryFlag, NameFlag]); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(App);
            if (defaultFactory)
            {
                Raiser = new Region(Target.UnderlyingPointer, Hex("40534883ec2033c9e823000000488d0dcc55be02488bd8e854a234fb488bd0488bcbe849a434fb"));
                FactoryBody = new Region(Factory.UnderlyingPointer, Hex("40534883ec20803df2aeef02007518488d0d3248b902e865c535fbf0830c2400c605d8aeef0201488b0d1a48b902e8ddba33fb488bd84885c07443803dcaa6ef02007518488d0dad11be02e830c535fbf0830c2400c605b0a6ef0201488b159511be024533c0488bcbe8621effff488bc3c74360021513804883c4205bc3e8fda334fb"));
                var defaultCtor = exceptionType.Methods.Single(method => method.Name == ".ctor" && method.Parameters.Count == 0);
                DefaultConstructorBody = new Region(defaultCtor.UnderlyingPointer, Hex("40534883ec20803def67ff0200488bd97518488d0dcfd2cd02e8528645fbf0830c2400c605d267ff0201488b15b7d2cd024533c0488bcbe884df0e00c74360021513804883c4205bc3"));
                ConstructorBody = new Region(Constructor.UnderlyingPointer, (byte[])NativeRegisteredExceptionRecovery.ConstructorTemplate.Clone());
                BaseConstructorBody = new Region(baseCtor.UnderlyingPointer, Hex("48895c2408574883ec20498bd8488bf94533c0e838e40e00833dd9b6fd02004c8d8790000000498918743649c1e80c488d0d5a1005034181e0ffff1f00418bc048c1e8064183e03f488d14c10f0d0a90488b02488bc84c0fabc1f0480fb10a75ef488b5c2430c74760570007804883c4205fc3"));
                NameBody = new Region(Names.UnderlyingPointer, []);
                Regions = [Raiser, FactoryBody, ConstructorBody, DefaultConstructorBody, BaseConstructorBody];
                Branch(Raiser, 3, Factory.UnderlyingPointer); Rip(Raiser, 4, ThrowSlot); Branch(Raiser, 6, initializer); Branch(Raiser, 9, reset);
                Rip(FactoryBody, 2, FactoryFlag); Rip(FactoryBody, 4, TypeSlot); Branch(FactoryBody, 5, initializer); Rip(FactoryBody, 7, FactoryFlag);
                Rip(FactoryBody, 8, TypeSlot); Branch(FactoryBody, 9, allocator);
                Rip(FactoryBody, 13, NameFlag); Rip(FactoryBody, 15, MessageSlot); Branch(FactoryBody, 16, initializer); Rip(FactoryBody, 18, NameFlag);
                Rip(FactoryBody, 19, MessageSlot); Branch(FactoryBody, 22, CommonConstructor.UnderlyingPointer); Branch(FactoryBody, 28, nullRaiser);
                Rip(DefaultConstructorBody, 2, NameFlag); Rip(DefaultConstructorBody, 5, MessageSlot); Branch(DefaultConstructorBody, 6, initializer); Rip(DefaultConstructorBody, 8, NameFlag);
                Rip(DefaultConstructorBody, 9, MessageSlot); Branch(DefaultConstructorBody, 12, CommonConstructor.UnderlyingPointer);
                Branch(ConstructorBody, 7, baseCtor.UnderlyingPointer); Branch(BaseConstructorBody, 6, CommonConstructor.UnderlyingPointer);
                Rip(BaseConstructorBody, 7, BarrierFlag); Rip(BaseConstructorBody, 12, BarrierBitmap);
                var result = App.SystemTypes.SystemExceptionType.Fields.Single(field => field.Name is "_HResult" or "m_HResult");
                var param = exceptionType.BaseType.Fields.Single(field => field.Name is "_paramName" or "m_paramName");
                Displacement(FactoryBody, 24, result.Offset - 0x60); Displacement(DefaultConstructorBody, 13, result.Offset - 0x60);
                Displacement(ConstructorBody, 8, result.Offset - 0x60); Displacement(BaseConstructorBody, 26, result.Offset - 0x60);
                Displacement(BaseConstructorBody, 8, param.Offset - 0x90);
                Metadata[MessageSlot] = new StringLiteral("original message\0中文"); Metadata[TypeSlot] = exceptionType; Metadata[ThrowSlot] = Target;
                return;
            }
            Raiser = new Region(Target.UnderlyingPointer, (byte[])NativeRegisteredExceptionRecovery.RaiserTemplate.Clone());
            FactoryBody = new Region(Factory.UnderlyingPointer, (byte[])NativeRegisteredExceptionRecovery.FactoryTemplate.Clone());
            ConstructorBody = new Region(Constructor.UnderlyingPointer, (byte[])NativeRegisteredExceptionRecovery.ConstructorTemplate.Clone());
            var namePrefix = Hex("40534883ec20803d00000000004863d90f8500000000");
            var init = Hex("488d0d00000000e800000000f0830c2400");
            var dispatch = Hex("c605000000000183fb170f8700000000488d15000000008b8c9a000000004803caffe1");
            var leaf = Hex("488b05000000004883c4205bc3");
            var leafOffset = namePrefix.Length + init.Length * 25 + dispatch.Length;
            TableOffset = leafOffset + leaf.Length * 24;
            NameBody = new Region(Names.UnderlyingPointer, namePrefix.Concat(Enumerable.Range(0, 25).SelectMany(_ => init)).Concat(dispatch)
                .Concat(Enumerable.Range(0, 24).SelectMany(_ => leaf)).Concat(new byte[24 * 4]).ToArray());
            Regions = [Raiser, FactoryBody, ConstructorBody, NameBody];
            Rip(Raiser, 2, MessageSlot); Branch(Raiser, 3, initializer); Displacement(Raiser, 6, argument - 13);
            Branch(Raiser, 7, Factory.UnderlyingPointer); Rip(Raiser, 8, ThrowSlot); Branch(Raiser, 10, initializer); Branch(Raiser, 13, reset);
            Rip(FactoryBody, 4, FactoryFlag); Rip(FactoryBody, 8, TypeSlot); Branch(FactoryBody, 9, initializer); Rip(FactoryBody, 11, FactoryFlag);
            Branch(FactoryBody, 14, Names.UnderlyingPointer); Rip(FactoryBody, 15, TypeSlot); Branch(FactoryBody, 17, allocator);
            Branch(FactoryBody, 25, baseCtor.UnderlyingPointer); Branch(FactoryBody, 33, nullRaiser);
            var hresult = App.SystemTypes.SystemExceptionType.Fields.Single(field => field.Name is "_HResult" or "m_HResult");
            Displacement(FactoryBody, 28, hresult.Offset - 0x60); Displacement(ConstructorBody, 8, hresult.Offset - 0x60); Branch(ConstructorBody, 7, baseCtor.UnderlyingPointer);
            Rip(NameBody, 2, NameFlag); Branch(NameBody, 4, Names.UnderlyingPointer + (ulong)(namePrefix.Length + init.Length * 25 + 7));
            Rip(NameBody, 80, NameFlag); Branch(NameBody, 82, Names.UnderlyingPointer + (ulong)TableOffset);
            Rip(NameBody, 83, Names.UnderlyingPointer); Displacement(NameBody, 84, TableOffset);
            Metadata[MessageSlot] = new StringLiteral("original message\0中文"); Metadata[TypeSlot] = Factory.ReturnType; Metadata[ThrowSlot] = Target;
            for (var index = 0; index < 25; index++)
            {
                var slot = start + 0x500 + (ulong)index * 8;
                Rip(NameBody, 5 + index * 3, slot); Branch(NameBody, 6 + index * 3, initializer);
                Metadata[slot] = index == 24 ? App.SystemTypes.SystemStringType : new StringLiteral("name" + index);
                if (index < 24)
                {
                    Rip(NameBody, 87 + index * 4, slot);
                    BitConverter.GetBytes(leafOffset + leaf.Length * index).CopyTo(NameBody.Bytes, TableOffset + index * 4);
                }
            }
        }

        internal NativeClosure Native() => new(this, initializer, allocator, nullRaiser, reset);

        internal NativeRegisteredExceptionRecovery.Plan? Find() => NativeRegisteredExceptionRecovery.Find(Target,
            new NativeRegisteredExceptionRecovery.Evidence(Read, (address, length) => DataAvailable ? Read(address, length) : null,
                address => Metadata.TryGetValue(address, out var operand) ? operand : null,
                address => MetadataInitializationFlagRecovery.GetField(App, address), address => InitializerAvailable && address == initializer,
                address => AllocatorAvailable && address == allocator, address => NullAvailable && address == nullRaiser, address => ResetAvailable && address == reset,
                _ => AllocatorInitializesClass, _ => SlotsAvailable ? Metadata.Keys.ToArray() : null,
                (flag, bitmap) => BarrierAvailable && flag == BarrierFlag && bitmap == BarrierBitmap));
        private byte[]? Read(ulong address, int length)
        {
            if (!CodeAvailable) return null;
            var region = Regions.FirstOrDefault(region => address >= region.Address && address - region.Address <= (ulong)region.Bytes.Length && (ulong)length <= (ulong)region.Bytes.Length - (address - region.Address));
            return region?.Bytes.AsSpan((int)(address - region.Address), length).ToArray();
        }
        internal void Rip(Region region, int index, ulong target) => Patch(region, index, target, true);
        internal void Branch(Region region, int index, ulong target) => Patch(region, index, target, false);
        private static void Patch(Region region, int index, ulong target, bool memory)
        {
            var (instruction, offsets) = At(region, index); var position = (int)(instruction.IP - region.Address);
            var offset = memory ? offsets.DisplacementOffset : offsets.ImmediateOffset; var size = memory ? offsets.DisplacementSize : offsets.ImmediateSize;
            var displacement = checked((int)((long)target - (long)instruction.NextIP));
            if (size == 1) region.Bytes[position + offset] = unchecked((byte)(sbyte)displacement);
            else BitConverter.GetBytes(displacement).CopyTo(region.Bytes, position + offset);
        }
        internal void Displacement(Region region, int index, int delta)
        {
            var (instruction, offsets) = At(region, index); var position = (int)(instruction.IP - region.Address) + offsets.DisplacementOffset;
            var displacement = checked((int)instruction.MemoryDisplacement64 + delta);
            if (offsets.DisplacementSize == 1) region.Bytes[position] = unchecked((byte)(sbyte)displacement);
            else BitConverter.GetBytes(displacement).CopyTo(region.Bytes, position);
        }
        private static (NativeInstruction Instruction, ConstantOffsets Offsets) At(Region region, int index)
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(region.Bytes)); decoder.IP = region.Address;
            NativeInstruction instruction = default; for (var position = 0; position <= index; position++) instruction = decoder.Decode();
            return (instruction, decoder.GetConstantOffsets(instruction));
        }
    }
    // Execute the complete native helper, factory and selected name path.
    // Only runtime boundaries are relocated to controlled native storage:
    // metadata decode reads the already published slot, allocation supplies
    // a fresh zeroed object, the common base ctor records its two strings,
    // and Raise returns that object to the harness instead of unwinding CLR.
    private sealed class NativeClosure : IDisposable
    {
        private readonly X86PointerMemoryTests.NativeProgram cpu;
        private readonly NativeRun run;
        private readonly Dictionary<ulong, int> mapping = new();
        private readonly int messageOffset, paramOffset, hresultOffset;
        private const int DataOffset = 0x1000, ObjectOffset = 0x1200, MessageOffset = 0x1400, NamesOffset = 0x1500;
        private readonly byte[] initial = new byte[0x800];
        internal NativeClosure(Fixture f, ulong initializer, ulong allocator, ulong nullRaiser, ulong reset)
        {
            var baseCtor = f.CommonConstructor;
            messageOffset = f.App.SystemTypes.SystemExceptionType.Fields.Single(field => field.Name is "_message" or "m_message").Offset;
            paramOffset = f.Constructor.DeclaringType!.BaseType!.Fields.Single(field => field.Name is "_paramName" or "m_paramName").Offset;
            hresultOffset = f.App.SystemTypes.SystemExceptionType.Fields.Single(field => field.Name is "_HResult" or "m_HResult").Offset;
            mapping[f.Target.UnderlyingPointer] = 0; mapping[f.Factory.UnderlyingPointer] = 0x100;
            mapping[f.Names.UnderlyingPointer] = 0x300; mapping[f.Constructor.UnderlyingPointer] = 0x800;
            if (f.DefaultConstructorBody is { } defaultCtor) mapping[defaultCtor.Address] = 0x300;
            if (f.BaseConstructorBody is { } publicBase) mapping[publicBase.Address] = 0x600;
            mapping[f.BarrierFlag] = DataOffset + 0x80; mapping[f.BarrierBitmap] = DataOffset + 0x100;
            mapping[baseCtor.UnderlyingPointer] = 0x880; mapping[initializer] = 0x900; mapping[allocator] = 0x910;
            mapping[reset] = 0x920; mapping[nullRaiser] = 0x930;
            mapping[f.FactoryFlag] = DataOffset; mapping[f.NameFlag] = DataOffset + 8;
            mapping[f.MessageSlot] = DataOffset + 16; mapping[f.TypeSlot] = DataOffset + 24; mapping[f.ThrowSlot] = DataOffset + 32;
            var slot = DataOffset + 48;
            foreach (var address in f.Metadata.Keys.Where(address => !mapping.ContainsKey(address))) { mapping[address] = slot; slot += 8; }
            var program = Enumerable.Repeat((byte)0xcc, 0xa00).ToArray();
            foreach (var region in f.Regions)
            {
                var copied = (byte[])region.Bytes.Clone(); var limit = ReferenceEquals(region, f.NameBody) ? f.TableOffset : copied.Length;
                var decoder = Decoder.Create(64, new ByteArrayCodeReader(copied)); decoder.IP = region.Address;
                while (decoder.IP < region.Address + (ulong)limit)
                {
                    var instruction = decoder.Decode(); var offsets = decoder.GetConstantOffsets(instruction);
                    if (instruction.IsIPRelativeMemoryOperand) Patch(offsets.DisplacementOffset, Map(instruction.IPRelativeMemoryAddress, region));
                    if (instruction.Op0Kind == OpKind.NearBranch64) Patch(offsets.ImmediateOffset, Map(instruction.NearBranchTarget, region));
                    void Patch(int offset, int destination)
                    {
                        var at = (int)(instruction.IP - region.Address); var displacement = destination - (mapping[region.Address] + at + instruction.Length);
                        var size = instruction.IsIPRelativeMemoryOperand ? offsets.DisplacementSize : offsets.ImmediateSize;
                        if (size == 1) copied[at + offset] = unchecked((byte)(sbyte)displacement);
                        else BitConverter.GetBytes(displacement).CopyTo(copied, at + offset);
                    }
                }
                copied.CopyTo(program, mapping[region.Address]);
            }
            // The native raiser has no return. The controlled Raise boundary
            // returns only to this test-only epilogue after the original call.
            Hex("4883c4205bc3").CopyTo(program, f.Raiser.Bytes.Length);
            var ctor = Hex(f.DefaultFactory ? "48899100000000c3" : "488991000000004c898100000000c3");
            BitConverter.GetBytes(messageOffset).CopyTo(ctor, 3); if (!f.DefaultFactory) BitConverter.GetBytes(paramOffset).CopyTo(ctor, 10);
            ctor.CopyTo(program, 0x880); Hex("488b01c3").CopyTo(program, 0x900);
            var allocate = Hex("488d0500000000c3"); BitConverter.GetBytes(ObjectOffset - 0x917).CopyTo(allocate, 3); allocate.CopyTo(program, 0x910);
            Hex("488bc1c3").CopyTo(program, 0x920); Hex("4831c0c3").CopyTo(program, 0x930);
            cpu = new X86PointerMemoryTests.NativeProgram(program, writableDataSize: initial.Length);
            run = Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
            foreach (var (address, operand) in f.Metadata)
            {
                var target = operand is StringLiteral text ? address == f.MessageSlot ? MessageOffset : NamesOffset + int.Parse(text.Value.Substring(4)) * 16 : ObjectOffset + 0x100;
                BitConverter.GetBytes((long)(cpu.CodeAddress + target)).CopyTo(initial, mapping[address] - DataOffset);
                if (operand is StringLiteral value) Encoding.Unicode.GetBytes(value.Value + "\0").CopyTo(initial, target - DataOffset);
            }
            int Map(ulong address, Region current)
            {
                if (mapping.TryGetValue(address, out var result)) return result;
                if (address >= current.Address && address < current.Address + (ulong)current.Bytes.Length)
                    return mapping[current.Address] + (int)(address - current.Address);
                var owner = f.Regions.Single(region => address >= region.Address && address < region.Address + (ulong)region.Bytes.Length);
                return mapping[owner.Address] + (int)(address - owner.Address);
            }
        }
        internal (string? ParamName, string Message, int HResult, byte FactoryFlag, byte NameFlag) Run(byte factoryFlag, byte nameFlag, NativeRegisteredExceptionRecovery.Plan plan)
        {
            var before = (byte[])initial.Clone(); before[0] = factoryFlag; before[8] = nameFlag;
            Marshal.Copy(before, 0, cpu.CodeAddress + DataOffset, before.Length);
            var result = run(); Assert.That(result, Is.EqualTo(cpu.CodeAddress + ObjectOffset));
            var name = Marshal.ReadIntPtr(result, paramOffset); var message = Marshal.ReadIntPtr(result, messageOffset);
            Assert.That(name, Is.EqualTo(plan.ParamName == null ? 0 : cpu.CodeAddress + NamesOffset + int.Parse(plan.ParamName.Substring(4)) * 16));
            Assert.That(message, Is.EqualTo(cpu.CodeAddress + MessageOffset));
            var after = new byte[before.Length]; Marshal.Copy(cpu.CodeAddress + DataOffset, after, 0, after.Length);
            var expected = (byte[])before.Clone(); expected[0] = factoryFlag == 0 ? (byte)1 : factoryFlag; expected[8] = nameFlag == 0 ? (byte)1 : nameFlag;
            BitConverter.GetBytes((long)message).CopyTo(expected, ObjectOffset - DataOffset + messageOffset);
            BitConverter.GetBytes((long)name).CopyTo(expected, ObjectOffset - DataOffset + paramOffset);
            BitConverter.GetBytes(unchecked((int)0x80131502)).CopyTo(expected, ObjectOffset - DataOffset + hresultOffset);
            Assert.That(after, Is.EqualTo(expected), "all native storage outside the exact exception fields and two zero guards is unchanged");
            return (plan.ParamName == null ? null : Marshal.PtrToStringUni(name, plan.ParamName.Length), Marshal.PtrToStringUni(message, plan.Message.Length)!, Marshal.ReadInt32(result, hresultOffset), after[0], after[8]);
        }
        public void Dispose() => cpu.Dispose();
        [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeRun();
    }
    private sealed class Language : IDisposable
    {
        private readonly CultureInfo saved = CultureInfo.CurrentUICulture;
        internal Language(string name) => CultureInfo.CurrentUICulture = CultureInfo.GetCultureInfo(name);
        public void Dispose() => CultureInfo.CurrentUICulture = saved;
    }
    private sealed record Region(ulong Address, byte[] Bytes);
    private static byte[] Hex(string text) => Convert.FromHexString(text);
}
