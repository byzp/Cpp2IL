using System;
using System.Collections.Generic;
using System.IO;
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
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using LibCpp2IL;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.PE;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeGenericPropertyFieldReadsTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        // The small image strips these unused closed getters. Install three
        // synthetic registrations in this test's in-memory PE/model, then run
        // the production registration, byte, field and method-contract proofs.
        Install("System.Collections.Generic.List`1+Enumerator", "get_Current", 1, "488B4110C3");
        Install("System.Collections.Generic.Dictionary`2+Enumerator", "get_Current", 2, "0F104210488BC10F1101C3");
        Install("System.Collections.Generic.KeyValuePair`2", "get_Value", 2, "488B4108C3");
        Install("System.Collections.Generic.KeyValuePair`2", "get_Key", 2, "488B01C3");

        void Install(string typeName, string methodName, int count, string hex)
        {
            var method = app.AssembliesByName["mscorlib"].GetTypeByFullName(typeName)!.Methods.Single(method => method.Name == methodName);
            var seed = app.ConcreteGenericMethodsByRef.Values.First(candidate => candidate.TypeGenericParameters.Count == count
                && candidate.MethodGenericParameters.Count == 0 && candidate.TypeGenericParameters.All(type => ReferenceEquals(type, app.SystemTypes.SystemObjectType)));
            var index = app.Metadata.genericMethodTables.First(table => ReferenceEquals(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), seed.MethodRef)).GenericMethodIndex;
            var spec = (Il2CppMethodSpec)typeof(object).GetMethod("MemberwiseClone", BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(app.Metadata.GetMethodSpec(index), null)!;
            spec.methodDefinitionIndex = method.Definition!.MethodIndex;
            var pe = (PE)app.Binary; var bytes = Convert.FromHexString(hex);
            var raw = (byte[])typeof(PE).GetField("raw", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(pe)!;
            var used = app.Binary.ConcreteGenericMethods.Values.SelectMany(value => value).Select(value => value.GenericVariantPtr).ToHashSet();
            var address = app.MethodsByAddress.Keys.First(address => address != 0 && !used.Contains(address)
                && pe.GetRuntimeFunctionRange(address) is { } range && range.Start == address && range.End - address >= (ulong)bytes.Length
                && pe.IsExceptionHandlerFree(address) && pe.TryReadReadOnlyUnrelocatedBytes(address, bytes.Length + 32, out _));
            bytes.CopyTo(raw, checked((int)pe.MapVirtualAddressToRaw(address)));
            var registration = new Cpp2IlMethodRef(spec) { GenericVariantPtr = address };
            app.Binary.ConcreteGenericMethods[method.Definition] = [registration];
            app.ConcreteGenericMethodsByRef.Add(registration, new ConcreteGenericMethodAnalysisContext(registration, app));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ClosedGettersPreserveNativeCurrentCopiesAndReferenceIdentityThroughCSharp(bool dictionary)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var plan = Plan(dictionary);
        var assembly = new AssemblyDefinition("GenericGetter" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("GenericGetter.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var whole = Emit("Whole", false, false);
        Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, whole), Is.Not.Null);
        if (dictionary) Emit("Value", true, false);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var wholeCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(dictionary ? "0F104210488BC10F1101C3" : "488B4110C3"));
        using var valueCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488B4118C3"));
        var nativeWhole = Marshal.GetDelegateForFunctionPointer<NativeGet>(wholeCpu.Address);
        var nativeValue = Marshal.GetDelegateForFunctionPointer<NativeGet>(valueCpu.Address);
        var input = Marshal.AllocHGlobal(64); var output = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var binary in new[] { image, Recompile(image) })
            {
                var calls = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!;
                object?[] values = [null, new object(), new string('x', 3), new string('x', 3)];
                foreach (var first in Enumerable.Range(0, values.Length))
                foreach (var second in Enumerable.Range(0, values.Length))
                {
                    object enumerator = dictionary ? new Dictionary<object, object>().GetEnumerator() : new List<object>().GetEnumerator();
                    var current = dictionary ? (object)new KeyValuePair<object?, object?>(values[first], values[second]) : values[first];
                    enumerator.GetType().GetField("_current", BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(enumerator, current);
                    var seed = Enumerable.Range(0, 64).Select(index => (byte)(index * 19 + 3)).ToArray();
                    Marshal.Copy(seed, 0, input, seed.Length); Marshal.Copy(seed, 0, output, seed.Length);
                    Marshal.WriteInt64(input, 16, first); Marshal.WriteInt64(input, 24, second);
                    GC.Collect(2, GCCollectionMode.Forced, true, true);
                    var actual = calls.GetMethod("Whole")!.Invoke(null, [enumerator]);
                    if (dictionary)
                    {
                        Assert.That(nativeWhole(output, input), Is.EqualTo(output));
                        var pair = (KeyValuePair<object?, object?>)actual!;
                        Assert.That(pair.Key, Is.SameAs(values[Marshal.ReadInt32(output)]));
                        Assert.That(pair.Value, Is.SameAs(values[Marshal.ReadInt32(output, 8)]));
                        var projected = calls.GetMethod("Value")!.Invoke(null, [enumerator]);
                        Assert.That(projected, Is.SameAs(values[(int)nativeValue(input, 0)]));
                        var after = new byte[64]; Marshal.Copy(output, after, 0, after.Length);
                        BitConverter.GetBytes((long)first).CopyTo(seed, 0); BitConverter.GetBytes((long)second).CopyTo(seed, 8);
                        Assert.That(after, Is.EqualTo(seed));
                    }
                    else Assert.That(actual, Is.SameAs(values[(int)nativeWhole(input, 0)]));
                    GC.KeepAlive(values); GC.KeepAlive(enumerator);
                }
            }
        }
        finally { Marshal.FreeHGlobal(input); Marshal.FreeHGlobal(output); }

        MethodDefinition Emit(string name, bool projection, bool address)
        {
            var receiver = new LocalVariable("enumerator", new Register(null, "enumerator"), new ByRefTypeAnalysisContext(plan.Enumerator)) { ParameterIndex = 0 };
            var resultType = projection ? app.SystemTypes.SystemObjectType : plan.Current.FieldType;
            var result = new LocalVariable("result", new Register(null, "result"), address ? new ByRefTypeAnalysisContext(resultType) : resultType);
            FieldAnalysisContext field = projection ? NativeScalarFieldAccessAnalysisContext.CreateSlice(plan.Current, new MemoryOperand { WidthBits = 64 }, 8) : plan.Current;
            IOperand source = new FieldReference(field, receiver, field.Offset); if (address) source = new AddressOf(source);
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, name, result.Type!, MethodAttributes.Public | MethodAttributes.Static,
                [receiver.Type!]) { Locals = [receiver, result], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph(
                    [new Instruction(0, OpCode.Move, result, source), new Instruction(1, OpCode.Return, result)]) };
            var emitted = new MethodDefinition(name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(result.Type!.ToTypeSignature(), [receiver.Type!.ToTypeSignature()])); owner.Methods.Add(emitted);
            var baseGetter = plan.Enumerator.GenericType.Methods.Single(method => method.Name == "get_Current");
            var resolved = RuntimeGenericMethodResolution.Resolve(baseGetter, plan.Enumerator.GenericArguments.ToArray(), [], true);
            Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, emitted), Is.Not.Null,
                "initialized=" + app.HasFinishedInitializing + "; resolved=" + resolved?.FullNameWithSignature + " @" + resolved?.UnderlyingPointer.ToString("X")
                + "; property=" + string.Join(';', plan.Enumerator.GenericType.Properties.Select(property => property.Name + ":" + property.Getter?.Name)));
            IlGenerator.GenerateIlDirect(context, emitted);
            Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            return emitted;
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void GetterCopiesCannotExposeMutablePrivateStorage(bool projection)
    {
        var plan = Plan(true);
        var receiver = new LocalVariable("enumerator", new Register(null, "enumerator"), new ByRefTypeAnalysisContext(plan.Enumerator)) { ParameterIndex = 0 };
        FieldAnalysisContext field = projection ? NativeScalarFieldAccessAnalysisContext.CreateSlice(plan.Current, new MemoryOperand { WidthBits = 64 }, 8) : plan.Current;
        var resultType = new ByRefTypeAnalysisContext(projection ? app.SystemTypes.SystemObjectType : plan.Current.FieldType);
        var result = new LocalVariable("result", new Register(null, "result"), resultType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Address", resultType, MethodAttributes.Public | MethodAttributes.Static,
            [receiver.Type!]) { Locals = [receiver, result], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph(
                [new Instruction(0, OpCode.Move, result, new AddressOf(new FieldReference(field, receiver, field.Offset))), new Instruction(1, OpCode.Return, result)]) };
        var module = new ModuleDefinition("Address.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Address", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(resultType.ToTypeSignature(), [receiver.Type!.ToTypeSignature()])); owner.Methods.Add(emitted);
        Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, emitted), Is.Not.Null);
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIlDirect(context, emitted));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OpenGetterCallsPreserveBothGenericScopesAndReferenceIdentityThroughCSharp(bool key)
    {
        var plan = Plan(true);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        var first = new GenericParameterTypeAnalysisContext("TKey", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.ReferenceTypeConstraint, context);
        var second = new GenericParameterTypeAnalysisContext("TValue", 1, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.ReferenceTypeConstraint, context);
        context.GenericParameters.AddRange([first, second]);
        var enumType = new GenericInstanceTypeAnalysisContext(plan.Enumerator.GenericType, [first, second]);
        var current = new ConcreteGenericFieldAnalysisContext(((ConcreteGenericFieldAnalysisContext)plan.Current).BaseFieldContext, enumType, 16);
        var pairType = (GenericInstanceTypeAnalysisContext)current.FieldType;
        var pairDefinitionField = pairType.GenericType.Fields.Where(field => !field.IsStatic).ElementAt(key ? 0 : 1);
        var component = new ConcreteGenericFieldAnalysisContext(pairDefinitionField, pairType, key ? 0 : 8);
        var receiver = new LocalVariable("source", new Register(null, "source"), new ByRefTypeAnalysisContext(enumType)) { ParameterIndex = 0 };
        var pair = new LocalVariable("pair", new Register(null, "pair"), pairType);
        var result = new LocalVariable("result", new Register(null, "result"), key ? first : second);
        context.ReturnType = result.Type!;
        var shared = new OpenGenericSharedMethodAnalysisContext(context, 1) { Locals = [receiver, pair, result], ParameterLocals = [receiver] };
        var assembly = new AssemblyDefinition("OpenGetter" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("OpenGetter.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(result.Type!.ToTypeSignature(), 2, [receiver.Type!.ToTypeSignature()])); owner.Methods.Add(emitted);
        emitted.GenericParameters.Add(new GenericParameter("TKey", A.GenericParameterAttributes.ReferenceTypeConstraint));
        emitted.GenericParameters.Add(new GenericParameter("TValue", A.GenericParameterAttributes.ReferenceTypeConstraint));
        var getCurrent = NativePropertyFieldReads.FindGetterInCaller(current, emitted, shared);
        var getComponent = NativePropertyFieldReads.FindGetterInCaller(component, emitted, shared);
        Assert.That(getCurrent, Is.Not.Null); Assert.That(getComponent, Is.Not.Null);
        Assert.That(NativeMethodInfoDispatchRecovery.SameType(getCurrent!.ReturnType, pairType), Is.True);
        Assert.That(NativeMethodInfoDispatchRecovery.SameType(getComponent!.ReturnType, result.Type!), Is.True);
        shared.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Call, getCurrent, pair, receiver) { ManagedCallTarget = getCurrent },
            new Instruction(1, OpCode.Call, getComponent, result, new AddressOf(pair)) { ManagedCallTarget = getComponent },
            new Instruction(2, OpCode.Return, result)]);
        IlGenerator.GenerateIlDirect(shared, emitted);
        Assert.That(shared.AnalysisWarnings, Is.Empty); Assert.That(shared.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var binary in new[] { image, Recompile(image) })
        {
            var run = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!.MakeGenericMethod(typeof(string), typeof(object));
            var name = new string('k', 7); var marker = new object();
            var values = new Dictionary<string, object> { [name] = marker };
            var enumerator = values.GetEnumerator(); Assert.That(enumerator.MoveNext(), Is.True);
            GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
            object[] parameters = [enumerator];
            Assert.That(run.Invoke(null, parameters), Is.SameAs(key ? name : marker));
            Assert.That(((Dictionary<string, object>.Enumerator)parameters[0]).Current.Value, Is.SameAs(marker));
        }
    }

    [TestCase("overridable")]
    [TestCase("synchronized")]
    [TestCase("wrong field offset")]
    public void OnlyTheExactClosedGetterContractCanForwardAFieldRead(string reason)
    {
        var plan = Plan(true);
        var module = new ModuleDefinition("Contract.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var caller = new MethodDefinition("Call", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); owner.Methods.Add(caller);
        var getter = plan.Enumerator.GenericType.Methods.Single(method => method.Name == "get_Current");
        Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, caller), Is.Not.Null);
        var attributes = getter.OverrideAttributes; var implementation = getter.OverrideImplAttributes; var offset = plan.Current.OverrideOffset;
        try
        {
            if (reason == "overridable") getter.Attributes &= ~MethodAttributes.Final;
            if (reason == "synchronized") getter.ImplAttributes |= MethodImplAttributes.Synchronized;
            if (reason == "wrong field offset") plan.Current.OverrideOffset = 8;
            Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, caller), Is.Null);
        }
        finally { getter.OverrideAttributes = attributes; getter.OverrideImplAttributes = implementation; plan.Current.OverrideOffset = offset; }
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void PrivateCurrentSnapshotsPreserveOriginalReferencesAcrossReplacementAndCollection(bool snapshot, bool key)
    {
        var fixture = CurrentFixture(snapshot, key);
        Assert.That(NativeGenericCurrentReads.Run(fixture.Context), Is.True);
        Assert.That(NativeGenericCurrentReads.IsPrivateEnumerator(fixture.Context, fixture.Storage), Is.True);
        Assert.That(fixture.Context.ControlFlowGraph!.Instructions.Any(instruction => instruction.Operands.OfType<MemoryOperand>()
            .Any(memory => ReferenceEquals(memory.Base, fixture.Storage) || ReferenceEquals(memory.Base, fixture.Spill))), Is.False);
        IlGenerator.GenerateIlDirect(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.AnalysisWarnings, Is.Empty);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        foreach (var binary in new[] { image, Recompile(image) })
        {
            var run = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!
                .MakeGenericMethod(typeof(string), typeof(object));
            foreach (var oldValue in new object?[] { null, new object(), new string('v', 7) })
            {
                var oldKey = new string('k', 7); var newKey = new string('k', 7); var newValue = new object();
                var first = new Dictionary<string, object?> { [oldKey] = oldValue }.GetEnumerator();
                var second = new Dictionary<string, object> { [newKey] = newValue }.GetEnumerator();
                Assert.That(first.MoveNext() && second.MoveNext(), Is.True);
                Assert.That(run.Invoke(null, [first, second]), Is.SameAs(snapshot ? key ? oldKey : oldValue : key ? newKey : newValue));
            }
        }
    }

    [TestCase("enumerator escape")]
    [TestCase("enumerator alias")]
    [TestCase("foreign scope")]
    [TestCase("shared input")]
    [TestCase("unproven member")]
    [TestCase("wrong receiver slot")]
    public void CurrentReadsRequirePrivateOwnedStorage(string reason)
    {
        var fixture = CurrentFixture(false, true);
        var graph = fixture.Context.ControlFlowGraph!;
        var storage = fixture.Storage;
        if (reason == "enumerator escape") graph.Blocks.First(block => block.Instructions.Count != 0).Instructions.Insert(1,
            new Instruction(9, OpCode.Move, new LocalVariable("alias", new Register(null, "alias")), new AddressOf(storage)));
        if (reason == "enumerator alias") graph.Blocks.First(block => block.Instructions.Count != 0).Instructions.Insert(1,
            new Instruction(9, OpCode.Move, new LocalVariable("copy", new Register(null, "copy"), storage.Type), storage));
        if (reason == "foreign scope")
        {
            var foreign = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Foreign", app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.Static, []);
            var other = new GenericParameterTypeAnalysisContext("TKey", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
                GenericParameterAttributes.ReferenceTypeConstraint, foreign);
            storage.Type = new GenericInstanceTypeAnalysisContext(((GenericInstanceTypeAnalysisContext)storage.Type!).GenericType,
                [other, ((GenericInstanceTypeAnalysisContext)storage.Type).GenericArguments[1]]);
        }
        if (reason == "shared input") storage.ParameterIndex = 0;
        if (reason is "unproven member" or "wrong receiver slot")
        {
            var type = (GenericInstanceTypeAnalysisContext)storage.Type!;
            MethodAnalysisContext target = reason == "unproven member"
                ? new InjectedMethodAnalysisContext(type, "MoveNext", app.SystemTypes.SystemBooleanType, MethodAttributes.Public, [])
                : new ConcreteGenericMethodAnalysisContext(type.GenericType.Methods.Single(method => method.Name == "MoveNext"), type.GenericArguments, []);
            graph.Blocks.First(block => block.Instructions.Count != 0).Instructions.Insert(1, reason == "wrong receiver slot"
                ? new Instruction(9, OpCode.Call, target, new AddressOf(storage), new Immediate(0))
                : new Instruction(9, OpCode.Call, target, new LocalVariable("result", new Register(null, "result")), new AddressOf(storage)));
        }
        Assert.That(NativeGenericCurrentReads.Run(fixture.Context), Is.False);
        Assert.That(graph.Instructions.Any(instruction => instruction.ManagedCallTarget != null), Is.False);
    }

    [TestCase("spill escape")]
    [TestCase("second writer")]
    [TestCase("partial read")]
    [TestCase("unaligned read")]
    [TestCase("read before store")]
    [TestCase("observable vector")]
    public void CurrentSnapshotsRefuseUnprovenByteOrAddressObservations(string reason)
    {
        var fixture = CurrentFixture(true, false);
        var instructions = fixture.Context.ControlFlowGraph!.Blocks.First(block => block.Instructions.Count != 0).Instructions;
        var read = fixture.Context.ControlFlowGraph.Instructions.Single(instruction => instruction.Index == 6);
        if (reason == "spill escape") instructions.Insert(3, new Instruction(9, OpCode.Move,
            new LocalVariable("address", new Register(null, "address")), new AddressOf(fixture.Spill)));
        if (reason == "second writer") instructions.Insert(3, new Instruction(9, OpCode.Move,
            new MemoryOperand(fixture.Spill) { WidthBits = 64 }, new Immediate(0)));
        if (reason == "partial read" || reason == "unaligned read")
        {
            var memory = (MemoryOperand)read.Operands[1];
            if (reason == "partial read") memory.WidthBits = 32;
            else memory.RequiredAlignment = 16;
            read.SetOperand(1, memory);
        }
        if (reason == "read before store")
        {
            fixture.Context.ControlFlowGraph.Blocks.Single(block => block.Instructions.Contains(read)).Instructions.Remove(read);
            instructions.Insert(1, read);
        }
        if (reason == "observable vector") instructions.Insert(3, new Instruction(9, OpCode.IntegerExtract,
            new LocalVariable("bits", new Register(null, "bits")), fixture.Vector, new Immediate(64), new Immediate(0), new Immediate(0)));
        Assert.That(NativeGenericCurrentReads.Run(fixture.Context), Is.False);
        Assert.That(fixture.Vector.Type, Is.Null);
        Assert.That(fixture.Spill.Type, Is.Null);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OnlyUnusedSimdInputsOfAReferenceSignatureCanKeepTheSnapshotAlive(bool referenceSignature)
    {
        var fixture = CurrentFixture(true, false);
        var type = (GenericInstanceTypeAnalysisContext)fixture.Storage.Type!;
        var list = new GenericInstanceTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!,
            [referenceSignature ? type.GenericArguments[0] : app.SystemTypes.SystemDoubleType]);
        var add = new ConcreteGenericMethodAnalysisContext(list.GenericType.Methods.Single(method => method.Name == "Add"), list.GenericArguments, []);
        var info = new RuntimeMethodInfoAnalysisContext(add, list.DeclaringAssembly);
        var raw = new Instruction(9, OpCode.IndirectCall, new LocalVariable("entry", new Register(null, "rax")),
            new LocalVariable("unused", new Register(null, "rax", 2)),
            new LocalVariable("list", new Register(null, "rcx"), list), new Immediate(0), info, new Immediate(0),
            fixture.Vector, new Immediate(0), new Immediate(0), new Immediate(0))
            { NativeArgumentRegisters = ["rcx", "rdx", "r8", "r9", "xmm0", "xmm1", "xmm2", "xmm3"] };
        fixture.Context.ControlFlowGraph!.Blocks.First(block => block.Instructions.Count != 0).Instructions.Insert(3, raw);
        Assert.That(NativeGenericCurrentReads.Run(fixture.Context), Is.EqualTo(referenceSignature));
        Assert.That(raw.OpCode, Is.EqualTo(OpCode.IndirectCall), "Snapshot recovery must leave native dispatch proof to its binder.");
        Assert.That(raw.Operands, Does.Contain(fixture.Vector));
    }

    [TestCase("native entry")]
    [TestCase("adjustor")]
    [TestCase("missing registration")]
    [TestCase("field offset")]
    [TestCase("ordinary caller")]
    public void ScopedGettersRequireACompleteConsistentNativeRegistrationProof(string mismatch)
    {
        var fixture = CurrentFixture(false, true);
        var type = (GenericInstanceTypeAnalysisContext)fixture.Storage.Type!;
        var field = NativeCollectionEnumeratorInitialization.Layout(type, fixture.Context)!.Current;
        var getter = (ConcreteGenericMethodAnalysisContext)NativePropertyFieldReads.FindGetterInCaller(field, fixture.Method, fixture.Context)!;
        Assert.That(getter, Is.Not.Null);
        var registration = getter.NativeEntryRegistration!;
        var key = getter.BaseMethodContext.Definition!;
        var extra = (Cpp2IlMethodRef)typeof(object).GetMethod("MemberwiseClone", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(registration, null)!;
        if (mismatch == "native entry") extra.GenericVariantPtr += 16;
        if (mismatch == "adjustor") extra.AdjustorThunkPtr = 1;
        var entries = app.Binary.ConcreteGenericMethods[key];
        var include = mismatch is "native entry" or "adjustor" or "missing registration";
        try
        {
            if (include)
            {
                entries.Add(extra);
                if (mismatch != "missing registration") app.ConcreteGenericMethodsByRef.Add(extra,
                    ConcreteGenericMethodAnalysisContext.WithNativeBody(getter.BaseMethodContext,
                        [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType], [], extra));
            }
            if (mismatch == "field offset") field.OverrideOffset = 8;
            Assert.That(NativePropertyFieldReads.FindGetterInCaller(field, fixture.Method,
                mismatch == "ordinary caller" ? fixture.Context.OpenDefinition : fixture.Context), Is.Null);
        }
        finally
        {
            if (include) { entries.Remove(extra); app.ConcreteGenericMethodsByRef.Remove(extra); }
        }
    }

    private (AssemblyDefinition Assembly, MethodDefinition Method, OpenGenericSharedMethodAnalysisContext Context,
        LocalVariable Storage, LocalVariable Spill, LocalVariable Vector) CurrentFixture(bool snapshot, bool key)
    {
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        var first = new GenericParameterTypeAnalysisContext("TKey", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            GenericParameterAttributes.ReferenceTypeConstraint, context);
        var second = new GenericParameterTypeAnalysisContext("TValue", 1, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            GenericParameterAttributes.ReferenceTypeConstraint, context);
        context.GenericParameters.AddRange([first, second]);
        var type = new GenericInstanceTypeAnalysisContext(Plan(true).Enumerator.GenericType, [first, second]);
        var source = new LocalVariable("source", new Register(null, "source"), type) { ParameterIndex = 0 };
        var replacement = new LocalVariable("replacement", new Register(null, "replacement"), type) { ParameterIndex = 1 };
        context.Parameters.Add(new InjectedParameterAnalysisContext("source", type, ParameterAttributes.None, 0, context));
        context.Parameters.Add(new InjectedParameterAnalysisContext("replacement", type, ParameterAttributes.None, 1, context));
        var storage = new LocalVariable("copy", new Register(null, "native_stack_copy_fixture") { IsStorage = true }, type);
        var spill = new LocalVariable("spill", new Register(null, "native_stack_wide_fixture") { IsStorage = true });
        var vector = new LocalVariable("vector", new Register(null, "xmm0", 1));
        var result = new LocalVariable("result", new Register(null, "result"), key ? first : second);
        context.ReturnType = result.Type!;
        var assembly = new AssemblyDefinition("PrivateCurrent" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PrivateCurrent.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(result.Type!.ToTypeSignature(), 2, [type.ToTypeSignature(), type.ToTypeSignature()])); owner.Methods.Add(emitted);
        emitted.GenericParameters.Add(new GenericParameter("TKey", A.GenericParameterAttributes.ReferenceTypeConstraint));
        emitted.GenericParameters.Add(new GenericParameter("TValue", A.GenericParameterAttributes.ReferenceTypeConstraint));
        context.PutExtraData("AsmResolverMethod", emitted);
        var collectContext = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Collect", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, []);
        var collect = new MethodDefinition("Collect", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); owner.Methods.Add(collect);
        collect.CilMethodBody = new CilMethodBody();
        collect.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!));
        collect.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        collectContext.PutExtraData("AsmResolverMethod", collect);
        var body = new List<Instruction> { new(0, OpCode.Move, storage, source) };
        if (snapshot)
        {
            body.Add(new Instruction(1, OpCode.Move, vector, new MemoryOperand(storage, addend: 16) { WidthBits = 128 }));
            body.Add(new Instruction(2, OpCode.Move, new MemoryOperand(spill) { WidthBits = 128 }, vector));
        }
        body.Add(new Instruction(3, OpCode.Move, storage, replacement));
        body.Add(new Instruction(4, OpCode.CallVoid, collectContext));
        body.Add(new Instruction(6, OpCode.Move, result,
            new MemoryOperand(snapshot ? spill : storage, addend: snapshot ? key ? 0 : 8 : key ? 16 : 24) { WidthBits = 64 }));
        body.Add(new Instruction(7, OpCode.Return, result));
        var shared = new OpenGenericSharedMethodAnalysisContext(context, 1) { Locals = [source, replacement, storage, result],
            ParameterLocals = [source, replacement], ControlFlowGraph = new ISILControlFlowGraph(body) };
        if (snapshot) shared.Locals.AddRange([spill, vector]);
        return (assembly, emitted, shared, storage, spill, vector);
    }

    private NativeCollectionEnumeratorInitialization.Initialization Plan(bool dictionary)
    {
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName(dictionary
            ? "System.Collections.Generic.Dictionary`2+Enumerator" : "System.Collections.Generic.List`1+Enumerator")!;
        var type = new GenericInstanceTypeAnalysisContext(definition, dictionary
            ? [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType] : [app.SystemTypes.SystemObjectType]);
        var plan = NativeCollectionEnumeratorInitialization.Layout(type); Assert.That(plan, Is.Not.Null); return plan!;
    }

    private static byte[] Recompile(byte[] binary)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("GenericGetter.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("GenericGetter.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        Assert.That(source, Does.Contain(".Current").And.Not.Contain("_current").And.Not.Contain("_dictionary"));
        var compilation = CSharpCompilation.Create("GenericGetterSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeGet(nint first, nint second);
}
