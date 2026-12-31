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
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class LeadingScalarAddressTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void PrivateLeadingAddressesKeepHeapAliasesAcrossCollection(bool nested)
    {
        RequireNative();
        using var fixture = new PrivateFixture(nested, null);
        fixture.Generate();
        Assert.That(fixture.Caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(fixture.Run.CilMethodBody!.Instructions.Any(i => i.Operand is IMethodDescriptor method
            && method.Name!.ToString().StartsWith("Cpp2IL_AddressPrivateStorage", StringComparison.Ordinal)), Is.True);
        Assert.That(fixture.Run.CilMethodBody.Instructions.Any(i => i.OpCode == CilOpCodes.Ldobj), Is.False);
        var original = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);

        // Replace only the scalar consumer with the identical physical byref
        // signature. This makes a copied receiver observable: the consumer
        // collects and writes through the generated address before hashing it.
        var touch = new MethodDefinition("Touch", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(fixture.Module.CorLibTypeFactory.Int32,
                [fixture.Module.CorLibTypeFactory.Single.MakeByReferenceType()]));
        fixture.Calls.Methods.Add(touch);
        touch.CilMethodBody = new CilMethodBody();
        var il = touch.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Call, fixture.Module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!));
        il.Add(CilOpCodes.Ldc_R4, -31.25f); il.Add(CilOpCodes.Stind_R4);
        il.Add(CilOpCodes.Ldarg_0);
        var consumer = fixture.Run.CilMethodBody.Instructions.Single(i => i.Operand is IMethodDescriptor method && method.Name == "GetHashCode");
        il.Add(CilOpCodes.Call, (IMethodDescriptor)consumer.Operand!); il.Add(CilOpCodes.Ret);
        consumer.Operand = touch;
        var mutated = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        using var native = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("c7010000fac18b01c3"));
        var write = Marshal.GetDelegateForFunctionPointer<NativeWrite>(native.Address);
        var memory = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var (image, changes) in new[] { (original, false), (NativeScalarStackStorageTests.Recompile(original), false),
                         (mutated, true), (NativeScalarStackStorageTests.Recompile(mutated), true) })
            {
                var loaded = System.Reflection.Assembly.Load(image);
                var innerType = loaded.GetType("Tests.Inner")!;
                var rootType = loaded.GetType(nested ? "Tests.Root" : "Tests.Inner")!;
                var holderType = loaded.GetType("Tests.Holder")!;
                var first = innerType.GetField("First", BindingFlags.Instance | BindingFlags.NonPublic)!;
                Assert.That(first.IsPrivate && !first.IsInitOnly, Is.True);
                foreach (var bits in new[] { 0, int.MinValue, 1, -1, 0x3f800000, 0x7f800000, 0x7fc01234, unchecked((int)0xffc54321) })
                {
                    var marker = new object();
                    var inner = Activator.CreateInstance(innerType)!;
                    var value = BitConverter.Int32BitsToSingle(bits);
                    first.SetValue(inner, value); innerType.GetField("Marker")!.SetValue(inner, marker);
                    var root = nested ? Activator.CreateInstance(rootType)! : inner;
                    if (nested) { rootType.GetField("Payload")!.SetValue(root, inner); rootType.GetField("Neighbor")!.SetValue(root, 73f); }
                    var holder = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holderType);
                    holderType.GetField("Storage")!.SetValue(holder, root);
                    var observed = (int)loaded.GetType("Tests.Calls")!.GetMethod("Heap")!.Invoke(null, [holder])!;
                    var resultRoot = holderType.GetField("Storage")!.GetValue(holder)!;
                    var resultInner = nested ? rootType.GetField("Payload")!.GetValue(resultRoot)! : resultRoot;
                    Marshal.WriteInt32(memory, bits); Marshal.WriteInt32(memory, 16, 73);
                    var expected = changes ? write(memory) : value.GetHashCode();
                    Assert.That(observed, Is.EqualTo(expected));
                    Assert.That(BitConverter.SingleToInt32Bits((float)first.GetValue(resultInner)!),
                        Is.EqualTo(changes ? BitConverter.SingleToInt32Bits(-31.25f) : bits));
                    Assert.That(innerType.GetField("Marker")!.GetValue(resultInner), Is.SameAs(marker));
                    Assert.That(Marshal.ReadInt32(memory, 16), Is.EqualTo(73));
                    if (nested) Assert.That(rootType.GetField("Neighbor")!.GetValue(resultRoot), Is.EqualTo(73f));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("readonly")]
    [TestCase("cctor")]
    [TestCase("missing")]
    public void AnUnavailableExactAddressCannotBecomeAGetterOrCopy(string reason)
    {
        using var fixture = new PrivateFixture(true, reason);
        Assert.That(Assert.Throws<DecompilerException>(fixture.Generate)!.Message, Does.Contain("exact scalar field address"));
        Assert.That(fixture.InnerModel.Methods.Any(method => method.Name!.ToString().Contains("PrivateStorage", StringComparison.Ordinal)), Is.False);
    }

    [Test]
    public void CompositeReceiverUsesItsExactLeadingFieldInsteadOfCastingTheOuterValue()
    {
        using var fixture = new PrivateFixture(true, null, true);
        fixture.Generate();
        Assert.That(fixture.Run.CilMethodBody!.Instructions.Any(i => i.OpCode == CilOpCodes.Unbox_Any || i.OpCode == CilOpCodes.Castclass), Is.False);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = System.Reflection.Assembly.Load(bytes);
            var innerType = loaded.GetType("Tests.Inner")!; var rootType = loaded.GetType("Tests.Root")!;
            foreach (var bits in new[] { 0, int.MinValue, 0x3f800000, 0x7f800000, 0x7fc01234, unchecked((int)0xffc54321) })
            {
                var inner = Activator.CreateInstance(innerType)!; var root = Activator.CreateInstance(rootType)!; var marker = new object();
                var value = BitConverter.Int32BitsToSingle(bits);
                innerType.GetField("First", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(inner, value);
                innerType.GetField("Marker")!.SetValue(inner, marker);
                rootType.GetField("Payload")!.SetValue(root, inner); rootType.GetField("Neighbor")!.SetValue(root, 73f);
                object[] arguments = [root];
                Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, arguments), Is.EqualTo(value.GetHashCode()));
                var after = rootType.GetField("Payload")!.GetValue(arguments[0])!;
                Assert.That(innerType.GetField("Marker")!.GetValue(after), Is.SameAs(marker));
                Assert.That(rootType.GetField("Neighbor")!.GetValue(arguments[0]), Is.EqualTo(73f));
            }
        }
    }

    [TestCase("auto")]
    [TestCase("tail")]
    public void CompositeFieldAddressesPreserveMutationAndReferencesWithoutReadingOuterBytes(string layout)
    {
        using var fixture = new PrivateFixture(true, null, true);
        fixture.ChangeCompositeLayout(layout);
        fixture.Generate();
        Assert.That(fixture.Caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var consumer = fixture.InnerModel.Methods.Single(method => method.Name == "HashLeadingValue");
        var first = fixture.InnerModel.Fields.Single(field => field.Name == "First");
        var hash = (IMethodDescriptor)consumer.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call).Operand!;
        consumer.CilMethodBody = new CilMethodBody();
        var il = consumer.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Call, fixture.Module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!));
        il.Add(CilOpCodes.Ldflda, first); il.Add(CilOpCodes.Ldc_R4, -31.25f); il.Add(CilOpCodes.Stind_R4);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldflda, first); il.Add(CilOpCodes.Call, hash); il.Add(CilOpCodes.Ret);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = System.Reflection.Assembly.Load(bytes);
            var innerType = loaded.GetType("Tests.Inner")!; var rootType = loaded.GetType("Tests.Root")!;
            var marker = new object(); var inner = Activator.CreateInstance(innerType)!; var root = Activator.CreateInstance(rootType)!;
            innerType.GetField("Marker")!.SetValue(inner, marker);
            rootType.GetField("Payload")!.SetValue(root, inner); rootType.GetField("Neighbor")!.SetValue(root, 73f);
            object[] arguments = [root];
            Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, arguments), Is.EqualTo((-31.25f).GetHashCode()));
            var after = rootType.GetField("Payload")!.GetValue(arguments[0])!;
            Assert.That(innerType.GetField("First", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(after), Is.EqualTo(-31.25f));
            Assert.That(innerType.GetField("Marker")!.GetValue(after), Is.SameAs(marker));
            Assert.That(rootType.GetField("Neighbor")!.GetValue(arguments[0]), Is.EqualTo(73f));
        }
    }

    [TestCase("type")]
    [TestCase("scope")]
    [TestCase("order")]
    [TestCase("readonly")]
    [TestCase("offset")]
    public void CompositeFieldAddressesRejectChangedOriginalStorage(string change)
    {
        using var fixture = new PrivateFixture(true, null, true);
        fixture.ChangeCompositeLayout(change);
        Assert.That(Assert.Throws<DecompilerException>(fixture.Generate)!.Message, Does.Contain("exact scalar field address"));
    }

    [Test]
    public void GenericCompositeFieldAddressesKeepTheClosedReceiverAndLiveReferences()
    {
        using var fixture = new PrivateFixture(true, null, true);
        var app = fixture.Caller.AppContext;
        var generic = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.KeyValuePair`2")!;
        var originalModel = generic.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var originalFields = generic.Fields.ToArray();
        try
        {
            var model = new TypeDefinition("Tests", "GenericRoot`2", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.AutoLayout,
                fixture.Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            model.GenericParameters.Add(new GenericParameter("T")); model.GenericParameters.Add(new GenericParameter("U"));
            fixture.Module.TopLevelTypes.Add(model); generic.PutExtraData("AsmResolverType", model); generic.Fields.Clear();
            var prefix = ((MethodAnalysisContext)fixture.Caller.ControlFlowGraph!.Instructions.Single(instruction => instruction.OpCode == OpCode.Call).Operands[0]).DeclaringType!;
            Add("Payload", prefix, 0); Add("Neighbor", generic.GenericParameters[0], 16); Add("Marker", generic.GenericParameters[1], 24);
            var closed = generic.MakeGenericInstanceType([app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemObjectType]);
            var reference = new ByRefTypeAnalysisContext(closed);
            var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Generic", app.SystemTypes.SystemInt32Type,
                MethodAttributes.Public | MethodAttributes.Static, [reference]);
            var input = new LocalVariable("receiver", new Register(null, "rcx"), reference) { ParameterIndex = 0 };
            var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
            var target = (MethodAnalysisContext)fixture.Caller.ControlFlowGraph.Instructions.Single(instruction => instruction.OpCode == OpCode.Call).Operands[0];
            caller.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, target, result, input), new Instruction(1, OpCode.Return, result)]);
            var run = new MethodDefinition("Generic", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(fixture.Module.CorLibTypeFactory.Int32, [reference.ToTypeSignature()])); fixture.Calls.Methods.Add(run);
            IlGenerator.GenerateIl(caller, run);
            Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var consumer = fixture.InnerModel.Methods.Single(method => method.Name == "HashLeadingValue");
            consumer.CilMethodBody!.Instructions.Insert(0, new CilInstruction(CilOpCodes.Call,
                fixture.Module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!)));
            var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
            foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(bytes); var innerType = loaded.GetType("Tests.Inner")!;
                var rootType = loaded.GetType("Tests.GenericRoot`2")!.MakeGenericType(typeof(int), typeof(object));
                var marker = new object(); var inner = Activator.CreateInstance(innerType)!; var root = Activator.CreateInstance(rootType)!;
                var first = innerType.GetField("First", BindingFlags.Instance | BindingFlags.NonPublic)!;
                first.SetValue(inner, -17.5f); innerType.GetField("Marker")!.SetValue(inner, marker);
                rootType.GetField("Payload")!.SetValue(root, inner); rootType.GetField("Neighbor")!.SetValue(root, 73); rootType.GetField("Marker")!.SetValue(root, marker);
                object[] arguments = [root];
                Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Generic")!.Invoke(null, arguments), Is.EqualTo((-17.5f).GetHashCode()));
                Assert.That(rootType.GetField("Marker")!.GetValue(arguments[0]), Is.SameAs(marker));
                Assert.That(rootType.GetField("Neighbor")!.GetValue(arguments[0]), Is.EqualTo(73));
                Assert.That(innerType.GetField("Marker")!.GetValue(rootType.GetField("Payload")!.GetValue(arguments[0])), Is.SameAs(marker));
            }
            void Add(string name, TypeAnalysisContext type, int offset)
            {
                var field = new InjectedFieldAnalysisContext(name, type, FieldAttributes.Public, generic, offset); generic.Fields.Add(field);
                var emitted = new FieldDefinition(name, A.FieldAttributes.Public, type.ToTypeSignature()); model.Fields.Add(emitted);
                field.PutExtraData("AsmResolverField", emitted);
            }
        }
        finally
        {
            generic.Fields.Clear(); generic.Fields.AddRange(originalFields); generic.PutExtraData("AsmResolverType", originalModel);
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExplicitLeadingByteUsesTheProvenOriginalOffset(bool badOffset)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Color32")!;
        var oldModel = value.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var fields = value.Fields.Where(field => !field.IsStatic).ToArray();
        var oldFields = fields.Select(field => field.GetExtraData<FieldDefinition>("AsmResolverField")!).ToArray();
        try
        {
            var assembly = NewAssembly(); var module = assembly.ManifestModule!;
            var model = new TypeDefinition("Tests", "Color", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.ExplicitLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            var packing = value.Definition is { PackingSizeIsDefault: false } definition ? definition.PackingSize : 0;
            model.ClassLayout = new ClassLayout((ushort)packing, 0); module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
            foreach (var field in fields)
            {
                var emitted = new FieldDefinition(field.Name, (A.FieldAttributes)field.Attributes, field.FieldType.ToTypeSignature())
                    { FieldOffset = badOffset && field.Name == "r" ? 1 : field.Offset };
                model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
            }
            var reference = new ByRefTypeAnalysisContext(value);
            var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
                MethodAttributes.Public | MethodAttributes.Static, [reference]);
            var input = new LocalVariable("receiver", new Register(null, "rcx"), reference) { ParameterIndex = 0 };
            var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
            var target = app.SystemTypes.SystemByteType.Methods.Single(method => method.Name == "GetHashCode" && !method.IsStatic && method.Parameters.Count == 0);
            caller.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, target, result, input), new Instruction(1, OpCode.Return, result)]);
            var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
            var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [reference.ToTypeSignature()])); calls.Methods.Add(run);
            if (badOffset)
            {
                Assert.That(Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(caller, run))!.Message, Does.Contain("exact scalar field address"));
                return;
            }
            IlGenerator.GenerateIl(caller, run);
            Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
            using var native = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("0fb601c3"));
            var read = Marshal.GetDelegateForFunctionPointer<NativeWrite>(native.Address);
            var memory = Marshal.AllocHGlobal(4);
            try
            {
                foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var loaded = System.Reflection.Assembly.Load(bytes); var color = loaded.GetType("Tests.Color")!;
                    foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
                    {
                        var instance = Activator.CreateInstance(color)!;
                        color.GetField("rgba", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(instance, bits);
                        object[] arguments = [instance]; Marshal.WriteInt32(memory, bits);
                        Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, arguments), Is.EqualTo(read(memory)));
                        Assert.That(color.GetField("rgba", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(arguments[0]), Is.EqualTo(bits));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(memory); }
        }
        finally
        {
            value.PutExtraData("AsmResolverType", oldModel);
            for (var index = 0; index < fields.Length; index++) fields[index].PutExtraData("AsmResolverField", oldFields[index]);
        }
    }

    private sealed class PrivateFixture : IDisposable
    {
        public AssemblyDefinition Assembly { get; } = NewAssembly();
        public ModuleDefinition Module => Assembly.ManifestModule!;
        public TypeDefinition InnerModel { get; }
        public TypeDefinition Calls { get; }
        public MethodDefinition Run { get; }
        public MethodAnalysisContext Caller { get; }
        private readonly TypeAnalysisContext inner;
        private readonly TypeAnalysisContext outer;
        private readonly FieldAnalysisContext[] originalInnerFields;
        private readonly FieldAnalysisContext[] originalOuterFields;
        private readonly TypeDefinition originalInnerModel;
        private readonly TypeDefinition originalOuterModel;
        private readonly TypeAttributes? originalInnerAttributes;
        private readonly TypeAttributes? originalOuterAttributes;
        private readonly MethodAnalysisContext? initializer;

        public PrivateFixture(bool nested, string? rejected, bool compositeReceiver = false)
        {
            var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            inner = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Plane")!;
            outer = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Bounds")!;
            originalInnerFields = inner.Fields.ToArray(); originalOuterFields = outer.Fields.ToArray();
            originalInnerModel = inner.GetExtraData<TypeDefinition>("AsmResolverType")!;
            originalOuterModel = outer.GetExtraData<TypeDefinition>("AsmResolverType")!;
            originalInnerAttributes = inner.OverrideAttributes; originalOuterAttributes = outer.OverrideAttributes;
            InnerModel = Model(inner, "Inner"); inner.Fields.Clear(); outer.Fields.Clear();
            Add(inner, InnerModel, rejected == "missing" ? "<First>k__BackingField" : "First", app.SystemTypes.SystemSingleType,
                FieldAttributes.Private | (rejected == "readonly" ? FieldAttributes.InitOnly : 0), 0);
            Add(inner, InnerModel, "Marker", app.SystemTypes.SystemObjectType, FieldAttributes.Public, 8);
            var root = inner; var rootModel = InnerModel;
            if (nested)
            {
                root = outer; rootModel = Model(outer, "Root");
                Add(outer, rootModel, "Payload", inner, FieldAttributes.Public, 0);
                Add(outer, rootModel, "Neighbor", app.SystemTypes.SystemSingleType, FieldAttributes.Public, 16);
                Add(outer, rootModel, "Padding", app.SystemTypes.SystemInt32Type, FieldAttributes.Public, 20);
            }
            if (rejected == "cctor")
            {
                initializer = new InjectedMethodAnalysisContext(inner, ".cctor", app.SystemTypes.SystemVoidType,
                    MethodAttributes.Private | MethodAttributes.Static, []); inner.Methods.Add(initializer);
            }
            var reference = new ByRefTypeAnalysisContext(root);
            Caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
                MethodAttributes.Public | MethodAttributes.Static, [reference]);
            var input = new LocalVariable("receiver", new Register(null, "rcx"), reference) { ParameterIndex = 0 };
            var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
            var target = app.SystemTypes.SystemSingleType.Methods.Single(method => method.Name == "GetHashCode" && !method.IsStatic && method.Parameters.Count == 0);
            if (compositeReceiver)
            {
                target = new InjectedMethodAnalysisContext(inner, "HashLeadingValue", app.SystemTypes.SystemInt32Type, MethodAttributes.Public, []);
                var hash = new MethodDefinition("HashLeadingValue", A.MethodAttributes.Public,
                    MethodSignature.CreateInstance(Module.CorLibTypeFactory.Int32)); InnerModel.Methods.Add(hash);
                hash.CilMethodBody = new CilMethodBody();
                hash.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                hash.CilMethodBody.Instructions.Add(CilOpCodes.Ldflda, InnerModel.Fields.Single(field => field.Name == "First"));
                hash.CilMethodBody.Instructions.Add(CilOpCodes.Call, app.SystemTypes.SystemSingleType.Methods.Single(method => method.Name == "GetHashCode" && !method.IsStatic && method.Parameters.Count == 0).ToMethodDescriptor());
                hash.CilMethodBody.Instructions.Add(CilOpCodes.Ret); target.PutExtraData("AsmResolverMethod", hash);
            }
            Caller.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, target, result, input), new Instruction(1, OpCode.Return, result)]);
            Calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type); Module.TopLevelTypes.Add(Calls);
            Run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(Module.CorLibTypeFactory.Int32, [reference.ToTypeSignature()])); Calls.Methods.Add(Run);
            var holder = new TypeDefinition("Tests", "Holder", A.TypeAttributes.Public, Module.CorLibTypeFactory.Object.Type); Module.TopLevelTypes.Add(holder);
            var storage = new FieldDefinition("Storage", A.FieldAttributes.Public, rootModel.ToTypeSignature()); holder.Fields.Add(storage);
            var heap = new MethodDefinition("Heap", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(Module.CorLibTypeFactory.Int32, [holder.ToTypeSignature()])); Calls.Methods.Add(heap);
            heap.CilMethodBody = new CilMethodBody();
            heap.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); heap.CilMethodBody.Instructions.Add(CilOpCodes.Ldflda, storage);
            heap.CilMethodBody.Instructions.Add(CilOpCodes.Call, Run); heap.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }

        private TypeDefinition Model(TypeAnalysisContext context, string name)
        {
            var model = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            Module.TopLevelTypes.Add(model); context.PutExtraData("AsmResolverType", model); return model;
        }

        private static void Add(TypeAnalysisContext owner, TypeDefinition model, string name, TypeAnalysisContext type, FieldAttributes flags, int offset)
        {
            var field = new InjectedFieldAnalysisContext(name, type, flags, owner, offset); owner.Fields.Add(field);
            var emitted = new FieldDefinition(name, (A.FieldAttributes)flags, type.ToTypeSignature()); model.Fields.Add(emitted);
            field.PutExtraData("AsmResolverField", emitted);
        }

        public void Generate() => IlGenerator.GenerateIl(Caller, Run);

        public void ChangeCompositeLayout(string change)
        {
            var model = outer.GetExtraData<TypeDefinition>("AsmResolverType")!;
            var payload = model.Fields.Single(field => field.Name == "Payload");
            switch (change)
            {
                case "auto":
                    inner.OverrideAttributes = (inner.Attributes & ~TypeAttributes.LayoutMask) | TypeAttributes.AutoLayout;
                    outer.OverrideAttributes = (outer.Attributes & ~TypeAttributes.LayoutMask) | TypeAttributes.AutoLayout;
                    InnerModel.Attributes = (InnerModel.Attributes & ~A.TypeAttributes.LayoutMask) | A.TypeAttributes.AutoLayout;
                    model.Attributes = (model.Attributes & ~A.TypeAttributes.LayoutMask) | A.TypeAttributes.AutoLayout;
                    break;
                case "tail": outer.Fields.Single(field => field.Name == "Padding").OverrideOffset = 24; break;
                case "type": payload.Signature = new FieldSignature(Module.CorLibTypeFactory.Int64); break;
                case "scope":
                    var foreign = NewAssembly();
                    var sameName = new TypeDefinition("Tests", "Inner", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout,
                        foreign.ManifestModule!.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
                    foreign.ManifestModule.TopLevelTypes.Add(sameName);
                    payload.Signature = new FieldSignature(sameName.ToTypeSignature(true));
                    break;
                case "order": model.Fields.Remove(payload); model.Fields.Add(payload); break;
                case "readonly": payload.IsInitOnly = true; break;
                case "offset": outer.Fields.Single(field => field.Name == "Payload").OverrideOffset = 4; break;
            }
        }

        public void Dispose()
        {
            inner.Fields.Clear(); inner.Fields.AddRange(originalInnerFields); inner.PutExtraData("AsmResolverType", originalInnerModel);
            outer.Fields.Clear(); outer.Fields.AddRange(originalOuterFields); outer.PutExtraData("AsmResolverType", originalOuterModel);
            inner.OverrideAttributes = originalInnerAttributes; outer.OverrideAttributes = originalOuterAttributes;
            if (initializer != null) inner.Methods.Remove(initializer);
        }
    }

    private static AssemblyDefinition NewAssembly()
    {
        var name = "LeadingAddress" + Guid.NewGuid().ToString("N");
        var assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
        assembly.Modules.Add(new ModuleDefinition(name + ".dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))));
        return assembly;
    }

    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeWrite(IntPtr address);
}
