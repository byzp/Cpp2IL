using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeScalarRegisterValueTests
{
    [TestCase("byte")] [TestCase("bool")] [TestCase("word")] [TestCase("color")] [TestCase("pair")]
    public void ScalarParametersSupplyTheirActualRegisterBits(string kind) => Compare(kind, "read");

    [TestCase("byte")] [TestCase("bool")] [TestCase("word")] [TestCase("color")] [TestCase("pair")]
    public void ScalarReturnsConsumeOnlyTheirNativePayload(string kind) => Compare(kind, "copy");

    [TestCase("byte")] [TestCase("bool")] [TestCase("word")] [TestCase("color")] [TestCase("pair")]
    public void IntegerResultsBecomeScalarValuesWithoutNumericConversions(string kind) => Compare(kind, "not");

    [Test]
    public void AScalarPrefixDoesNotConsumeOtherParameterBits() => Compare("pair", "prefix");

    [TestCase("nested", "copy")] [TestCase("nested", "read")]
    [TestCase("nested-generic", "copy")] [TestCase("nested-generic", "not")]
    [TestCase("nested-alignment", "copy")]
    public void NestedScalarFieldsPreserveTheirPhysicalBits(string kind, string operation) => Compare(kind, operation);

    [TestCase("long", "488d0411c3")]
    [TestCase("long", "4829d14889c8c3")]
    [TestCase("nested", "488d0411c3")]
    [TestCase("nested", "4829d14889c8c3")]
    [TestCase("nested-generic", "488d0411c3")]
    public void ScalarArithmeticMatchesNativeInstructionsAndRecompiledSource(string kind, string program)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixture = BuildModel(app, kind);
        Compile(app, fixture.Assembly, fixture.Module, fixture.Value, fixture.Value, program, binaryValues: true);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var method = R.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
            var type = method.GetParameters()[0].ParameterType;
            var create = (Func<ulong, object>)typeof(NativeScalarRegisterValueTests).GetMethod(nameof(CreateBits), BindingFlags.Static | BindingFlags.NonPublic)!
                .MakeGenericMethod(type).CreateDelegate(typeof(Func<ulong, object>));
            var read = (Func<object, ulong>)typeof(NativeScalarRegisterValueTests).GetMethod(nameof(ReadBits), BindingFlags.Static | BindingFlags.NonPublic)!
                .MakeGenericMethod(type).CreateDelegate(typeof(Func<object, ulong>));
            foreach (var left in Values(8))
            foreach (var right in new ulong[] { 0, 1, ulong.MaxValue, 0x8000000000000000, 0x7fffffffffffffff, 0x7fc123453f800000 })
            {
                var first = create(left); var second = create(right);
                Assert.That(read(method.Invoke(null, [first, second])!), Is.EqualTo(native((byte*)left, right, 0)), $"{kind} {left:X16} {right:X16}");
                Assert.That(read(first), Is.EqualTo(left));
                Assert.That(read(second), Is.EqualTo(right));
            }
        }
    }

    [TestCase("byte", "4438c2", "4138d0")]
    [TestCase("bool", "4438c2", "4138d0")]
    [TestCase("word", "664439c2", "664139d0")]
    [TestCase("color", "4439c2", "4139d0")]
    [TestCase("long", "4c39c2", "4939d0")]
    [TestCase("nested-generic", "4c39c2", "4939d0")]
    public void IntegerFlagsReadScalarPayloadsWithoutNumericConversions(string kind, string forward, string reverse)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixture = BuildModel(app, kind);
        var size = NativeScalarValueLayout.RequireCopy(fixture.Value, 1);
        foreach (var comparison in new[] { forward, reverse })
        foreach (var test in new[] { false, true })
        foreach (var condition in new[] { "94", "92", "98", "90", "9a", "9c" })
        {
            var operation = test ? comparison.Replace("38", "84").Replace("39", "85") : comparison;
            var program = operation + "0f" + condition + "c00fb6c0c3";
            foreach (var owner in fixture.Module.TopLevelTypes.Where(type => type.Name == "Calls").ToArray())
                fixture.Module.TopLevelTypes.Remove(owner);
            Compile(app, fixture.Assembly, fixture.Module, fixture.Value, app.SystemTypes.SystemInt64Type, program);
            var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
            var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var method = R.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
                var type = method.GetParameters()[1].ParameterType;
                var create = (Func<ulong, object>)typeof(NativeScalarRegisterValueTests).GetMethod(nameof(CreateBits), BindingFlags.Static | BindingFlags.NonPublic)!
                    .MakeGenericMethod(type).CreateDelegate(typeof(Func<ulong, object>));
                var read = (Func<object, ulong>)typeof(NativeScalarRegisterValueTests).GetMethod(nameof(ReadBits), BindingFlags.Static | BindingFlags.NonPublic)!
                    .MakeGenericMethod(type).CreateDelegate(typeof(Func<object, ulong>));
                Assert.That(typeof(Unsafe).GetMethod(nameof(Unsafe.SizeOf))!.MakeGenericMethod(type).Invoke(null, null), Is.EqualTo(size));
                var mask = size == 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;
                var samples = FlagValues(size).ToArray();
                var right = samples.Take(16).Concat(samples.TakeLast(8)).Distinct().ToArray();
                foreach (var bits in samples)
                foreach (var other in right)
                {
                    var argument = create(bits);
                    var expected = native(null, bits, other);
                    var actual = unchecked((ulong)(long)method.Invoke(null, [R.Pointer.Box(null, typeof(byte*)), argument, other])!);
                    Assert.That(actual, Is.EqualTo(expected), $"{kind} {program} {bits:X16} {other:X16}");
                    Assert.That(read(argument), Is.EqualTo(bits & mask));
                }
            }
        }
    }

    [TestCase("reference")]
    [TestCase("padding")]
    [TestCase("byte")]
    public void IntegerFlagsCannotReadReferencesPaddingOrUndefinedHighRegisterBits(string kind)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixture = BuildModel(app, kind);
        Assert.That(() => Compile(app, fixture.Assembly, fixture.Module, fixture.Value, app.SystemTypes.SystemInt64Type,
            "4c39c20f94c00fb6c0c3"), Throws.TypeOf<DecompilerException>());
    }

    private static IEnumerable<ulong> FlagValues(int size)
    {
        if (size == 1) return Enumerable.Range(0, 256).Select(value => (ulong)value);
        var mask = size == 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;
        var values = new List<ulong> { 0, 1, 2, mask, mask - 1, mask >> 1, (mask >> 1) + 1,
            0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff };
        for (var bit = 0; bit < size * 8; bit++) { values.Add(1UL << bit); values.Add(~(1UL << bit)); }
        var random = new Random(3817);
        for (var sample = 0; sample < 128; sample++) values.Add(unchecked((ulong)random.NextInt64()));
        return values.Select(value => value & mask).Distinct();
    }

    [Test]
    public void LargerValueParametersReadTheirAddressedFieldsBeforeArithmetic()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixture = BuildModel(app, "large");
        const string program = "488b024c01c0c3";
        Compile(app, fixture.Assembly, fixture.Module, fixture.Value, app.SystemTypes.SystemInt64Type, program);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        var storage = Marshal.AllocHGlobal(16);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var method = R.Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Run")!;
                var type = method.GetParameters()[1].ParameterType;
                Assert.That(Marshal.SizeOf(type), Is.EqualTo(16));
                foreach (var bits in Values(8))
                foreach (var added in new ulong[] { 0, 1, ulong.MaxValue, 0x8000000000000000 })
                {
                    var argument = Activator.CreateInstance(type)!;
                    type.GetField("Bits")!.SetValue(argument, unchecked((long)bits));
                    type.GetField("Other")!.SetValue(argument, unchecked((long)0x123456789abcdef0));
                    Marshal.WriteInt64(storage, unchecked((long)bits)); Marshal.WriteInt64(storage, 8, unchecked((long)0x123456789abcdef0));
                    var actual = unchecked((ulong)(long)method.Invoke(null, [R.Pointer.Box(null, typeof(byte*)), argument, added])!);
                    Assert.That(actual, Is.EqualTo(native(null, (ulong)storage, added)));
                    Assert.That(type.GetField("Other")!.GetValue(argument), Is.EqualTo(unchecked((long)0x123456789abcdef0)));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("System.IntPtr")]
    [TestCase("System.UIntPtr")]
    public void NativePointerSignaturesKeepTheirIntegerRepresentation(string name)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["mscorlib"].GetTypeByFullName(name)!;
        const string program = "4889d0c3";
        var types = X86PointerMemoryTests.Compile(app, [("Run", program)], value);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var type in types)
        foreach (var bits in Values(8))
        {
            var zero = name == "System.IntPtr" ? (object)IntPtr.Zero : UIntPtr.Zero;
            var result = type.GetMethod("Run")!.Invoke(null, [R.Pointer.Box(null, typeof(byte*)), unchecked((long)bits), zero])!;
            var actual = result is IntPtr signed ? unchecked((ulong)signed.ToInt64()) : ((UIntPtr)result).ToUInt64();
            Assert.That(actual, Is.EqualTo(native(null, bits, 0)));
        }
    }

    private static void Compare(string kind, string operation)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixture = BuildModel(app, kind);
        var scalar = fixture.Value;
        var size = NativeScalarValueLayout.RequireCopy(scalar, 1);
        var payload = size == 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;
        var program = operation switch
        {
            "prefix" => "0fb7c2c3",
            "read" => size switch { 1 => "0fb6c2c3", 2 => "0fb7c2c3", 4 => "89d083c800c3", _ => "4889d04883c800c3" },
            "copy" => size switch { 1 => "88d0c3", 2 => "6689d0c3", 4 => "89d0c3", _ => "4889d0c3" },
            _ => size switch { 1 => "f6d288d0c3", 2 => "66f7d26689d0c3", 4 => "89d0f7d0c3", _ => "4889d048f7d0c3" },
        };
        var result = operation is "read" or "prefix" ? app.SystemTypes.SystemInt64Type : scalar;
        var run = Compile(app, fixture.Assembly, fixture.Module, scalar, result, program);
        var first = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var second = NativeScalarStackStorageTests.Recompile(first);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(program));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var image in new[] { first, second })
        {
            var method = R.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            var type = method.GetParameters()[1].ParameterType;
            var input = (Func<ulong, object>)typeof(NativeScalarRegisterValueTests).GetMethod(nameof(CreateBits), BindingFlags.Static | BindingFlags.NonPublic)!
                .MakeGenericMethod(type).CreateDelegate(typeof(Func<ulong, object>));
            var bits = (Func<object, ulong>)typeof(NativeScalarRegisterValueTests).GetMethod(nameof(ReadBits), BindingFlags.Static | BindingFlags.NonPublic)!
                .MakeGenericMethod(type).CreateDelegate(typeof(Func<object, ulong>));
            foreach (var value in Values(size))
            {
                var argument = input(value);
                Assert.That(bits(argument), Is.EqualTo(value & payload));
                var expected = native(null, value, 0);
                if (operation is "copy" or "not") expected &= payload;
                var actual = method.Invoke(null, [R.Pointer.Box(null, typeof(byte*)), argument, 0UL])!;
                Assert.That(operation is "copy" or "not" ? bits(actual) : unchecked((ulong)(long)actual), Is.EqualTo(expected),
                    $"{kind} {operation} {value:X16}");
            }
        }
    }

    [TestCase("reference")]
    [TestCase("padding")]
    [TestCase("layout")]
    [TestCase("size")]
    [TestCase("unknown high bits")]
    public void UnprovenScalarBitsAreRejected(string mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixture = BuildModel(app, mismatch is "reference" or "padding" ? mismatch : "color");
        if (mismatch == "layout") fixture.Model.Attributes = (fixture.Model.Attributes & ~A.TypeAttributes.LayoutMask) | A.TypeAttributes.SequentialLayout;
        if (mismatch == "size") fixture.Model.ClassLayout = new ClassLayout(fixture.Model.ClassLayout?.PackingSize ?? 0, 8);
        var program = mismatch is "reference" or "padding" ? "31c0c3" : mismatch == "unknown high bits" ? "4889d04883c800c3" : "89d083c800c3";
        var result = mismatch is "reference" or "padding" ? fixture.Value : app.SystemTypes.SystemInt64Type;
        Assert.That(() => Compile(app, fixture.Assembly, fixture.Module, fixture.Value, result, program), Throws.TypeOf<DecompilerException>());
    }

    [TestCase("nested-padding")]
    [TestCase("nested-reference")]
    [TestCase("nested-offset")]
    [TestCase("nested-packing")]
    [TestCase("nested-layout")]
    [TestCase("nested-size")]
    [TestCase("nested-type")]
    [TestCase("nested-cycle")]
    public void UnprovenNestedLayoutsCannotSupplyRegisterBits(string kind)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixture = BuildModel(app, kind);
        var field = fixture.Value.Fields.Single();
        var inner = field.FieldType;
        var model = inner.GetExtraData<TypeDefinition>("AsmResolverType")!;
        if (kind == "nested-offset") inner.Fields[0].Offset = 1;
        if (kind == "nested-packing") model.ClassLayout = new ClassLayout(1, 0);
        if (kind == "nested-layout") model.Attributes = (model.Attributes & ~A.TypeAttributes.LayoutMask) | A.TypeAttributes.AutoLayout;
        if (kind == "nested-size") model.ClassLayout = new ClassLayout(0, 4);
        if (kind == "nested-type") model.Fields[0].Signature!.FieldType = fixture.Module.CorLibTypeFactory.Int64;
        if (kind == "nested-cycle") inner.Fields[0].FieldType = fixture.Value;
        Assert.That(() => Compile(app, fixture.Assembly, fixture.Module, fixture.Value, app.SystemTypes.SystemInt64Type, "4889d04883c800c3"),
            Throws.TypeOf<DecompilerException>());
    }

    internal static (AssemblyDefinition Assembly, ModuleDefinition Module, TypeAnalysisContext Value, TypeDefinition Model) BuildModel(ApplicationAnalysisContext app, string kind)
    {
        if (kind.StartsWith("nested", StringComparison.Ordinal))
        {
            var inner = BuildModel(app, kind switch
            {
                "nested-generic" => "pair", "nested-padding" => "padding", "nested-reference" => "reference",
                "nested-alignment" => "bytes", _ => "singlepair",
            });
            var outer = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Outer",
                app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType"), R.TypeAttributes.Public | R.TypeAttributes.Sealed | R.TypeAttributes.SequentialLayout);
            if (kind == "nested-alignment") outer.Fields.Add(new InjectedFieldAnalysisContext("First", app.SystemTypes.SystemByteType, R.FieldAttributes.Public, outer, 0));
            outer.Fields.Add(new InjectedFieldAnalysisContext("Inner", inner.Value, R.FieldAttributes.Public, outer, kind == "nested-alignment" ? 1 : 0));
            if (kind == "nested-alignment") outer.Fields.Add(new InjectedFieldAnalysisContext("Last", app.SystemTypes.SystemByteType, R.FieldAttributes.Public, outer, 3));
            var outerModel = new TypeDefinition("Tests", "Outer", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout, inner.Model.BaseType);
            inner.Module.TopLevelTypes.Add(outerModel); outer.PutExtraData("AsmResolverType", outerModel);
            foreach (var field in outer.Fields)
            {
                var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
                outerModel.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
            }
            return (inner.Assembly, inner.Module, outer, outerModel);
        }
        var assembly = new AssemblyDefinition("ScalarRegisters" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ScalarRegisters.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        TypeAnalysisContext value;
        TypeAnalysisContext definition;
        if (kind == "color") value = definition = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Color32")!;
        else if (kind == "pair")
        {
            definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.KeyValuePair`2")!;
            value = new GenericInstanceTypeAnalysisContext(definition, [app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemSingleType]);
        }
        else
        {
            var injected = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Value", app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType"),
                R.TypeAttributes.Public | R.TypeAttributes.Sealed | R.TypeAttributes.SequentialLayout);
            var fieldType = kind switch { "bool" => app.SystemTypes.SystemBooleanType, "word" => app.AssembliesByName["mscorlib"].GetTypeByFullName("System.UInt16")!,
                "reference" => app.SystemTypes.SystemObjectType, "long" or "large" => app.SystemTypes.SystemInt64Type,
                "singlepair" => app.SystemTypes.SystemSingleType, _ => app.SystemTypes.SystemByteType };
            injected.Fields.Add(new InjectedFieldAnalysisContext("Bits", fieldType, R.FieldAttributes.Public, injected, 0));
            if (kind == "padding") injected.Fields.Add(new InjectedFieldAnalysisContext("Other", app.SystemTypes.SystemInt32Type, R.FieldAttributes.Public, injected, 4));
            if (kind is "singlepair" or "bytes") injected.Fields.Add(new InjectedFieldAnalysisContext("Other", fieldType, R.FieldAttributes.Public, injected, kind == "bytes" ? 1 : 4));
            if (kind == "large") injected.Fields.Add(new InjectedFieldAnalysisContext("Other", fieldType, R.FieldAttributes.Public, injected, 8));
            value = definition = injected;
        }
        var explicitLayout = (definition.Attributes & R.TypeAttributes.LayoutMask) == R.TypeAttributes.ExplicitLayout;
        var model = new TypeDefinition("Tests", kind == "pair" ? "Value`2" : "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | (explicitLayout ? A.TypeAttributes.ExplicitLayout : A.TypeAttributes.SequentialLayout),
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(model); definition.PutExtraData("AsmResolverType", model);
        if (kind == "pair") { model.GenericParameters.Add(new GenericParameter("TKey")); model.GenericParameters.Add(new GenericParameter("TValue")); }
        if (definition.Definition is { PackingSizeIsDefault: false } original) model.ClassLayout = new ClassLayout((ushort)original.PackingSize, 0);
        foreach (var field in definition.Fields.Where(f => !f.IsStatic))
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            if (explicitLayout) emitted.FieldOffset = field.Offset;
            model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        return (assembly, module, value, model);
    }

    internal static MethodDefinition Compile(ApplicationAnalysisContext app, AssemblyDefinition assembly, ModuleDefinition module, TypeAnalysisContext value, TypeAnalysisContext result, string program, bool binaryValues = false)
    {
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType);
        TypeAnalysisContext[] parameters = binaryValues ? [value, value] : [pointer, value, app.SystemTypes.SystemUInt64Type];
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", result, R.MethodAttributes.Public | R.MethodAttributes.Static, parameters);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(Convert.FromHexString(program)));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)program.Length / 2) native.Add(decoder.Decode());
        var set = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(set.ConvertMethodInstructions(context, native));
        context.ParameterOperands = set.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); Simplifier.Simplify(context); DeadCodeEliminator.Run(context);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(result.ToTypeSignature(), parameters.Select(type => type.ToTypeSignature())));
        owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return method;
    }

    private static IEnumerable<ulong> Values(int size)
    {
        if (size <= 2) return Enumerable.Range(0, size == 1 ? 256 : 65536).Select(value => (ulong)value);
        var values = new List<ulong> { 0, 1, 2, ulong.MaxValue, 0x80000000, 0x7fffffff, 0xffffffff, 0x8000000000000000, 0x7fffffffffffffff,
            0x7f8123453f800000, 0xff812345bf800000, 0x7fc1234501020304, 0xffc1234501020304, 0x123456789abcdef };
        for (var bit = 0; bit < size * 8; bit++) { values.Add(1UL << bit); values.Add(~(1UL << bit)); }
        var random = new Random(1741); for (var sample = 0; sample < 2048; sample++) values.Add(unchecked((ulong)random.NextInt64()));
        return values;
    }

    private static object CreateBits<T>(ulong bits) where T : struct
    {
        var value = default(T);
        for (var index = 0; index < Unsafe.SizeOf<T>(); index++) Unsafe.Add(ref Unsafe.As<T, byte>(ref value), index) = (byte)(bits >> (index * 8));
        return value;
    }
    private static ulong ReadBits<T>(object box) where T : struct
    {
        ref var value = ref Unsafe.Unbox<T>(box); ulong bits = 0;
        for (var index = 0; index < Unsafe.SizeOf<T>(); index++) bits |= (ulong)Unsafe.Add(ref Unsafe.As<T, byte>(ref value), index) << (index * 8);
        return bits;
    }
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 Linux or Windows.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeCall(byte* ignored, ulong bits, ulong unused);
}
