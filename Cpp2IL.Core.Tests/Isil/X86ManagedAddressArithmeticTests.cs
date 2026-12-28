using System;
using System.IO;
using System.Linq;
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
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86ManagedAddressArithmeticTests
{
    [Test]
    public void InteriorReferenceStaysTrackedAcrossCompactingCollectionAndSourceRecompilation()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var owner = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Addresses",
            app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var collect = owner.InjectMethodContext("Collect", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static);
        var context = owner.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
            reference, app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt32Type);
        var address = new LocalVariable("address", new Register(null, "address"), reference) { ParameterIndex = 0 };
        var offset = new LocalVariable("offset", new Register(null, "offset"), app.SystemTypes.SystemInt64Type) { ParameterIndex = 1 };
        var value = new LocalVariable("value", new Register(null, "value"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 2 };
        var interior = new LocalVariable("interior", new Register(null, "interior"));
        var observed = new LocalVariable("observed", new Register(null, "observed"));
        context.Locals = [address, offset, value, interior, observed]; context.ParameterLocals = [address, offset, value];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Add, interior, address, offset),
            new Instruction(1, OpCode.CallVoid, collect),
            new Instruction(2, OpCode.Move, new MemoryOperand(interior, null, 0) { WidthBits = 32 }, value),
            new Instruction(3, OpCode.Move, observed, new MemoryOperand(interior, null, 0) { WidthBits = 32 }),
            new Instruction(4, OpCode.Return, observed),
        ]);
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(interior.Type, Is.TypeOf<ByRefTypeAnalysisContext>());

        var assembly = new AssemblyDefinition("TrackedAddresses" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Tracked.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Addresses", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var helper = new MethodDefinition("Collect", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); type.Methods.Add(helper);
        collect.PutExtraData("AsmResolverMethod", helper);
        helper.CilMethodBody = new CilMethodBody();
        var gc = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "GC");
        var mode = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "GCCollectionMode").ToTypeSignature(true);
        var collectMethod = gc.CreateMemberReference("Collect", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
            [module.CorLibTypeFactory.Int32, mode, module.CorLibTypeFactory.Boolean, module.CorLibTypeFactory.Boolean]));
        var il = helper.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldc_I4_2); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Ldc_I4_1);
        il.Add(CilOpCodes.Call, collectMethod); il.Add(CilOpCodes.Ret);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32.MakeByReferenceType(),
                module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int32])); type.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var image = new MemoryStream(); assembly.WriteManifest(image);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Tracked.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("Tracked.dll", new MemoryStream(image.ToArray()));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredNativeIntegerOffsets());
        var source = decompiler.DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("TrackedSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var rebuilt = new MemoryStream(); var emit = compilation.Emit(rebuilt);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        foreach (var bytes in new[] { image.ToArray(), rebuilt.ToArray() })
        {
            var loaded = System.Reflection.Assembly.Load(bytes).GetType("Tests.Addresses")!;
            var recovered = (CollectingAccess)loaded.GetMethod("Run")!.CreateDelegate(typeof(CollectingAccess));
            foreach (var index in new[] { 1, 3, 5 })
            foreach (var bits in new[] { 0, -1, int.MinValue, int.MaxValue })
            {
                int[] values = [17, 18, 19, 20, 21, 22, 23];
                var expected = (int[])values.Clone(); expected[index] = bits;
                Assert.That(recovered(ref values[3], (index - 3) * 4, bits), Is.EqualTo(bits));
                Assert.That(values, Is.EqualTo(expected), "the interior reference must still identify the relocated array element");
            }
        }
    }

    [Test]
    public void ManagedByteOffsetsAndDistanceThenAdditionPreserveNativeReadsAndWrites()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native differential tests require x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var fixtures = new[]
        {
            ("Add", "48 8d 04 11 44 89 00 8b 00 c3"),
            ("Subtract", "48 8b c1 48 2b c2 44 89 00 8b 00 c3"),
            ("SwappedSib", "44 89 04 0a 8b 04 0a c3"),
            // Form an interior reference, subtract its origin, then add that
            // byte distance back in the opposite operand order.
            ("Distance", "48 8d 41 04 48 2b c1 48 03 c1 44 89 00 8b 00 c3"),
        };
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type,
            new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        foreach (var (name, code) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(code.Replace(" ", "")));
            var native = Marshal.GetDelegateForFunctionPointer<NativeAccess>(cpu.Address);
            foreach (var type in types)
            foreach (var offset in new[] { -8L, -4L, 0L, 4L, 8L })
            foreach (var value in new[] { 0L, -1L, (long)int.MinValue, 0x123456789abcdefL })
            {
                int[] original = [17, 18, 19, 20, 21, 22, 23];
                var output = (int[])original.Clone();
                var recovered = (ManagedAccess)type.GetMethod(name)!.CreateDelegate(typeof(ManagedAccess));
                fixed (int* pointer = original)
                    Assert.That(recovered(ref output[3], offset, value), Is.EqualTo(native((byte*)(pointer + 3), offset, value)), name);
                Assert.That(output, Is.EqualTo(original), name + " writes only the addressed dword");
            }
        }
    }

    [Test]
    public void ManagedAddressDifferenceIsAByteDistanceForBothOperandOrders()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native differential tests require x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type);
        const string code = "48 8b c1 48 2b c2 c3";
        var types = X86PointerMemoryTests.Compile(app, [("Delta", code)], app.SystemTypes.SystemInt64Type, reference, reference);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(code.Replace(" ", "")));
        var native = Marshal.GetDelegateForFunctionPointer<NativeDifference>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (ManagedDifference)type.GetMethod("Delta")!.CreateDelegate(typeof(ManagedDifference));
            long[] values = [long.MinValue, -1, 0, 1, long.MaxValue];
            foreach (var left in new[] { 0, 2, 4 })
            foreach (var right in new[] { 0, 2, 4 })
            {
                var before = (long[])values.Clone();
                fixed (long* pointer = values)
                    Assert.That(recovered(ref values[left], ref values[right], 0), Is.EqualTo(native(pointer + left, pointer + right, 0)));
                Assert.That(values, Is.EqualTo(before));
            }
        }
    }

    [Test]
    public void LoopCarriedInteriorReferencesPreserveEveryNativeWriteThroughSourceRecompilation()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native differential tests require x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        const string code = "48 89 c8 48 85 d2 7e 0c 44 89 00 48 83 c0 04 48 ff ca 75 f4 48 2b c1 c3";
        var types = X86PointerMemoryTests.Compile(app, [("Fill", code)], app.SystemTypes.SystemInt64Type,
            new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(code.Replace(" ", "")));
        var native = Marshal.GetDelegateForFunctionPointer<NativeAccess>(cpu.Address);
        foreach (var type in types)
        foreach (var count in new[] { 0L, 1L, 3L, 5L })
        foreach (var value in new[] { 0L, -1L, (long)int.MinValue, 0x123456789abcdefL })
        {
            int[] original = [17, 18, 19, 20, 21, 22, 23]; var output = (int[])original.Clone();
            var recovered = (ManagedAccess)type.GetMethod("Fill")!.CreateDelegate(typeof(ManagedAccess));
            fixed (int* pointer = original)
                Assert.That(recovered(ref output[1], count, value), Is.EqualTo(native((byte*)(pointer + 1), count, value)));
            Assert.That(output, Is.EqualTo(original));
        }
    }

    [TestCase("offset", true)]
    [TestCase("reverse", true)]
    [TestCase("copy", true)]
    [TestCase("unknown", false)]
    [TestCase("different", false)]
    [TestCase("opaque-offset", false)]
    [TestCase("two-addresses", false)]
    public void AReferencePhiRequiresEveryBackEdgeToPreserveItsEntryReferenceType(string shape, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var entry = new LocalVariable("entry", new Register(null, "entry"), reference) { ParameterIndex = 0 };
        var root = new LocalVariable("root", new Register(null, "root"));
        var step = new LocalVariable("step", new Register(null, "step"));
        var unknown = new LocalVariable("unknown", new Register(null, "unknown"));
        var incompatible = new LocalVariable("incompatible", new Register(null, "incompatible"), new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type));
        var definition = shape switch
        {
            "offset" => new Instruction(1, OpCode.Add, step, root, new Immediate(4)),
            "reverse" => new Instruction(1, OpCode.Add, step, new Immediate(4), root),
            "copy" => new Instruction(1, OpCode.Move, step, root),
            "different" => new Instruction(1, OpCode.Move, step, incompatible),
            "opaque-offset" => new Instruction(1, OpCode.Add, step, root, unknown),
            "two-addresses" => new Instruction(1, OpCode.Add, step, root, entry),
            _ => new Instruction(1, OpCode.Nop),
        };
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Loop", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Static, [reference])
        {
            Locals = [entry, root, step, unknown, incompatible], ParameterLocals = [entry],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Phi, root, entry, step), definition, new Instruction(2, OpCode.Return),
            ]),
        };
        LocalVariables.ResolveTypesAndFields(method);
        if (expected)
            Assert.That(root.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        else
            Assert.That(root.Type, Is.Null);
        Assert.That(unknown.Type, Is.Null);
        Assert.That(incompatible.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void AddressedFieldsKeepReferencesAndDistancesAtTheNativeWidth(bool bits32, bool reverse)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var old = app.Binary.is32Bit;
        try
        {
            app.Binary.is32Bit = bits32;
            var holder = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Holder",
                app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
            var field = holder.InjectFieldContext("Value", app.SystemTypes.SystemInt64Type, System.Reflection.FieldAttributes.Public);
            field.Offset = bits32 ? 8 : 16;
            var receiver = new LocalVariable("receiver", new Register(null, "receiver"), holder) { ParameterIndex = 0 };
            var first = new AddressOf(new FieldReference(field, receiver, field.Offset));
            var second = new LocalVariable("second", new Register(null, "second"), new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type)) { ParameterIndex = 1 };
            var bytes = new LocalVariable("bytes", new Register(null, "bytes"));
            var interior = new LocalVariable("interior", new Register(null, "interior"));
            var sum = reverse ? new Instruction(1, OpCode.Add, interior, bytes, first) : new Instruction(1, OpCode.Add, interior, first, bytes);
            var method = holder.InjectMethodContext("Run", app.SystemTypes.SystemVoidType,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, holder, second.Type!);
            method.Locals = [receiver, second, bytes, interior]; method.ParameterLocals = [receiver, second];
            method.ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Subtract, bytes, first, second), sum,
                new Instruction(2, OpCode.Return),
            ]);
            LocalVariables.ResolveTypesAndFields(method);
            Assert.That(bytes.Type, Is.SameAs(bits32 ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type));
            Assert.That(interior.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
            Assert.That(((ByRefTypeAnalysisContext)interior.Type!).ElementType, Is.SameAs(field.FieldType));
        }
        finally { app.Binary.is32Bit = old; }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeAccess(byte* address, long offset, long value);
    private delegate long ManagedAccess(ref int address, long offset, long value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeDifference(long* left, long* right, long unused);
    private delegate long ManagedDifference(ref long left, ref long right, long unused);
    private delegate int CollectingAccess(ref int address, long offset, int value);
}
