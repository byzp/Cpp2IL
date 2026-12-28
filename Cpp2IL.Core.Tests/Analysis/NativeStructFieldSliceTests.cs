using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Emit;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeStructFieldSliceTests
{
    private ApplicationAnalysisContext app = null!;
    private TypeAnalysisContext bounds = null!, vector = null!;
    private static readonly int[] Patterns = [0, 1, -1, int.MinValue, int.MaxValue, 127, 128, 255, 256, 32767, 32768, 65535, 0x12345678];
    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        bounds = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Bounds")!;
        vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
    }

    [TestCase(0)] [TestCase(4)] [TestCase(8)]
    public void ArithmeticUpdatesOnlyTheSelectedNestedDword(int offset)
    {
        RequireNative();
        var bytes = offset == 0 ? Hex("2b1189510cc3") : Hex("2b51" + offset.ToString("x2") + "8951" + (12 + offset).ToString("x2") + "c3");
        var fixture = Compile(bytes, true);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var native = Marshal.GetDelegateForFunctionPointer<Update>(cpu.Address);
        var values = new List<int[]> { new int[6] };
        for (var lane = 0; lane < 6; lane++) foreach (var bits in Patterns) { var words = new[] { 11, -1, int.MinValue, 37, int.MaxValue, 83 }; words[lane] = bits; values.Add(words); }
        var random = new Random(1937); for (var sample = 0; sample < 128; sample++) values.Add(Enumerable.Range(0, 6).Select(_ => unchecked((int)random.NextInt64())).ToArray());
        foreach (var image in Images(fixture.Assembly))
        {
            var loaded = R.Assembly.Load(image); var type = loaded.GetType("Tests.Bounds")!;
            foreach (var words in values) foreach (var value in Patterns)
            {
                var storage = Marshal.AllocHGlobal(32);
                try
                {
                    for (var n = 0; n < 6; n++) Marshal.WriteInt32(storage, n * 4, words[n]); Marshal.WriteInt64(storage, 24, 0x123456789abcdef);
                    native(storage, value); var state = State(loaded, words); object[] args = [state, value]; loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, args);
                    var actual = Words(loaded, args[0]); var expected = (int[])words.Clone(); expected[3 + offset / 4] = unchecked(value - words[offset / 4]);
                    Assert.That(actual, Is.EqualTo(expected)); for (var n = 0; n < 6; n++) Assert.That(Marshal.ReadInt32(storage, n * 4), Is.EqualTo(expected[n]));
                    Assert.That(Marshal.ReadInt64(storage, 24), Is.EqualTo(0x123456789abcdef));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [TestCase(8, 0)] [TestCase(8, 1)] [TestCase(8, 5)] [TestCase(8, 11)]
    [TestCase(16, 0)] [TestCase(16, 1)] [TestCase(16, 6)] [TestCase(16, 10)]
    [TestCase(32, 0)] [TestCase(32, 1)] [TestCase(32, 4)] [TestCase(32, 8)]
    [TestCase(64, 0)] [TestCase(64, 1)] [TestCase(64, 4)]
    [TestCase(32, 0, true)] [TestCase(32, 4, true)] [TestCase(32, 8, true)]
    [TestCase(8, 1, true)] [TestCase(16, 1, true)] [TestCase(32, 1, true)] [TestCase(64, 1, true)]
    [TestCase(32, 4, true, "copy")] [TestCase(32, 4, true, "displacement")]
    [TestCase(32, 4, true, "copy displacement")]
    public void IntegerSlicesKeepUnalignedBytesAcrossNestedScalarFields(int width, int offset, bool address = false, string? alias = null)
    {
        RequireNative(); var displacement = (12 + offset).ToString("x2");
        var store = (width == 16 ? "66" : width == 64 ? "48" : "") + (width == 8 ? "88" : "89") + "51" + displacement;
        var read = (width == 8 ? "0fb6" : width == 16 ? "0fb7" : width == 64 ? "488b" : "8b") + "41" + displacement;
        var bytes = Hex(address ? alias switch
        {
            "copy" => "488d41" + displacement + "4989c0418910418b00c3",
            "displacement" => "488d410c8950" + offset.ToString("x2") + "8b40" + offset.ToString("x2") + "c3",
            "copy displacement" => "488d410c4989c0418950" + offset.ToString("x2") + "418b40" + offset.ToString("x2") + "c3",
            _ => "488d41" + displacement + (width == 16 ? "66" : width == 64 ? "48" : "")
                + (width == 8 ? "88" : "89") + "10"
                + (width == 8 ? "0fb6" : width == 16 ? "0fb7" : width == 64 ? "488b" : "8b") + "00c3",
        } : store + read + "c3"); var fixture = Compile(bytes, false);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var native = Marshal.GetDelegateForFunctionPointer<Access>(cpu.Address);
        foreach (var image in Images(fixture.Assembly))
        {
            var loaded = R.Assembly.Load(image);
            foreach (var value in new long[] { 0, 1, -1, int.MinValue, uint.MaxValue, long.MinValue, long.MaxValue, 0x123456789abcdef })
            {
                var memory = Enumerable.Range(0, 32).Select(n => (byte)(n * 37 + 11)).ToArray(); var storage = Marshal.AllocHGlobal(32);
                try
                {
                    Marshal.Copy(memory, 0, storage, 32); var words = Enumerable.Range(0, 6).Select(n => BitConverter.ToInt32(memory, n * 4)).ToArray(); var state = State(loaded, words);
                    var expected = native(storage, value); object[] args = [state, value]; var actual = (long)loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, args)!;
                    var changed = new byte[32]; Marshal.Copy(storage, changed, 0, 32);
                    Assert.That(actual, Is.EqualTo(expected)); Assert.That(Words(loaded, args[0]), Is.EqualTo(Enumerable.Range(0, 6).Select(n => BitConverter.ToInt32(changed, n * 4))));
                    for (var n = 0; n < 32; n++) if (n < 12 + offset || n >= 12 + offset + width / 8) Assert.That(changed[n], Is.EqualTo(memory[n]));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [TestCase(8, 32)] [TestCase(8, 64)] [TestCase(16, 32)] [TestCase(16, 64)]
    public void SignedNestedLoadsRetainDwordZeroHighBitsAndQwordSignBits(int width, int destination)
    {
        RequireNative(); var bytes = Hex((destination == 64 ? "48" : "") + (width == 8 ? "0fbe" : "0fbf") + "4104c3");
        var fixture = Compile(bytes, false); using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var native = Marshal.GetDelegateForFunctionPointer<Access>(cpu.Address);
        foreach (var image in Images(fixture.Assembly))
        {
            var loaded = R.Assembly.Load(image);
            foreach (var bits in Patterns)
            {
                int[] words = [11, bits, 37, 83, 127, 256]; var storage = Marshal.AllocHGlobal(24);
                try
                {
                    for (var n = 0; n < 6; n++) Marshal.WriteInt32(storage, n * 4, words[n]); object[] args = [State(loaded, words), 0L];
                    var actual = (long)loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, args)!;
                    var signed = width == 8 ? (long)unchecked((sbyte)bits) : unchecked((short)bits); var expected = destination == 32 ? (long)unchecked((uint)signed) : signed;
                    Assert.That(native(storage, 0), Is.EqualTo(expected)); Assert.That(actual, Is.EqualTo(expected)); Assert.That(Words(loaded, args[0]), Is.EqualTo(words));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [TestCase(32, 0)] [TestCase(32, 1)] [TestCase(32, 8)]
    [TestCase(64, 0)] [TestCase(64, 1)] [TestCase(64, 4)]
    public void FloatingSlicesLoadTheOriginalBitsWithoutChangingStorage(int width, int offset)
    {
        RequireNative();
        var bytes = Hex((width == 32 ? "f3" : "f2") + "0f1041" + offset.ToString("x2") + "c3");
        var fixture = Compile(bytes, false, floatingWidth: width);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var single = width == 32 ? Marshal.GetDelegateForFunctionPointer<SingleRead>(cpu.Address) : null;
        var @double = width == 64 ? Marshal.GetDelegateForFunctionPointer<DoubleRead>(cpu.Address) : null;
        foreach (var image in Images(fixture.Assembly))
        {
            var loaded = R.Assembly.Load(image);
            foreach (var bits in new ulong[] { 0, 1, ulong.MaxValue, 0x8000000080000000, 0x7ff000007f800000,
                0x7ff812347fc01234, 0x7ff012347f801234, 0x123456789abcdef })
            {
                var memory = Enumerable.Range(0, 32).Select(n => (byte)(n * 37 + 11)).ToArray();
                BitConverter.GetBytes(bits).CopyTo(memory, offset);
                var words = Enumerable.Range(0, 6).Select(n => BitConverter.ToInt32(memory, n * 4)).ToArray();
                var storage = Marshal.AllocHGlobal(32);
                try
                {
                    Marshal.Copy(memory, 0, storage, 32);
                    object[] args = [State(loaded, words), 0L];
                    var actual = loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, args)!;
                    if (width == 32)
                    {
                        var expected = BitConverter.ToInt32(memory, offset);
                        Assert.That(BitConverter.SingleToInt32Bits(single!(storage, 0)), Is.EqualTo(expected));
                        Assert.That(BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(expected));
                    }
                    else
                    {
                        var expected = BitConverter.ToInt64(memory, offset);
                        Assert.That(BitConverter.DoubleToInt64Bits(@double!(storage, 0)), Is.EqualTo(expected));
                        Assert.That(BitConverter.DoubleToInt64Bits((double)actual), Is.EqualTo(expected));
                    }
                    Assert.That(Words(loaded, args[0]), Is.EqualTo(words));
                    var unchanged = new byte[32];
                    Marshal.Copy(storage, unchanged, 0, 32);
                    Assert.That(unchanged, Is.EqualTo(memory));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [TestCase("padding")] [TestCase("reference")] [TestCase("layout")] [TestCase("size")]
    [TestCase("packing")] [TestCase("order")] [TestCase("offset")] [TestCase("cross boundary")]
    [TestCase("address cross boundary")] [TestCase("address before field")]
    public void UnprovenStorageCannotBecomeANarrowSuccessfulAccess(string mismatch)
    {
        var first = vector.Fields.First(f => !f.IsStatic); var original = first.OverrideFieldType; var second = vector.Fields.Where(f => !f.IsStatic).Skip(1).First(); var originalOffset = second.OverrideOffset;
        try
        {
            if (mismatch == "padding") first.FieldType = app.SystemTypes.SystemByteType;
            if (mismatch == "reference") first.FieldType = app.SystemTypes.SystemStringType;
            if (mismatch == "offset") second.Offset = 5;
            var bytes = mismatch switch
            {
                "cross boundary" => "488b4108c3",
                "address cross boundary" => "488d4108488b00c3",
                "address before field" => "488d410c8b40fcc3",
                _ => "8b01c3",
            };
            Assert.That(() => Compile(Hex(bytes), false, mismatch), Throws.TypeOf<DecompilerException>());
        }
        finally { first.OverrideFieldType = original; second.OverrideOffset = originalOffset; }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ADeclaredScalarInSizedStoragePreservesItsBitsAndAllReservedBytes(bool alias)
    {
        RequireNative();
        var originalFields = vector.Fields.ToArray(); var bitfield = vector.Definition!.Bitfield;
        try
        {
            vector.Fields.Clear(); vector.Fields.Add(originalFields.First(field => !field.IsStatic)); vector.Definition.Bitfield &= ~(1u << 11);
            var bytes = Hex(alias ? "488d410c89108b00c3" : "89510c8b410cc3");
            var fixture = Compile(bytes, false, "sized-prefix");
            using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var native = Marshal.GetDelegateForFunctionPointer<Access>(cpu.Address);
            foreach (var image in Images(fixture.Assembly))
            {
                var loaded = R.Assembly.Load(image); var target = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var bridge = new DynamicMethod("Access", typeof(long), [typeof(IntPtr), typeof(long)], typeof(NativeStructFieldSliceTests).Module, true);
                var il = bridge.GetILGenerator(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Conv_U); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Call, target); il.Emit(OpCodes.Ret);
                var recovered = (Access)bridge.CreateDelegate(typeof(Access));
                foreach (var bits in new long[] { 0, 1, -1, int.MinValue, uint.MaxValue, 0x7fc12345, 0x7f812345, long.MinValue, long.MaxValue })
                {
                    var original = Marshal.AllocHGlobal(32); var output = Marshal.AllocHGlobal(32);
                    try
                    {
                        var before = Enumerable.Range(0, 32).Select(n => (byte)(n * 37 + 11)).ToArray();
                        Marshal.Copy(before, 0, original, before.Length); Marshal.Copy(before, 0, output, before.Length);
                        Assert.That(recovered(output, bits), Is.EqualTo(native(original, bits)));
                        var expected = new byte[32]; var observed = new byte[32];
                        Marshal.Copy(original, expected, 0, 32); Marshal.Copy(output, observed, 0, 32);
                        Assert.That(observed, Is.EqualTo(expected), "the declared scalar is the only modified byte range");
                    }
                    finally { Marshal.FreeHGlobal(original); Marshal.FreeHGlobal(output); }
                }
            }
        }
        finally { vector.Fields.Clear(); vector.Fields.AddRange(originalFields); vector.Definition.Bitfield = bitfield; }
    }

    [TestCase("default-size", 0)]
    [TestCase("sized-prefix-wrong-size", 0)]
    [TestCase("sized-prefix", 4)]
    [TestCase("sized-prefix", 8)]
    [TestCase("sized-prefix", 0, true)]
    public void SizedStorageDoesNotMakeItsReservedBytesIntoDeclaredScalars(string shape, int offset, bool wide = false)
    {
        var originalFields = vector.Fields.ToArray(); var bitfield = vector.Definition!.Bitfield;
        try
        {
            vector.Fields.Clear(); vector.Fields.Add(originalFields.First(field => !field.IsStatic));
            if (shape != "default-size") vector.Definition.Bitfield &= ~(1u << 11);
            Assert.That(() => Compile(Hex((wide ? "488b41" : "8b41") + (12 + offset).ToString("x2") + "c3"), false, shape), Throws.TypeOf<DecompilerException>());
        }
        finally { vector.Fields.Clear(); vector.Fields.AddRange(originalFields); vector.Definition.Bitfield = bitfield; }
    }

    [Test]
    public void AnExactFieldAddressCanReachItsOwnersPrecedingScalarHeader()
    {
        RequireNative();
        var plane = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Plane")!;
        var fields = plane.Fields.ToArray(); var buffer = fields.Single(field => !field.IsStatic && field.FieldType == vector);
        var header = fields.Single(field => !field.IsStatic && field.FieldType.FullName == "System.Single");
        var oldBufferOffset = buffer.OverrideOffset; var oldHeaderOffset = header.OverrideOffset;
        try
        {
            plane.Fields.Clear(); plane.Fields.Add(header); plane.Fields.Add(buffer); header.Offset = 0; buffer.Offset = 4;
            var bytes = Hex("488d41048950fc8b40fcc3"); var fixture = Compile(bytes, false, receiver: plane);
            using var cpu = new X86PointerMemoryTests.NativeProgram(bytes); var native = Marshal.GetDelegateForFunctionPointer<Access>(cpu.Address);
            foreach (var image in Images(fixture.Assembly))
            {
                var loaded = R.Assembly.Load(image); var target = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var bridge = new DynamicMethod("Header", typeof(long), [typeof(IntPtr), typeof(long)], typeof(NativeStructFieldSliceTests).Module, true);
                var il = bridge.GetILGenerator(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Conv_U); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Call, target); il.Emit(OpCodes.Ret);
                var recovered = (Access)bridge.CreateDelegate(typeof(Access));
                foreach (var bits in new long[] { 0, 1, -1, int.MinValue, uint.MaxValue, 0x7fc12345, 0x7f812345, long.MinValue, long.MaxValue })
                {
                    var original = Marshal.AllocHGlobal(32); var output = Marshal.AllocHGlobal(32);
                    try
                    {
                        var before = Enumerable.Range(0, 32).Select(n => (byte)(n * 37 + 11)).ToArray();
                        Marshal.Copy(before, 0, original, before.Length); Marshal.Copy(before, 0, output, before.Length);
                        Assert.That(recovered(output, bits), Is.EqualTo(native(original, bits)));
                        var expected = new byte[32]; var observed = new byte[32];
                        Marshal.Copy(original, expected, 0, 32); Marshal.Copy(output, observed, 0, 32);
                        Assert.That(observed, Is.EqualTo(expected));
                    }
                    finally { Marshal.FreeHGlobal(original); Marshal.FreeHGlobal(output); }
                }
            }
        }
        finally { plane.Fields.Clear(); plane.Fields.AddRange(fields); buffer.OverrideOffset = oldBufferOffset; header.OverrideOffset = oldHeaderOffset; }
    }

    [TestCase("before-owner")]
    [TestCase("wide")]
    [TestCase("header-offset")]
    [TestCase("header-type")]
    public void AFieldDisplacementCannotInventScalarHeaderStorage(string shape)
    {
        var plane = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Plane")!;
        var fields = plane.Fields.ToArray(); var buffer = fields.Single(field => !field.IsStatic && field.FieldType == vector);
        var header = fields.Single(field => !field.IsStatic && field.FieldType.FullName == "System.Single");
        var oldBufferOffset = buffer.OverrideOffset; var oldHeaderOffset = header.OverrideOffset;
        try
        {
            plane.Fields.Clear(); plane.Fields.Add(header); plane.Fields.Add(buffer); header.Offset = shape == "header-offset" ? 1 : 0; buffer.Offset = 4;
            var bytes = Hex("488d4104" + (shape == "wide" ? "488b40fc" : shape == "before-owner" ? "8b40f8" : "8b40fc") + "c3");
            Assert.That(() => Compile(bytes, false, shape, receiver: plane), Throws.TypeOf<DecompilerException>());
        }
        finally { plane.Fields.Clear(); plane.Fields.AddRange(fields); buffer.OverrideOffset = oldBufferOffset; header.OverrideOffset = oldHeaderOffset; }
    }

    private (AssemblyDefinition Assembly, MethodAnalysisContext Context) Compile(byte[] bytes, bool arithmetic, string? invalid = null, int floatingWidth = 0, TypeAnalysisContext? receiver = null)
    {
        var assembly = new AssemblyDefinition("StructSlices" + Guid.NewGuid().ToString("N"), new Version(1,0,0,0)); var module = new ModuleDefinition("StructSlices.dll", new AssemblyReference("mscorlib", new Version(4,0,0,0))); assembly.Modules.Add(module);
        receiver ??= bounds;
        var child = Model(vector, "Vector", module); var parent = Model(receiver, "Bounds", module);
        if (invalid == "header-type") parent.Fields[0].Signature!.FieldType = module.CorLibTypeFactory.Int32;
        if (invalid == "layout") child.Attributes &= ~A.TypeAttributes.LayoutMask;
        if (invalid == "size") child.ClassLayout = new ClassLayout(0, 16);
        if (invalid is "sized-prefix" or "default-size") child.ClassLayout = new ClassLayout(0, 12);
        if (invalid == "sized-prefix-wrong-size") child.ClassLayout = new ClassLayout(0, 16);
        if (invalid == "packing") child.ClassLayout = new ClassLayout(1, 0);
        if (invalid == "order") { var first = child.Fields[0]; child.Fields.Remove(first); child.Fields.Add(first); }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var resultType = arithmetic ? app.SystemTypes.SystemVoidType : floatingWidth == 32 ? app.SystemTypes.SystemSingleType
            : floatingWidth == 64 ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemInt64Type;
        var inputType = arithmetic ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", resultType, R.MethodAttributes.Public | R.MethodAttributes.Static, [new ByRefTypeAnalysisContext(receiver), inputType]);
        var decoder = N.Decoder.Create(64,new N.ByteArrayCodeReader(bytes)); var native = new List<N.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        context.RawBytes = new BinarySlice(bytes); context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native)); context.ParameterOperands = [new Register(null,"rcx"),new Register(null,"rdx")];
        StackAnalyzer.Analyze(context); context.ControlFlowGraph.RemoveUnreachableBlocks(); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context); DeadCodeEliminator.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(resultType.ToTypeSignature(), [parent.ToTypeSignature().MakeByReferenceType(), inputType.ToTypeSignature()])); owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); return (assembly, context);
    }
    private TypeDefinition Model(TypeAnalysisContext type, string name, ModuleDefinition module)
    {
        var model = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","ValueType")); module.TopLevelTypes.Add(model); type.PutExtraData("AsmResolverType",model);
        foreach (var field in type.Fields.Where(f => !f.IsStatic)) { var member = new FieldDefinition(field.Name,A.FieldAttributes.Public,field.FieldType.ToTypeSignature()); model.Fields.Add(member); field.PutExtraData("AsmResolverField",member); } return model;
    }
    private object State(R.Assembly assembly, int[] words)
    {
        var type = assembly.GetType("Tests.Bounds")!; var child = assembly.GetType("Tests.Vector")!; var result = Activator.CreateInstance(type)!; var fields = bounds.Fields.Where(f => !f.IsStatic).ToArray(); var lanes = vector.Fields.Where(f => !f.IsStatic).ToArray();
        for (var n = 0; n < 2; n++) { var value = Activator.CreateInstance(child)!; for (var lane = 0; lane < 3; lane++) child.GetField(lanes[lane].Name)!.SetValue(value, BitConverter.Int32BitsToSingle(words[n * 3 + lane])); type.GetField(fields[n].Name)!.SetValue(result,value); } return result;
    }
    private int[] Words(R.Assembly assembly, object state)
    {
        var type = assembly.GetType("Tests.Bounds")!; var child = assembly.GetType("Tests.Vector")!; return bounds.Fields.Where(f => !f.IsStatic).SelectMany(f => vector.Fields.Where(v => !v.IsStatic).Select(v => BitConverter.SingleToInt32Bits((float)child.GetField(v.Name)!.GetValue(type.GetField(f.Name)!.GetValue(state))!))).ToArray();
    }
    private static byte[][] Images(AssemblyDefinition assembly) { var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly); return [binary,NativeScalarStackStorageTests.Recompile(binary)]; }
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes);
    private static void RequireNative() { if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows())) Assert.Ignore("Requires native x64 Linux or Windows."); }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate void Update(IntPtr storage,int value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate long Access(IntPtr storage,long value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate float SingleRead(IntPtr storage,long value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate double DoubleRead(IntPtr storage,long value);
}
