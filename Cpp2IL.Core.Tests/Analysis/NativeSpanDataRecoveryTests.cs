using System;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeSpanDataRecoveryTests
{
    [TestCase(false, false, 8, false)]
    [TestCase(true, true, 8, true)]
    [TestCase(true, true, 16, true)]
    [TestCase(false, true, 32, false)]
    [TestCase(true, false, 32, true)]
    [TestCase(true, false, 64, false)]
    public unsafe void NativeSpanStorageRetainsReferencesAcrossGcAndSourceRecompilation(bool readOnly, bool swapped, int width, bool signed)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var f = new Fixture(readOnly);
        var data = new LocalVariable("data", new Register(null, "data"), f.App.SystemTypes.SystemUInt64Type);
        var copy = new LocalVariable("copy", new Register(null, "copy"), f.App.SystemTypes.SystemUInt64Type);
        var loaded = new LocalVariable("loaded", new Register(null, "loaded"));
        var result = new LocalVariable("result", new Register(null, "result"), f.App.SystemTypes.SystemInt64Type);
        var index = new LocalVariable("index", new Register(null, "index"), f.App.SystemTypes.SystemInt32Type) { ParameterIndex = 1 };
        var memory = swapped ? new MemoryOperand(index, copy, addend: 1, scale: 1) : new MemoryOperand(copy, index, addend: 1, scale: 1);
        memory.WidthBits = width; memory.SignExtend = signed;
        f.Read.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, data, f.Projection),
            new Instruction(1, OpCode.Move, copy, data),
            new Instruction(2, OpCode.CallVoid, f.ClearAndCollect, f.SpanLocal),
            new Instruction(3, OpCode.Move, loaded, memory),
            new Instruction(4, OpCode.IntegerExtract, result, loaded, new Immediate(width <= 32 ? 32 : 64), new Immediate(0), new Immediate(signed ? 1 : 0)),
            new Instruction(5, OpCode.Return, result),
        ]);
        f.Reference.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, data, f.Projection), new Instruction(1, OpCode.Return, data),
        ]);
        var length = new LocalVariable("length", new Register(null, "length"), f.App.SystemTypes.SystemInt32Type);
        f.Length.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, length, new FieldReference(f.LengthField, f.SpanLocal, f.LengthField.Offset)),
            new Instruction(1, OpCode.Return, length),
        ]);
        foreach (var method in new[] { f.Read, f.Reference, f.Length })
        {
            LocalVariables.ResolveTypesAndFields(method);
            IlGenerator.GenerateIl(method, method.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
            Assert.That(method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        Assert.That(copy.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        Assert.That(loaded.Type, Is.Not.Null);
        var assembly = f.Assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var bodies = assembly.ManifestModule!.GetAllTypes().SelectMany(type => type.Methods).ToDictionary(method => method, method => method.CilMethodBody);
        foreach (var method in bodies.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "SpanStorageStream" + Guid.NewGuid().ToString("N"));
        byte[] streamed;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], directory, releaseMethodBodies: true, fillOneMethod: method => method.CilMethodBody = bodies[method]);
            streamed = File.ReadAllBytes(Path.Combine(directory, assembly.ManifestModule.Name!));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
        var nativeBytes = Convert.FromHexString(width switch
        {
            8 => signed ? "4863d20fbe4411014863c0c3" : "4863d20fb6441101c3",
            16 => "4863d20fbf4411014863c0c3",
            32 => signed ? "4863d24863441101c3" : "4863d28b441101c3",
            _ => "4863d2488b441101c3",
        });
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image), streamed, NativeScalarStackStorageTests.Recompile(streamed) })
        {
            var calls = R.Assembly.Load(bytes).GetType("Tests.Calls")!;
            var values = Enumerable.Range(0, 257).Select(value => (byte)(value * 73)).ToArray();
            var original = values.ToArray();
            if (readOnly)
            {
                var read = calls.GetMethod("Read")!.CreateDelegate<ReadOnlyReader>();
                var reference = calls.GetMethod("Reference")!.CreateDelegate<ReadOnlyReference>();
                var getLength = calls.GetMethod("Length")!.CreateDelegate<ReadOnlyLength>();
                foreach (var start in new[] { 0, 7, values.Length })
                foreach (var count in new[] { 0, values.Length - start })
                {
                    ReadOnlySpan<byte> span = values.AsSpan(start, count);
                    ref var actual = ref reference(ref span);
                    ref var expected = ref MemoryMarshal.GetReference(span);
                    Assert.That(System.Runtime.CompilerServices.Unsafe.AreSame(ref actual, ref expected), Is.True);
                    Assert.That(getLength(ref span), Is.EqualTo(count));
                }
                ReadOnlySpan<byte> empty = default;
                ref var zero = ref reference(ref empty);
                Assert.That(System.Runtime.CompilerServices.Unsafe.IsNullRef(ref zero), Is.True);
                foreach (var position in new[] { 0, 9, 117, 247 })
                {
                    ReadOnlySpan<byte> span = values;
                    long expected; fixed (byte* address = values) expected = native((nint)address, position);
                    Assert.That(read(ref span, position), Is.EqualTo(expected), calls.Assembly.FullName);
                    Assert.That(span.IsEmpty, Is.True);
                }
            }
            else
            {
                var read = calls.GetMethod("Read")!.CreateDelegate<Reader>();
                var reference = calls.GetMethod("Reference")!.CreateDelegate<Reference>();
                var getLength = calls.GetMethod("Length")!.CreateDelegate<Length>();
                foreach (var start in new[] { 0, 7, values.Length })
                foreach (var count in new[] { 0, values.Length - start })
                {
                    Span<byte> span = values.AsSpan(start, count);
                    ref var actual = ref reference(ref span);
                    ref var expected = ref MemoryMarshal.GetReference(span);
                    Assert.That(System.Runtime.CompilerServices.Unsafe.AreSame(ref actual, ref expected), Is.True);
                    Assert.That(getLength(ref span), Is.EqualTo(count));
                }
                Span<byte> empty = default;
                ref var zero = ref reference(ref empty);
                Assert.That(System.Runtime.CompilerServices.Unsafe.IsNullRef(ref zero), Is.True);
                foreach (var position in new[] { 0, 9, 117, 247 })
                {
                    Span<byte> span = values;
                    long expected; fixed (byte* address = values) expected = native((nint)address, position);
                    Assert.That(read(ref span, position), Is.EqualTo(expected), calls.Assembly.FullName);
                    Assert.That(span.IsEmpty, Is.True);
                }
            }
            Assert.That(values, Is.EqualTo(original));
        }
    }

    [TestCase("integer escape")]
    [TestCase("scaled pointer")]
    [TestCase("partial pointer")]
    [TestCase("floating pointer")]
    [TestCase("wrong closed owner")]
    [TestCase("wrong wrapper")]
    [TestCase("extra field")]
    [TestCase("use before definition")]
    [TestCase("multiple definitions")]
    [TestCase("synchronized API")]
    public void UnprovenSpanDataDoesNotBecomeAManagedReference(string reason)
    {
        var f = new Fixture(true);
        var data = new LocalVariable("data", new Register(null, "data"), f.App.SystemTypes.SystemUInt64Type);
        var result = new LocalVariable("result", new Register(null, "result"));
        var memory = new MemoryOperand(data) { WidthBits = 8 };
        if (reason == "scaled pointer") memory = new MemoryOperand(new Immediate(1), data, scale: 2) { WidthBits = 8 };
        if (reason == "partial pointer") f.Projection = new FieldReference(NativeScalarFieldAccessAnalysisContext.Create(f.PointerField, new MemoryOperand { WidthBits = 32 }), f.SpanLocal, 0);
        if (reason == "floating pointer") f.Projection = new FieldReference(NativeScalarFieldAccessAnalysisContext.Create(f.PointerField, new MemoryOperand { WidthBits = 64, IsFloatingPoint = true }), f.SpanLocal, 0);
        if (reason == "wrong closed owner") f.Projection = new FieldReference(NativeScalarFieldAccessAnalysisContext.Create(
            new ConcreteGenericFieldAnalysisContext(f.PointerField.BaseFieldContext, [f.App.SystemTypes.SystemCharType], 0), new MemoryOperand { WidthBits = 64 }), f.SpanLocal, 0);
        if (reason == "wrong wrapper") f.PointerField.BaseFieldContext.FieldType = f.App.SystemTypes.SystemUInt64Type;
        if (reason == "extra field") f.Span.GenericType.Fields.Add(new InjectedFieldAnalysisContext("extra", f.App.SystemTypes.SystemInt32Type, R.FieldAttributes.Private, f.Span.GenericType, 12));
        if (reason == "synchronized API")
            foreach (var api in f.App.AssembliesByName["mscorlib"].GetTypeByFullName("System.Runtime.InteropServices.MemoryMarshal")!.Methods.Where(method => method.Name == "GetReference"))
                api.ImplAttributes |= R.MethodImplAttributes.Synchronized;
        var projection = new Instruction(0, OpCode.Move, data, f.Projection);
        var read = new Instruction(1, OpCode.Move, result, memory);
        f.Read.ControlFlowGraph = new ISILControlFlowGraph(reason switch
        {
            "integer escape" => [projection, new Instruction(1, OpCode.Return, data)],
            "use before definition" => [read, projection, new Instruction(2, OpCode.Return, result)],
            "multiple definitions" => [projection, new Instruction(1, OpCode.Move, data, new Immediate(0)), read, new Instruction(2, OpCode.Return, result)],
            _ => [projection, read, new Instruction(2, OpCode.Return, result)],
        });
        Assert.That(NativeSpanDataRecovery.Run(f.Read), Is.False);
        Assert.That(projection.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(data.Type, Is.SameAs(f.App.SystemTypes.SystemUInt64Type));
    }

    private sealed class Fixture
    {
        internal readonly ApplicationAnalysisContext App;
        internal readonly AssemblyAnalysisContext Assembly;
        internal readonly GenericInstanceTypeAnalysisContext Span;
        internal readonly ConcreteGenericFieldAnalysisContext PointerField;
        internal readonly FieldAnalysisContext LengthField;
        internal readonly InjectedMethodAnalysisContext Read, Reference, Length, ClearAndCollect;
        internal readonly LocalVariable SpanLocal;
        internal FieldReference Projection;

        internal Fixture(bool readOnly)
        {
            App = TestGameLoader.LoadSimple2022Game();
            var spanDefinition = App.AssembliesByName["mscorlib"].GetTypeByFullName(readOnly ? "System.ReadOnlySpan`1" : "System.Span`1")!;
            Assert.That(spanDefinition, Is.Not.Null);
            Span = spanDefinition.MakeGenericInstanceType([App.SystemTypes.SystemByteType]);
            PointerField = (ConcreteGenericFieldAnalysisContext)GenericInstanceFieldLayout.FindFieldAtOffset(Span, 0)!;
            LengthField = GenericInstanceFieldLayout.FindFieldAtOffset(Span, App.Binary.PointerSizeBytes)!;
            Assembly = App.InjectAssembly("SpanStorage" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var owner = Assembly.InjectType("Tests", "Calls", App.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
            var spanRef = new ByRefTypeAnalysisContext(Span);
            Read = owner.InjectMethodContext("Read", App.SystemTypes.SystemInt64Type, R.MethodAttributes.Public | R.MethodAttributes.Static, spanRef, App.SystemTypes.SystemInt32Type);
            Reference = owner.InjectMethodContext("Reference", new ByRefTypeAnalysisContext(App.SystemTypes.SystemByteType), R.MethodAttributes.Public | R.MethodAttributes.Static, spanRef);
            Length = owner.InjectMethodContext("Length", App.SystemTypes.SystemInt32Type, R.MethodAttributes.Public | R.MethodAttributes.Static, spanRef);
            ClearAndCollect = owner.InjectMethodContext("ClearAndCollect", App.SystemTypes.SystemVoidType, R.MethodAttributes.Public | R.MethodAttributes.Static, spanRef);
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(App);
            var clear = ClearAndCollect.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            clear.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = true };
            var il = clear.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Initobj, Span.ToTypeSignature().ToTypeDefOrRef());
            il.Add(CilOpCodes.Ldc_I4_2); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Ldc_I4_1);
            var factory = clear.DeclaringModule!.CorLibTypeFactory;
            il.Add(CilOpCodes.Call, factory.CorLibScope.CreateTypeReference("System", "GC").CreateMemberReference("Collect",
                AsmResolver.DotNet.Signatures.MethodSignature.CreateStatic(factory.Void, [factory.Int32, factory.CorLibScope.CreateTypeReference("System", "GCCollectionMode").ToTypeSignature(true), factory.Boolean, factory.Boolean])));
            il.Add(CilOpCodes.Ret);
            SpanLocal = new LocalVariable("span", new Register(null, "span"), spanRef) { ParameterIndex = 0 };
            Projection = new FieldReference(NativeScalarFieldAccessAnalysisContext.Create(PointerField, new MemoryOperand { WidthBits = App.Binary.PointerSizeBytes * 8 }), SpanLocal, 0);
        }
    }

    private delegate long Reader(ref Span<byte> span, int index);
    private delegate long ReadOnlyReader(ref ReadOnlySpan<byte> span, int index);
    private delegate ref byte Reference(ref Span<byte> span);
    private delegate ref byte ReadOnlyReference(ref ReadOnlySpan<byte> span);
    private delegate int Length(ref Span<byte> span);
    private delegate int ReadOnlyLength(ref ReadOnlySpan<byte> span);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeRead(nint data, int index);
}
