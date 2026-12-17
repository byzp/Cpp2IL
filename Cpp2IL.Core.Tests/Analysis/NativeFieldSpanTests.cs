using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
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
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeFieldSpanTests
{
    [TestCase("int")]
    [TestCase("uint")]
    [TestCase("float")]
    public void OneNativeWordWritesAndReadsBothAdjacentFieldsWithoutChangingTheTail(string kind)
    {
        RequireNative();
        var fixture = Compile(kind, "48 89 11 48 8b 01 c3", false);
        Assert.That(fixture.Method.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode.Code == CilCode.Stind_I8), Is.EqualTo(1),
            "the original word write must remain one word write");
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly); var source = Recompile(binary);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("48 89 11 48 8b 01 c3"));
        var native = Marshal.GetDelegateForFunctionPointer<WordAccess>(cpu.Address);
        foreach (var image in new[] { binary, source })
        {
            var loaded = Reflection.Assembly.Load(image); var run = loaded.GetType("Tests.Access")!.GetMethod("Run")!;
            var type = loaded.GetType("Tests.Pair")!;
            foreach (var bits in new ulong[] { 0, 1, ulong.MaxValue, 0x1234567887654321, 0x7fc0004280000000, 0x800000007f800000 })
            {
                var receiver = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type); type.GetField("Tail")!.SetValue(receiver, 0x12345678);
                var storage = Marshal.AllocHGlobal(12);
                try
                {
                    Marshal.WriteInt64(storage, 0); Marshal.WriteInt32(storage, 8, 0x12345678);
                    var expected = native(storage, bits); var arguments = new object[] { receiver, bits };
                    Assert.That(run.Invoke(null, arguments), Is.EqualTo(expected));
                    receiver = arguments[0];
                    Assert.That(Bits(type.GetField("First")!.GetValue(receiver)!), Is.EqualTo(unchecked((uint)bits)));
                    Assert.That(Bits(type.GetField("Second")!.GetValue(receiver)!), Is.EqualTo((uint)(bits >> 32)));
                    Assert.That(type.GetField("Tail")!.GetValue(receiver), Is.EqualTo(Marshal.ReadInt32(storage, 8)));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [Test]
    public void ADoubleLoadUsesAllSixtyFourBitsOfTheAdjacentFields()
    {
        RequireNative();
        var fixture = Compile("float", "f2 0f 10 01 c3", true);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly); var source = Recompile(binary);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("f2 0f 10 01 c3"));
        var native = Marshal.GetDelegateForFunctionPointer<DoubleRead>(cpu.Address);
        foreach (var image in new[] { binary, source })
        {
            var loaded = Reflection.Assembly.Load(image); var type = loaded.GetType("Tests.Pair")!; var run = loaded.GetType("Tests.Access")!.GetMethod("Run")!;
            foreach (var bits in new ulong[] { 0, ulong.MaxValue, 0x8000000000000000, 0x7ff8000000000042, 0x0123456789abcdef })
            {
                var receiver = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                type.GetField("First")!.SetValue(receiver, BitConverter.Int32BitsToSingle(unchecked((int)bits)));
                type.GetField("Second")!.SetValue(receiver, BitConverter.Int32BitsToSingle(unchecked((int)(bits >> 32))));
                var storage = Marshal.AllocHGlobal(12);
                try
                {
                    Marshal.WriteInt64(storage, unchecked((long)bits));
                    var expected = native(storage); var actual = (double)run.Invoke(null, [receiver])!;
                    Assert.That(BitConverter.DoubleToInt64Bits(actual), Is.EqualTo(BitConverter.DoubleToInt64Bits(expected)));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [TestCase("int")]
    [TestCase("uint")]
    [TestCase("float")]
    public void ADoubleRegisterStorePreservesItsWordBitsInsteadOfConvertingThem(string kind)
    {
        RequireNative();
        var fixture = Compile(kind, "f2 0f 11 09 48 8b 01 c3", false, "double source");
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly); var source = Recompile(binary);
        // SysV's first floating input is XMM0; Windows' second slot is XMM1.
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex("0f 28 c8 48 89 f9 f2 0f 11 09 48 8b 01 c3"));
        var native = Marshal.GetDelegateForFunctionPointer<DoubleWrite>(cpu.CodeAddress);
        foreach (var image in new[] { binary, source })
        {
            var loaded = Reflection.Assembly.Load(image); var type = loaded.GetType("Tests.Pair")!; var run = loaded.GetType("Tests.Access")!.GetMethod("Run")!;
            foreach (var bits in new ulong[] { 0, ulong.MaxValue, 0x8000000000000000, 0x7ff8000000000042, 0x0123456789abcdef })
            {
                var receiver = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type); var value = BitConverter.Int64BitsToDouble(unchecked((long)bits));
                var storage = Marshal.AllocHGlobal(12);
                try
                {
                    var expected = native(storage, value); var arguments = new object[] { receiver, value };
                    Assert.That(run.Invoke(null, arguments), Is.EqualTo(expected)); receiver = arguments[0];
                    Assert.That(Bits(type.GetField("First")!.GetValue(receiver)!), Is.EqualTo((uint)bits));
                    Assert.That(Bits(type.GetField("Second")!.GetValue(receiver)!), Is.EqualTo((uint)(bits >> 32)));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [TestCase("gap")]
    [TestCase("reference field")]
    [TestCase("reference owner")]
    [TestCase("auto layout")]
    [TestCase("managed field order")]
    [TestCase("managed explicit offsets")]
    [TestCase("alias overlap")]
    [TestCase("narrow source")]
    public void UnprovenSpansCannotBecomeASuccessfulFirstFieldWrite(string reason)
    {
        Assert.That(() => Compile("int", "48 89 11 48 8b 01 c3", false, reason), Throws.TypeOf<DecompilerException>());
    }

    [Test]
    public void AFieldAddressStillWritesOneWordAcrossItsTwoActualFields()
    {
        RequireNative();
        var fixture = Compile("int", "48 8d 41 04 48 89 10 48 8b 00 c3", false);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly); var source = Recompile(binary);
        Assert.That(fixture.Method.CilMethodBody!.Instructions.Count(instruction => instruction.OpCode.Code == CilCode.Stind_I8), Is.EqualTo(1));
        foreach (var image in new[] { binary, source })
        {
            var loaded = Reflection.Assembly.Load(image); var type = loaded.GetType("Tests.Pair")!; var run = loaded.GetType("Tests.Access")!.GetMethod("Run")!;
            foreach (var bits in new ulong[] { 0, ulong.MaxValue, 0x1234567887654321 })
            {
                var receiver = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type); type.GetField("First")!.SetValue(receiver, 123);
                var arguments = new object[] { receiver, bits };
                Assert.That(run.Invoke(null, arguments), Is.EqualTo(bits)); receiver = arguments[0];
                Assert.That(type.GetField("First")!.GetValue(receiver), Is.EqualTo(123));
                Assert.That(unchecked((uint)(int)type.GetField("Second")!.GetValue(receiver)!), Is.EqualTo((uint)bits));
                Assert.That(unchecked((uint)(int)type.GetField("Tail")!.GetValue(receiver)!), Is.EqualTo((uint)(bits >> 32)));
            }
        }
    }

    private static (AssemblyDefinition Assembly, MethodDefinition Method) Compile(string kind, string program, bool readDouble, string? invalid = null)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var reference = invalid == "reference owner";
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Pair",
            reference ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemValueTypeType, Reflection.TypeAttributes.Public | Reflection.TypeAttributes.Sealed);
        var element = kind switch { "uint" => app.SystemTypes.SystemUInt32Type, "float" => app.SystemTypes.SystemSingleType, _ => app.SystemTypes.SystemInt32Type };
        var first = new InjectedFieldAnalysisContext("First", element, Reflection.FieldAttributes.Public, owner, 0);
        var second = new InjectedFieldAnalysisContext("Second", invalid == "reference field" ? app.SystemTypes.SystemObjectType : element,
            Reflection.FieldAttributes.Public, owner, invalid == "gap" ? 8 : 4);
        var tail = new InjectedFieldAnalysisContext("Tail", app.SystemTypes.SystemInt32Type, Reflection.FieldAttributes.Public, owner, 8);
        owner.Fields.AddRange([first, second, tail]);
        if (invalid == "alias overlap") owner.Fields.Add(new InjectedFieldAnalysisContext("Alias", app.SystemTypes.SystemByteType, Reflection.FieldAttributes.Public, owner, 1));
        var assembly = new AssemblyDefinition("FieldSpan" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FieldSpan.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Pair", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.Sealed
            | (reference || invalid == "auto layout" ? 0 : invalid == "managed explicit offsets" ? IlAttributes.TypeAttributes.ExplicitLayout : IlAttributes.TypeAttributes.SequentialLayout), reference ? module.CorLibTypeFactory.Object.Type
                : new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(type); owner.PutExtraData("AsmResolverType", type);
        foreach (var field in owner.Fields)
        {
            var definition = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            if (invalid == "managed explicit offsets") definition.FieldOffset = field.Name == "Second" ? 8 : field.Name == "Tail" ? 4 : 0;
            type.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        if (invalid == "managed field order")
        {
            var definition = type.Fields[1]; type.Fields.RemoveAt(1); type.Fields.Add(definition);
        }
        var access = new TypeDefinition("Tests", "Access", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(access);
        TypeAnalysisContext receiver = reference ? owner : new ByRefTypeAnalysisContext(owner);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", readDouble ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemUInt64Type,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, readDouble ? [receiver]
                : [receiver, invalid == "narrow source" ? app.SystemTypes.SystemUInt32Type
                    : invalid == "double source" ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemUInt64Type]);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(readDouble ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.UInt64,
                readDouble ? [reference ? type.ToTypeSignature() : type.ToTypeSignature().MakeByReferenceType()]
                    : [reference ? type.ToTypeSignature() : type.ToTypeSignature().MakeByReferenceType(),
                        invalid == "narrow source" ? module.CorLibTypeFactory.UInt32
                            : invalid == "double source" ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.UInt64]));
        access.Methods.Add(method);
        var bytes = Hex(program); var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); var body = new List<Native.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, body));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context); StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        return (assembly, method);
    }

    private static byte[] Recompile(byte[] binary)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Span.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("Span.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("FieldSpanSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var stream = new MemoryStream(); var emitted = compilation.Emit(stream);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source); return stream.ToArray();
    }
    private static uint Bits(object value) => value switch { int integer => unchecked((uint)integer), uint integer => integer,
        float single => unchecked((uint)BitConverter.SingleToInt32Bits(single)), _ => throw new InvalidOperationException() };
    private static byte[] Hex(string text) => Convert.FromHexString(text.Replace(" ", ""));
    private static void RequireNative()
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires native x64 execution");
    }
    private delegate ulong WordAccess(IntPtr storage, ulong bits);
    private delegate double DoubleRead(IntPtr storage);
    private delegate ulong DoubleWrite(IntPtr storage, double value);
}
