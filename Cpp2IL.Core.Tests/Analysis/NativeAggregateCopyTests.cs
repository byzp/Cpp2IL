using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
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
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeAggregateCopyTests
{
    [TestCase(false)]
    [TestCase(true)]
    public unsafe void AFullNativeVectorCopyKeepsEveryFieldAndSourceValue(bool zero, string? invalid = null, bool call = false, bool pointers = false, bool splitReturn = false)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector4")!;
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        Assert.That(fields.Select(field => field.Offset), Is.EqualTo(new[] { 0, 4, 8, 12 }));
        Assert.That(fields.All(field => field.FieldType.FullName == "System.Single"), Is.True);
        var assembly = new AssemblyDefinition("AggregateCopy" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("AggregateCopy.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var definition = new TypeDefinition("Tests", "Vector", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.Sealed
            | (invalid == "auto layout" ? 0 : IlAttributes.TypeAttributes.SequentialLayout), new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(definition); vector.PutExtraData("AsmResolverType", definition);
        foreach (var field in fields)
        {
            var member = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            definition.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        if (invalid == "field order")
        {
            var first = definition.Fields[0]; definition.Fields.RemoveAt(0); definition.Fields.Insert(1, first);
        }
        if (invalid == "storage size") definition.ClassLayout = new ClassLayout(0, 32);
        var calls = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(calls);
        var reference = new ByRefTypeAnalysisContext(vector);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, pointers ? [new PointerTypeAnalysisContext(vector), new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType)]
                : call ? [app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type, reference]
                : [reference, invalid == "scalar lane" ? app.SystemTypes.SystemSingleType : reference]);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                pointers ? [definition.ToTypeSignature().MakePointerType(), module.CorLibTypeFactory.Byte.MakePointerType()]
                    : call ? [module.CorLibTypeFactory.UInt64, module.CorLibTypeFactory.UInt64, definition.ToTypeSignature().MakeByReferenceType()]
                    : [definition.ToTypeSignature().MakeByReferenceType(), invalid == "scalar lane" ? module.CorLibTypeFactory.Single : definition.ToTypeSignature().MakeByReferenceType()]));
        calls.Methods.Add(method);
        var program = Convert.FromHexString(call ? "534883ec304c89c34989d04889ca488d4c24204531c9e8250000000f10000f11034883c4305bc3"
            : invalid == "aligned access" ? "0f28010f2902c3" : invalid == "scalar lane" ? "f30f10c10f1101c3" : zero ? "0f57c00f1102c3" : "0f10010f1102c3");
        var targetBytes = Convert.FromHexString(splitReturn ? "8911488bc14489410848c1ea2049c1e8208951044489410cc3" : "4889114c8941084889c8c3");
        if (call)
        {
            var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Target", vector,
                Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemUInt64Type]);
            var targetDefinition = new MethodDefinition("Target", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                MethodSignature.CreateStatic(definition.ToTypeSignature(), [module.CorLibTypeFactory.UInt64, module.CorLibTypeFactory.UInt64]));
            calls.Methods.Add(targetDefinition); target.PutExtraData("AsmResolverMethod", targetDefinition);
            Lift(target, targetBytes, 64); IlGenerator.GenerateIl(target, targetDefinition);
            Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(target.AnalysisWarnings, Is.Empty);
            app.MethodsByAddress[64] = [target];
        }
        if (invalid == "aligned access")
        {
            Assert.That(() => Lift(context, program), Throws.TypeOf<DecompilerException>());
            return;
        }
        try { Lift(context, program); }
        finally { if (call) app.MethodsByAddress.Remove(64); }
        if (invalid != null)
        {
            Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>());
            return;
        }
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(context.AnalysisWarnings, Is.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = Recompile(binary);
        using var cpu = new X86PointerMemoryTests.NativeProgram(call
            ? program.Concat(Enumerable.Repeat((byte)0x90, 64 - program.Length)).Concat(targetBytes).ToArray() : program);
        var native = call ? null : Marshal.GetDelegateForFunctionPointer<Copy>(cpu.Address);
        var nativeCall = call ? Marshal.GetDelegateForFunctionPointer<CopyReturn>(cpu.Address) : null;
        foreach (var image in new[] { binary, rebuilt })
        {
            var loaded = Reflection.Assembly.Load(image); var type = loaded.GetType("Tests.Vector")!; var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            if (pointers)
            {
                foreach (var displacement in new[] { 0, 4, 17 })
                {
                    var expected = Marshal.AllocHGlobal(96); var actual = Marshal.AllocHGlobal(96);
                    try
                    {
                        var initial = Enumerable.Range(0, 96).Select(index => unchecked((byte)(index * 37 + 11))).ToArray();
                        Marshal.Copy(initial, 0, expected, 96); Marshal.Copy(initial, 0, actual, 96);
                        native!(expected + 1, expected + 1 + displacement);
                        run.Invoke(null, [Reflection.Pointer.Box((actual + 1).ToPointer(), run.GetParameters()[0].ParameterType),
                            Reflection.Pointer.Box((actual + 1 + displacement).ToPointer(), run.GetParameters()[1].ParameterType)]);
                        var expectedBytes = new byte[96]; var actualBytes = new byte[96];
                        Marshal.Copy(expected, expectedBytes, 0, 96); Marshal.Copy(actual, actualBytes, 0, 96);
                        Assert.That(actualBytes, Is.EqualTo(expectedBytes), "unaligned and overlapping copies must capture the original full value");
                    }
                    finally { Marshal.FreeHGlobal(expected); Marshal.FreeHGlobal(actual); }
                }
                continue;
            }
            foreach (var bits in new[] { new[] { 0, int.MinValue, 0x7fc01234, 0x3f800000 },
                new[] { 1, int.MaxValue, unchecked((int)0xff800000), 0x01234567 }, new[] { -1, -2, -3, -4 } })
            {
                var source = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                var destination = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                var storage = Marshal.AllocHGlobal(64);
                try
                {
                    for (var index = 0; index < fields.Length; index++)
                    {
                        type.GetField(fields[index].Name)!.SetValue(source, BitConverter.Int32BitsToSingle(bits[index]));
                        type.GetField(fields[index].Name)!.SetValue(destination, BitConverter.Int32BitsToSingle(~bits[index]));
                        Marshal.WriteInt32(storage, index * 4, bits[index]); Marshal.WriteInt32(storage, 32 + index * 4, ~bits[index]);
                    }
                    var first = unchecked((uint)bits[0] | (ulong)(uint)bits[1] << 32);
                    var second = unchecked((uint)bits[2] | (ulong)(uint)bits[3] << 32);
                    if (call) nativeCall!(first, second, storage + 32); else native!(storage, storage + 32);
                    object[] arguments = call ? [first, second, destination] : [source, destination]; run.Invoke(null, arguments);
                    for (var index = 0; index < fields.Length; index++)
                    {
                        var field = type.GetField(fields[index].Name)!;
                        Assert.That(BitConverter.SingleToInt32Bits((float)field.GetValue(arguments[call ? 2 : 1])!), Is.EqualTo(Marshal.ReadInt32(storage, 32 + index * 4)), fields[index].Name);
                        if (!call) Assert.That(BitConverter.SingleToInt32Bits((float)field.GetValue(arguments[0])!), Is.EqualTo(bits[index]), "source must remain unchanged");
                    }
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    private static void Lift(MethodAnalysisContext context, byte[] program, ulong address = 0)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(program));
        decoder.IP = address;
        var body = new List<Native.Instruction>(); while (decoder.IP < address + (ulong)program.Length) body.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet();
        context.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(context, body));
        context.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context); LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context); FloatLiteralRecovery.Run(context);
        CallArgumentTrimmer.Run(context); DeadCodeEliminator.Run(context); LocalVariables.RemoveUnused(context);
    }

    [TestCase("auto layout")]
    [TestCase("field order")]
    [TestCase("storage size")]
    [TestCase("scalar lane")]
    [TestCase("aligned access")]
    public void UnprovenManagedLayoutsCannotBecomeSuccessfulScalarCopies(string invalid)
        => AFullNativeVectorCopyKeepsEveryFieldAndSourceValue(false, invalid);
    [Test]
    public void AFullCopyReadsAllBitsOfTheNativeStructureReturnedInRax()
        => AFullNativeVectorCopyKeepsEveryFieldAndSourceValue(false, call: true);
    [Test]
    public void AFullCopyKeepsSeparateDwordWritesAfterTheNativeReturnAddressWasAssigned()
        => AFullNativeVectorCopyKeepsEveryFieldAndSourceValue(false, call: true, splitReturn: true);
    [Test]
    public void NativePointersKeepUnalignedAndOverlappingCopies()
        => AFullNativeVectorCopyKeepsEveryFieldAndSourceValue(false, pointers: true);
    [TestCase("660fefc1c3")]
    [TestCase("660f57c1c3")]
    public void UnimplementedPackedXorCannotBecomeASuccessfulScalarOperation(string program)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, []);
        var bytes = Convert.FromHexString(program); var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes));
        var body = new List<Native.Instruction>(); while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        Assert.That(new X86InstructionSet().ConvertMethodInstructions(context, body).Any(instruction => instruction.OpCode == OpCode.NotImplemented), Is.True);
    }

    private static byte[] Recompile(byte[] binary)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Aggregate.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("Aggregate.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("AggregateSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source); return output.ToArray();
    }
    private delegate void Copy(IntPtr source, IntPtr destination);
    private delegate void CopyReturn(ulong first, ulong second, IntPtr destination);
}
