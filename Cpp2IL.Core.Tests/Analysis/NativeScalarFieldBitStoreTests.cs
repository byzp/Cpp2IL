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
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeScalarFieldBitStoreTests
{
    [TestCase("integer-double")]
    [TestCase("double-integer")]
    [TestCase("double-low-single")]
    [TestCase("single-double-unavailable")]
    [TestCase("integer-low-double")]
    [TestCase("double-low-double")]
    public void ScalarFieldMovesKeepTheNativeBitsAndAccessWidth(string operation)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var integerInput = operation is "integer-double" or "integer-low-double";
        var partialDouble = operation is "integer-low-double" or "double-low-double";
        var singleOutput = operation == "double-low-single";
        var unavailable = operation == "single-double-unavailable";
        var field = operation == "double-integer"
            ? app.AssembliesByName["mscorlib"].GetTypeByFullName("System.TimeSpan")!.Fields.First(candidate => !candidate.IsStatic && candidate.FieldType.FullName == "System.Int64")
            : singleOutput ? app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!.Fields.Single(candidate => candidate.Name == "x")
            : app.Assemblies.SelectMany(assembly => assembly.Types).Where(type => type.IsValueType && type.FullName != "System.Double")
                .SelectMany(type => type.Fields).First(candidate => !candidate.IsStatic && candidate.FieldType.FullName == "System.Double");
        var assembly = new AssemblyDefinition("FieldBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FieldBits.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        // Isolate one original metadata field. This is a scalar field-value
        // comparison, not a claim about the owner's complete native layout.
        var value = new TypeDefinition("Tests", "Value", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType")); module.TopLevelTypes.Add(value);
        field.DeclaringType.PutExtraData("AsmResolverType", value);
        var fieldType = singleOutput ? module.CorLibTypeFactory.Single : operation == "double-integer" ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.Double;
        var member = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, fieldType); value.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        var calls = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var sourceType = integerInput ? app.SystemTypes.SystemUInt64Type : unavailable ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType;
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType, Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static,
            [sourceType, new ByRefTypeAnalysisContext(field.DeclaringType)]);
        var signatureSource = integerInput ? module.CorLibTypeFactory.UInt64 : unavailable ? module.CorLibTypeFactory.Single : module.CorLibTypeFactory.Double;
        var definition = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [signatureSource, value.ToTypeSignature().MakeByReferenceType()])); calls.Methods.Add(definition);
        var program = Convert.FromHexString(integerInput ? partialDouble ? "898a" : "48898a" : singleOutput || partialDouble ? "f30f1182" : "f20f1182")
            .Concat(BitConverter.GetBytes(field.Offset)).Append((byte)0xc3).ToArray();
        Lift(method, program);
        if (unavailable)
        {
            Assert.That(() => IlGenerator.GenerateIl(method, definition), Throws.TypeOf<DecompilerException>().With.Message.Contains("narrower floating value"));
            return;
        }
        IlGenerator.GenerateIl(method, definition);
        Assert.That(method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty); Assert.That(method.AnalysisWarnings, Is.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var source = Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var integer = integerInput ? Marshal.GetDelegateForFunctionPointer<IntegerWrite>(cpu.Address) : null;
        var floating = integerInput ? null : Marshal.GetDelegateForFunctionPointer<DoubleWrite>(cpu.Address);
        foreach (var binary in new[] { image, source })
        {
            var loaded = Reflection.Assembly.Load(binary); var type = loaded.GetType("Tests.Value")!; var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var bits in new ulong[] { 0, ulong.MaxValue, 1, 1UL << 63, 0x7ff0000000000000, 0x7ff800007fc01234, 0xfff0000080000000, 0x123456789abcdef0 })
            {
                var storage = Marshal.AllocHGlobal(field.Offset + 24);
                try
                {
                    for (var offset = 0; offset < field.Offset + 24; offset++) Marshal.WriteByte(storage, offset, 0xa5);
                    var input = BitConverter.Int64BitsToDouble(unchecked((long)bits));
                    if (integerInput) integer!(bits, storage); else floating!(IntPtr.Zero, storage, input);
                    var seed = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
                    if (partialDouble) type.GetField(field.Name)!.SetValue(seed, BitConverter.Int64BitsToDouble(unchecked((long)0xa5a5a5a5a5a5a5a5UL)));
                    object[] arguments = [integerInput ? (object)bits : input, seed]; run.Invoke(null, arguments);
                    var actual = type.GetField(field.Name)!.GetValue(arguments[1])!;
                    if (singleOutput) Assert.That(BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(Marshal.ReadInt32(storage, field.Offset)));
                    else Assert.That(actual is double number ? BitConverter.DoubleToInt64Bits(number) : (long)actual, Is.EqualTo(Marshal.ReadInt64(storage, field.Offset)));
                    var width = singleOutput || partialDouble ? 4 : 8;
                    for (var offset = 0; offset < field.Offset + 24; offset++)
                        if (offset < field.Offset || offset >= field.Offset + width) Assert.That(Marshal.ReadByte(storage, offset), Is.EqualTo(0xa5));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    private static void Lift(MethodAnalysisContext method, byte[] bytes)
    {
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(bytes)); var body = new List<Native.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        var instructionSet = new X86InstructionSet(); method.ControlFlowGraph = new ISILControlFlowGraph(instructionSet.ConvertMethodInstructions(method, body));
        method.ParameterOperands = instructionSet.GetParameterOperandsFromMethod(method); StackAnalyzer.Analyze(method);
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph); SsaForm.Build(method); LocalVariables.CreateAll(method);
        FlagConditionRecovery.Run(method); DeadCodeEliminator.Run(method); MetadataResolver.ResolveAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); FloatLiteralRecovery.Run(method);
        CallArgumentTrimmer.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
    }

    private static byte[] Recompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("FieldBits.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("FieldBits.dll", new MemoryStream(image));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("FieldBitsSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emit = compilation.Emit(output); Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source); return output.ToArray();
    }
    private delegate void IntegerWrite(ulong input, IntPtr storage);
    // The unused integer slot lets the shared SysV-to-Windows harness supply
    // RDX and XMM0 independently, matching the recovered method's live inputs.
    private delegate void DoubleWrite(IntPtr unused, IntPtr storage, double input);
}
