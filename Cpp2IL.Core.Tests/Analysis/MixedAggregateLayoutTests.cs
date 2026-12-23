using System;
using System.Collections.Generic;
using System.Linq;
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

public unsafe class MixedAggregateLayoutTests
{
    [TestCase("System.Guid")]
    [TestCase("pointer record")]
    public void FullVectorCopiesPreserveMixedFieldLayoutsInUnmodifiedSource(string name)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires Linux x64.");
        var fixture = Create(name);
        var image = Compile(fixture.Assembly, fixture.Type);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("0f10010f1102c3"));
        var native = Marshal.GetDelegateForFunctionPointer<Copy>(cpu.Address);
        var memory = Marshal.AllocHGlobal(64);
        try
        {
            var random = new Random(7341);
            var patterns = new List<byte[]> { new byte[16], Enumerable.Repeat((byte)0xff, 16).ToArray(),
                Enumerable.Range(0, 16).Select(index => (byte)(index * 17)).ToArray() };
            for (var index = 0; index < 32; index++) { var bytes = new byte[16]; random.NextBytes(bytes); patterns.Add(bytes); }
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = R.Assembly.Load(binary); var type = loaded.GetType("Tests.Value")!;
                var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach (var bytes in patterns)
                {
                    Marshal.Copy(bytes, 0, memory, 16);
                    for (var index = 16; index < 64; index++) Marshal.WriteByte(memory, index, 0xa5);
                    native(memory, memory + 32);
                    var source = Activator.CreateInstance(type)!; var destination = Activator.CreateInstance(type)!;
                    foreach (var field in fixture.Type.Fields.Where(field => !field.IsStatic))
                    {
                        var member = type.GetField(field.Name)!;
                        member.SetValue(source, Read(bytes, field.Offset, member.FieldType));
                        member.SetValue(destination, Read(Enumerable.Repeat((byte)0xa5, 16).ToArray(), field.Offset, member.FieldType));
                    }
                    object[] arguments = [source, destination]; run.Invoke(null, arguments);
                    foreach (var field in fixture.Type.Fields.Where(field => !field.IsStatic))
                    {
                        var member = type.GetField(field.Name)!;
                        Assert.That(Bits(member.GetValue(arguments[1])!), Is.EqualTo(Bits(Read(bytes, field.Offset, member.FieldType))), field.Name);
                        Assert.That(Bits(member.GetValue(arguments[0])!), Is.EqualTo(Bits(Read(bytes, field.Offset, member.FieldType))), "source " + field.Name);
                    }
                    var observed = new byte[16]; Marshal.Copy(memory + 32, observed, 0, 16);
                    Assert.That(observed, Is.EqualTo(bytes));
                    for (var index = 16; index < 32; index++) Assert.That(Marshal.ReadByte(memory, index), Is.EqualTo(0xa5));
                    for (var index = 48; index < 64; index++) Assert.That(Marshal.ReadByte(memory, index), Is.EqualTo(0xa5));
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("System.DateTimeOffset")]
    [TestCase("System.Collections.DictionaryEntry")]
    public void PaddingAndManagedReferencesCannotBecomeCompleteVectorValues(string name)
    {
        var fixture = Create(name);
        Assert.That(() => Compile(fixture.Assembly, fixture.Type), Throws.TypeOf<DecompilerException>());
    }

    [TestCase("size")]
    [TestCase("order")]
    [TestCase("type")]
    [TestCase("packing")]
    [TestCase("layout")]
    public void NativeAndEmittedMixedLayoutsMustAgree(string mismatch)
    {
        var fixture = Create("System.Guid");
        if (mismatch == "size") fixture.Model.ClassLayout = new ClassLayout(0, 8);
        if (mismatch == "packing") fixture.Model.ClassLayout = new ClassLayout(1, 0);
        if (mismatch == "layout") fixture.Model.Attributes &= ~A.TypeAttributes.LayoutMask;
        if (mismatch == "type") fixture.Model.Fields[0].Signature!.FieldType = fixture.Assembly.ManifestModule!.CorLibTypeFactory.Int64;
        if (mismatch == "order") { var field = fixture.Model.Fields[0]; fixture.Model.Fields.RemoveAt(0); fixture.Model.Fields.Insert(1, field); }
        Assert.That(() => Compile(fixture.Assembly, fixture.Type), Throws.TypeOf<DecompilerException>());
    }

    private static (AssemblyDefinition Assembly, TypeAnalysisContext Type, TypeDefinition Model) Create(string name)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var type = app.Assemblies.Select(assembly => assembly.GetTypeByFullName(name == "pointer record" ? "System.Guid" : name))
            .First(candidate => candidate != null)!;
        if (name == "pointer record")
        {
            // Use a synthetic mixed-field record with an existing 16-byte
            // metadata extent. The memcpy instructions provide the physical
            // byte oracle independently of the field representation.
            type = new TypeAnalysisContext(type.Definition, type.DeclaringAssembly) { Name = "PointerRecord", Namespace = "Tests" };
            type.Fields.Clear();
            type.Fields.Add(new InjectedFieldAnalysisContext("Buffer", new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType), R.FieldAttributes.Public, type, 0));
            type.Fields.Add(new InjectedFieldAnalysisContext("Length", app.SystemTypes.SystemInt32Type, R.FieldAttributes.Public, type, 8));
            type.Fields.Add(new InjectedFieldAnalysisContext("Flags", app.SystemTypes.SystemUInt32Type, R.FieldAttributes.Public, type, 12));
        }
        var assembly = new AssemblyDefinition("MixedAggregate" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("MixedAggregate.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model);
        type.PutExtraData("AsmResolverType", model);
        foreach (var field in type.Fields.Where(field => !field.IsStatic))
        {
            var member = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            model.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        return (assembly, type, model);
    }

    private static byte[] Compile(AssemblyDefinition assembly, TypeAnalysisContext value)
    {
        var app = value.AppContext; var reference = new ByRefTypeAnalysisContext(value);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [reference, reference]);
        var bytes = Convert.FromHexString("0f10010f1102c3");
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)bytes.Length) native.Add(decoder.Decode());
        var set = new X86InstructionSet(); context.ControlFlowGraph = new ISILControlFlowGraph(set.ConvertMethodInstructions(context, native));
        context.ParameterOperands = set.GetParameterOperandsFromMethod(context); StackAnalyzer.Analyze(context);
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph); SsaForm.Build(context); LocalVariables.CreateAll(context);
        LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); SsaForm.Remove(context); Simplifier.Simplify(context);
        var module = assembly.ManifestModule!;
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [reference.ToTypeSignature(), reference.ToTypeSignature()]));
        owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
    }

    private static object Read(byte[] bytes, int offset, Type type)
    {
        if (type.IsPointer) return R.Pointer.Box((void*)(nuint)BitConverter.ToUInt64(bytes, offset), type);
        if (type.IsEnum) return Enum.ToObject(type, Read(bytes, offset, Enum.GetUnderlyingType(type)));
        if (type == typeof(IntPtr)) return new IntPtr(BitConverter.ToInt64(bytes, offset));
        if (type == typeof(UIntPtr)) return new UIntPtr(BitConverter.ToUInt64(bytes, offset));
        if (type == typeof(byte)) return bytes[offset]; if (type == typeof(sbyte)) return unchecked((sbyte)bytes[offset]);
        if (type == typeof(short)) return BitConverter.ToInt16(bytes, offset); if (type == typeof(ushort)) return BitConverter.ToUInt16(bytes, offset);
        if (type == typeof(int)) return BitConverter.ToInt32(bytes, offset); if (type == typeof(uint)) return BitConverter.ToUInt32(bytes, offset);
        if (type == typeof(long)) return BitConverter.ToInt64(bytes, offset); if (type == typeof(ulong)) return BitConverter.ToUInt64(bytes, offset);
        throw new InvalidOperationException("Unexpected field type " + type);
    }
    private static ulong Bits(object value) => value switch
    {
        R.Pointer pointer => (ulong)(nuint)R.Pointer.Unbox(pointer), IntPtr pointer => unchecked((ulong)pointer.ToInt64()),
        UIntPtr pointer => pointer.ToUInt64(), _ => unchecked((ulong)Convert.ToInt64(value)),
    };
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void Copy(IntPtr source, IntPtr destination);
}
